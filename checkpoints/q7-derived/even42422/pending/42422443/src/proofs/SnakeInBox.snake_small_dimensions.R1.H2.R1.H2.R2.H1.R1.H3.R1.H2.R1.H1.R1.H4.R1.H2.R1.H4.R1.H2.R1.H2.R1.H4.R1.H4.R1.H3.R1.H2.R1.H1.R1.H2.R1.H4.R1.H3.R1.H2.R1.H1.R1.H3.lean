import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s38264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 8560181039900245147660) (lf 57349)) (node (lf 15100813457) (lf 1080987068958376032) (lf 1044938474891575356) (lf 15100813457)) (node (lf 120410416439435) (lf 9298167919530025418806) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781959) (lf 105015708942384) (lf 16577781959) (lf 16577781959))) (node (node (lf 80396297311661228071944203) (lf 3178841) (lf 1044916484659019796) (lf 80396297311661228071944203)) (node (lf 1392780) (lf 8043744265628499492880) (lf 1392780) (lf 1392780)) (node (lf 102158438020456222074355730) (lf 9298140911126400680014) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896947) (lf 1098986069003329604) (lf 7986896947) (lf 7986896947))) (node (node (lf 1543675923) (lf 878304191582781456) (lf 127550597431332) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 1008922871206674456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120967255) (lf 1004403881100640264) (lf 8120967255) (lf 8120967255)) (node (lf 136905775456441) (lf 666607514862911496) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51131384569877) (lf 1116988376039227438) (lf 108857020432432) (lf 51131384569877)) (node (lf 139101174472861) (lf 8855446047466539712540) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135030266232471708) (lf 1044916484390510612) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056383) (lf 8117450172732132589576) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204363) (lf 3162419) (lf 1098955282677858316) (lf 1204363)) (node (lf 6912663591) (lf 1116971880478343184) (lf 9003002007648207601732) (lf 6912663591)) (node (lf 6241738765) (lf 9150548933142830039098) (lf 6241738765) (lf 6241738765)) (node (lf 7315742763) (lf 14966161456) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940491) (lf 3539297) (lf 103358119936036) (lf 9731940491)) (node (lf 1071961176664227982) (lf 837755296490422296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820755) (lf 9150593983432754987092) (lf 6241820755) (lf 6241820755)) (node (lf 112434676557187077582389332) (lf 945866978798223434) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220629) (lf 95668450738200) (lf 8560118003799113007142) (lf 1220629)) (node (lf 35737953558553) (lf 1117024657037197336) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 1004384090159480844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 74772159692808) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730837) (lf 1008913531397734458) (lf 1044956066809086000) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 7822284274044454305838) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564941984) (lf 108858027065380) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 990866692060708872) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 882786895388868628) (lf 13221568645)) (node (lf 3825524745) (lf 8043564121643404345360) (lf 120953527566416) (lf 3825524745)) (node (lf 1695823) (lf 8265096213702441074752) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1004411580903374904) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 3195253) (lf 101160438923300) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 1080959575597105176) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672045637) (lf 9150593986731289870426) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114405) (lf 7248535632) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691192343) (lf 131952334995480) (lf 93465736511530) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 8264979100320919928860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555816989) (lf 1004423672578670604) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 846751500763267080) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778255) (lf 1135014321366990912) (lf 8117450199120411656248) (lf 778255)) (node (lf 1728707) (lf 8855392014166615818286) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 860280998456541222) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 1044912086343516172) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3391821) (lf 9002839851673342902292) (lf 13355901063)) (node (lf 1400875) (lf 8265006115321614434320) (lf 1400875) (lf 1400875)) (node (lf 7583965263) (lf 9298239982621621616704) (lf 7583965263) (lf 7583965263)) (node (lf 70926083956785) (lf 1044938474623066172) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 44533509529617) (lf 3416479) (lf 107759387836452) (lf 44533509529617)) (node (lf 12685041813) (lf 927847081589604376) (lf 12685041813) (lf 12685041813)) (node (lf 1098999269653364884) (lf 107764958093380) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880279) (lf 127558314983528) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378259) (lf 1116999920441557020) (lf 990893079265738800) (lf 1946378259)) (node (lf 68723839311901) (lf 9150512887853136592924) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369885) (lf 828743701672427540) (lf 8389369885) (lf 8389369885)) (node (lf 1056863) (lf 7748461248061741924360) (lf 1056863) (lf 1056863))) (node (node (lf 8191210140627507527822) (lf 1080980471888609364) (lf 1044936275868319800) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 9150422830154240180278) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564517) (lf 1004413778718703654) (lf 7852564517) (lf 7852564517)) (node (lf 3195157) (lf 76973062094860) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 8560199054298754662412) (lf 155659)) (node (lf 303139) (lf 1117024662070427760) (lf 7748542345840383574084) (lf 303139)) (node (lf 981897982089117834) (lf 7822284280641524072506) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584161893) (lf 122608700391472) (lf 7584161893) (lf 7584161893))) (node (node (lf 13624254603) (lf 3391835) (lf 828753594659684388) (lf 13624254603)) (node (lf 1433647) (lf 9298122862643030704144) (lf 1433647) (lf 1433647)) (node (lf 133605361361107) (lf 9150666037728258162766) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 108864469598278) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570256915) (lf 927848735286345744) (lf 828753594659766310) (lf 5570256915)) (node (lf 101717107957911) (lf 981902372551442456) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510256153) (lf 909801897895477256) (lf 6510256153) (lf 6510256153)) (node (lf 141303956185273) (lf 666607517010395144) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127663781805736280076) (lf 954863187500105782) (lf 945866977925742640) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 9298239962830412316700) (lf 16980091037) (lf 16980091037)) (node (lf 778327) (lf 1098983322371915796) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 909801896888844296) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597587) (lf 3359031) (lf 846758097832935444) (lf 1597587)) (node (lf 819750800901554310) (lf 7084252365015470014480) (lf 990900776921169990) (lf 819750800901554310)) (node (lf 5436383245) (lf 9298167921729048674362) (lf 5436383245) (lf 5436383245)) (node (lf 16846250187) (lf 860288695843356722) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537279629) (lf 3178857) (lf 5369102372) (lf 10537279629)) (node (lf 7583703087) (lf 963856087935844376) (lf 7583703087) (lf 7583703087)) (node (lf 51132995625029) (lf 9298276022413756923988) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936101522781798484) (lf 1044946171204460618) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046451145187346) (lf 107214866432024) (lf 9002857875967457067046) (lf 10182981046451145187346)) (node (lf 66524279136281) (lf 7084333436405832597532) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139083) (lf 1004403881369075724) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 1098953083654012936) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414157133615939732) (lf 954868679756505152) (lf 1099005860212703280) (lf 8117414157133615939732)) (node (lf 869299194305118368) (lf 8855301942174068244526) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942183) (lf 12818448420) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 666609713886167052) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 882786900221427845) (lf 3547567) (lf 1044916484390125588) (lf 882786900221427845)) (node (lf 3288637449) (lf 9297942718657935556624) (lf 990907373990936658) (lf 3288637449)) (node (lf 100949364644900102929465358) (lf 8043744292016778559552) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 945857083193573432) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 3342709) (lf 1098979471933243428) (lf 11745222795)) (node (lf 16308953267) (lf 954863182198259736) (lf 16308953267) (lf 16308953267)) (node (lf 121510330785989) (lf 9298276025712291807322) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549845) (lf 990907373118521426) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642899) (lf 136352529055768) (lf 909824986230177840) (lf 14429642899)) (node (lf 102816351084699) (lf 7822284264148849655836) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369947) (lf 122604942622732) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 74772159791112) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319055) (lf 1008919577168183374) (lf 909828285167910968) (lf 1319055)) (node (lf 14295801989) (lf 8855401021365870575662) (lf 14295801989) (lf 14295801989)) (node (lf 1990819) (lf 1004400584578973734) (lf 1990819) (lf 1990819)) (node (lf 3383707) (lf 747674509326467084) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1140924423) (lf 3408207) (lf 8117450179329202356244) (lf 1140924423)) (node (lf 10994736881380117200906) (lf 7822347307946563190800) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434513) (lf 8265096221399022469198) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991998988336) (lf 909834883244310596) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072140) (lf 3539325) (lf 108858899480612) (lf 82209907429036952849072140)) (node (lf 16443220153) (lf 1008911876090232856) (lf 16443220153) (lf 16443220153)) (node (lf 5839151175) (lf 630578720997998600) (lf 5839151175) (lf 5839151175)) (node (lf 16577650871) (lf 630578717038575624) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 864786796906020910) (lf 103359462211632) (lf 10537361555)) (node (lf 139101174472891) (lf 8265096193911231774748) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053766869) (lf 882786897200971796) (lf 139103053766869) (lf 139103053766869)) (node (lf 974959) (lf 9002839845076273135624) (lf 974959) (lf 974959))) (node (node (lf 4362346525) (lf 981902379597906006) (lf 7748515319844572790844) (lf 4362346525)) (node (lf 15637995657) (lf 8855301946572114755638) (lf 15637995657) (lf 15637995657)) (node (lf 16443547845) (lf 1004418176765280294) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 7453313345080875483148) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3506473) (lf 1044912086343876620) (lf 1138821)) (node (lf 1368227) (lf 837748699420622864) (lf 990899676335702084) (lf 1368227)) (node (lf 5436432453) (lf 9150449853951027707962) (lf 5436432453) (lf 5436432453)) (node (lf 16712016103) (lf 12818448432) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624369291) (lf 3539291) (lf 990883183660941348) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 8855446040869469945872) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410953375891) (lf 8265105231896812109908) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 1004418178912763974) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 981891930814890000) (lf 91264834207782) (lf 12013707411)) (node (lf 135801968418983) (lf 1135024762163740696) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549291054145634328) (lf 1004418174752014344) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1121531563521933496) (lf 9002677715489687502856) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506572230797) (lf 1008906383028650038) (lf 1098989367538040880) (lf 121506572230797)) (node (lf 516151) (lf 9150404811357684154414) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 12818186276) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 945830694042075144) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 990873288056274964) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 8855139796094808195088) (lf 111057922818122) (lf 8486322024707295297670)) (node (lf 7315628101) (lf 7822347334334842257472) (lf 7315628101) (lf 7315628101)) (node (lf 68727060930667) (lf 1004410480989077554) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140973575) (lf 3285391) (lf 7248150564) (lf 1140973575)) (node (lf 4362477585) (lf 1134992876326060056) (lf 4362477585) (lf 4362477585)) (node (lf 46734814781461) (lf 9298140915524447191126) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114419) (lf 1099000918181838922) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537312403) (lf 116561319460888) (lf 882796793678037030) (lf 10537312403)) (node (lf 8120639513) (lf 8855220867485170778140) (lf 8120639513) (lf 8120639513)) (node (lf 8191345281055680184474) (lf 891789698409218060) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 7453232278088559411208) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270363) (lf 963877535526600768) (lf 7231970454783723536440) (lf 270363)) (node (lf 1153027620231119008) (lf 8043708253324154880046) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925349) (lf 122609640030244) (lf 1925349) (lf 1925349)) (node (lf 17249018049) (lf 8559955859918876213260) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 7231952420594004721684) (lf 4765048839)) (node (lf 7046733833) (lf 7600896307069098344464) (lf 1044956067077619804) (lf 7046733833)) (node (lf 131405532717199) (lf 9298122889031309770816) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 122607895412792) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 3424633) (lf 945859281344233508) (lf 13892968591)) (node (lf 102816619585683) (lf 1135007169977434136) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112149942421) (lf 9298276037806919712880) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 122609640243282) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870385950048390) (lf 878307490923020316) (lf 1044932977064558640) (lf 963870385950048390)) (node (lf 9224227824150620029098) (lf 8855301932278463594524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057749) (lf 1004393986301149204) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975676) (lf 74774038839304) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1269903) (lf 1117005968225271886) (lf 990893079265935416) (lf 1269903)) (node (lf 12027664488512300269574) (lf 9298140893534214635566) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315726437) (lf 860290894061338662) (lf 7315726437) (lf 7315726437)) (node (lf 3522827) (lf 828739301008605196) (lf 3522827) (lf 3522827)))) (node (node (node (lf 9731907719) (lf 3178833) (lf 909808495837659156) (lf 9731907719)) (node (lf 12550758539) (lf 8855364976076177129488) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192721) (lf 8043744299713359953998) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 945863680263340100) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 88520417976457) (lf 3473791) (lf 111057922768932) (lf 88520417976457)) (node (lf 134153036562610) (lf 954876376337989656) (lf 134153036562610) (lf 134153036562610)) (node (lf 1108007568553951430) (lf 105012487553032) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034805) (lf 6936606350433440595976) (lf 8658034805) (lf 8658034805))) (node (node (lf 12550627475) (lf 954870335063883822) (lf 1098981670956531760) (lf 12550627475)) (node (lf 12685107357) (lf 8043744272225569259548) (lf 12685107357) (lf 12685107357)) (node (lf 123709890928797) (lf 909808494965243924) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105595) (lf 7748479262460251439112) (lf 2105595) (lf 2105595))) (node (node (lf 6509830169) (lf 1080981571400237142) (lf 909830484191166524) (lf 6509830169)) (node (lf 127556637982856) (lf 8265069186607118663734) (lf 127556637982856) (lf 127556637982856)) (node (lf 7047274535) (lf 1044926379995160614) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 8117414146134136815628) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 8560280119092047478796) (lf 1138823)) (node (lf 1368103) (lf 963849490866044944) (lf 8117513256112264724548) (lf 1368103)) (node (lf 6241738821) (lf 8265096210403906191418) (lf 6241738821) (lf 6241738821)) (node (lf 16712081641) (lf 122609640030256) (lf 16712081641) (lf 16712081641))) (node (node (lf 15944059559947) (lf 3440993) (lf 93461709930532) (lf 15944059559947)) (node (lf 131403384971431) (lf 9298239956233342550032) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 8265123246295321624660) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 108858899685446) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 1080971122617221136) (lf 91266713255974) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1135026961187029016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 122604674187272) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 828737101985251336) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506840682637) (lf 1135014320695902262) (lf 7248412720) (lf 121506840682637)) (node (lf 1564855) (lf 8264979110216524578862) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095471648) (lf 122608163455012) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 1098953083654373384) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 747678905225494548) (lf 4630683653)) (node (lf 7046750245) (lf 7084333429808762830864) (lf 990907372917112912) (lf 7046750245)) (node (lf 12249124504285802479684) (lf 8855365002464456196160) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 13429788193594314408036) (lf 1099000916571226162) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723147) (lf 3482023) (lf 846777889042399268) (lf 5301723147)) (node (lf 1466419) (lf 954858784151683096) (lf 1466419) (lf 1466419)) (node (lf 6241820693) (lf 9150666042126304673878) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028069) (lf 120952655151184) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295474325) (lf 123151745048600) (lf 1044926379995037734) (lf 14295474325)) (node (lf 16711688377) (lf 9150404801462079504412) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 76972189941772) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 747672312182259720) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221199) (lf 1080969474624847936) (lf 846777892263657528) (lf 221199)) (node (lf 680003) (lf 9298086850338686091310) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 7248535588) (lf 1925351) (lf 1925351)) (node (lf 9482761497348356702400) (lf 846753699786424332) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 7748461254658811691028) (lf 13355786375)) (node (lf 7046897673) (lf 7600923328666862616592) (lf 7046897673) (lf 7046897673)) (node (lf 1071978770998050958) (lf 8855446067257749012544) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722695761) (lf 1004410481660166204) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175837705) (lf 3187075) (lf 1098981670956531748) (lf 26939175837705)) (node (lf 8929061901273685835922) (lf 1008908577555300376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206549) (lf 12818571312) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130803) (lf 120953527566399) (lf 16712130803) (lf 16712130803))) (node (node (lf 3825475609) (lf 981891931620196380) (lf 891813885987192880) (lf 3825475609)) (node (lf 1548349) (lf 7896134290838605381660) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 122605479002132) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609204125884) (lf 6936804508817045258248) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1564823) (lf 981901280086278228) (lf 9002956965054864048184) (lf 1564823)) (node (lf 15503843527) (lf 9150666020136072118318) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 1004410480183771174) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 76971183046668) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1812045835) (lf 3195219) (lf 8117513229723985657876) (lf 1812045835)) (node (lf 8633913991695749628042) (lf 8265096187314162008080) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 9298122896727891165262) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17181843688) (lf 107764958199876) (lf 17181843688) (lf 17181843688))) (node (node (lf 87970662170764) (lf 878287698908119056) (lf 7248412708) (lf 87970662170764)) (node (lf 134153036562580) (lf 1080977167783411736) (lf 134153036562580) (lf 134153036562580)) (node (lf 9076798001593970114710) (lf 1004393985495842824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121032761) (lf 8117197971152999383048) (lf 8121032761) (lf 8121032761))) (node (node (lf 14698373275) (lf 1008901984982138926) (lf 1044942872669356080) (lf 14698373275)) (node (lf 12953559197) (lf 9298122869240100470812) (lf 12953559197) (lf 12953559197)) (node (lf 1008927827197329564) (lf 945837291984273428) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105535) (lf 9002857859474782650376) (lf 2105535) (lf 2105535))) (node (node (lf 10805813393) (lf 1008926174237950042) (lf 990895278289190972) (lf 10805813393)) (node (lf 1663051) (lf 8265105215404137693238) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 1098983323579875366) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 8117450174931155845132) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 909804095912099852) (lf 90117)) (node (lf 15101075617) (lf 1117015863829921888) (lf 7453376426261984362564) (lf 15101075617)) (node (lf 129206509461643) (lf 9150666024534118629430) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577781927) (lf 105015977410608) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3211609) (lf 9003056024455457079316) (lf 9597722763)) (node (lf 12617859212) (lf 8265105194513416765456) (lf 12617859212) (lf 12617859212)) (node (lf 120410953392339) (lf 8855446074954330406990) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255332403) (lf 1099000917779185732) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 864780748316999696) (lf 1099005860212703268) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 1080980466318344216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272537) (lf 882780300131205128) (lf 6510272537) (lf 6510272537)) (node (lf 141303956283625) (lf 6789068426640514777096) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85835946946058649289785356) (lf 1135002774548742190) (lf 945864778902454320) (lf 85835946946058649289785356)) (node (lf 1548445) (lf 9150593952646429409308) (lf 1548445) (lf 1548445)) (node (lf 1826911) (lf 105013293449236) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 8560172030501967134728) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3227955) (lf 747678904554389524) (lf 1335435)) (node (lf 56628540137479) (lf 1134986279256260624) (lf 1044942872938086468) (lf 56628540137479)) (node (lf 7315480589) (lf 9150566947541339553850) (lf 7315480589) (lf 7315480589)) (node (lf 7181262891) (lf 134153237332016) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246859) (lf 3195235) (lf 107756703318052) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 864776894657298456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 9298167936022699835476) (lf 5704933445) (lf 5704933445)) (node (lf 13724936103172250681444) (lf 1004418179181199434) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944596496389) (lf 107214061027352) (lf 828753598149492774) (lf 15944596496389)) (node (lf 66524816023607) (lf 1135039055815114776) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 76972189581324) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 990866690986508296) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730829) (lf 927847081589604387) (lf 120953527566384) (lf 121508719730829)) (node (lf 96718788228421268288176160) (lf 7896071250339426730030) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 140752589668512) (lf 122608834625572) (lf 140752589668512) (lf 140752589668512)) (node (lf 8657838145) (lf 9003001974662858768392) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 909808493555744788) (lf 10000375941)) (node (lf 7046897703) (lf 8264925050528321617936) (lf 127550597431376) (lf 7046897703)) (node (lf 44535523139655) (lf 8855392024062220468288) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 1004413779926663224) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 3228021) (lf 990893079265738788) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 1116988373152940056) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51132995510293) (lf 9298167939321234718810) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114389) (lf 14966161488) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838675991) (lf 131954482479128) (lf 828760191729549360) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 8855274910680699322396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869909) (lf 1044912086343999500) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672121417788) (lf 882780298319101960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614215221262) (lf 954876383787122766) (lf 8560172056890246201400) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 9150539919346505515054) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 105014500917286) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 76973061996556) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3457357) (lf 7453367392674450538516) (lf 13356032135)) (node (lf 10994520702000933650442) (lf 8855301925681393827856) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465169) (lf 9298276011418640646208) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184976) (lf 103361341546556) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 82208726765350394861289480) (lf 3441021) (lf 1098986069003108388) (lf 82208726765350394861289480)) (node (lf 16443220147) (lf 954868679756480536) (lf 16443220147) (lf 16443220147)) (node (lf 1098995421161226388) (lf 115461539487826) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880247) (lf 1099005860212703327) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 1135014318951071772) (lf 1044936275599491120) (lf 3959660571)) (node (lf 12953559227) (lf 9298086840443081441308) (lf 12953559227) (lf 12953559227)) (node (lf 123709890978005) (lf 1004403881905946644) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007735) (lf 8117396129536604045320) (lf 1007735) (lf 1007735))) (node (node (lf 1318945) (lf 1117009268907638868) (lf 1098979471933669432) (lf 1318945)) (node (lf 8486466157489704943750) (lf 7822284278442500816950) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778560549) (lf 105014501179430) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 1098955282677366796) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 909804097791148044) (lf 286739)) (node (lf 319523) (lf 702640708586242064) (lf 8117477227315245695044) (lf 319523)) (node (lf 1053955576127045770) (lf 7896071256936496496698) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121098345) (lf 122608834625584) (lf 8121098345) (lf 8121098345))) (node (node (lf 11476787339) (lf 3440987) (lf 846767993437601828) (lf 11476787339)) (node (lf 26941189349415) (lf 8265123208911926280208) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410819158163) (lf 9298239990318203011150) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 108858027147334) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 954852740864573456) (lf 882796790993518630) (lf 5570453523)) (node (lf 135802102669491) (lf 1008923970718318616) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120868889) (lf 1004413776705437704) (lf 8120868889) (lf 8120868889)) (node (lf 1153058410315284712) (lf 7748299118475156291592) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85837127663780156267462668) (lf 954870335600754742) (lf 990902974870536240) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 9298275991627431346204) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 1099000914557960212) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 8117477194329896861704) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 882786895388770324) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 7822122127965194256400) (lf 945866977925791818) (lf 1035927981531652258)) (node (lf 7315628113) (lf 9150666026733141884986) (lf 7315628113) (lf 7315628113)) (node (lf 16846250155) (lf 1004403883919212594) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246853) (lf 3211625) (lf 115454224236580) (lf 10537246853)) (node (lf 35737416622097) (lf 1008892084880637976) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327672045651) (lf 8265123247394833252438) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250566740) (lf 1044957722653294666) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981044251920580612) (lf 107215269134360) (lf 7453367402570055188518) (lf 10182981044251920580612)) (node (lf 4362543129) (lf 7600842270470639566876) (lf 4362543129) (lf 4362543129)) (node (lf 138003407855819) (lf 882810539720867852) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 747672308155727880) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414157133615939724) (lf 954870336271843392) (lf 134148204101680) (lf 8117414157133615939724)) (node (lf 1153027620231151800) (lf 9150449847353957941294) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942187) (lf 6375997476) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 6789068428839538032652) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1105927) (lf 3178821) (lf 81371108605972) (lf 1105927)) (node (lf 7046832165) (lf 7084369458605781860368) (lf 9003002015344788996178) (lf 7046832165)) (node (lf 100949364644900102929432590) (lf 8265105220901695832128) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 1004418177973239864) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 3252619) (lf 882808885621522468) (lf 13892706443)) (node (lf 12550824083) (lf 1008906378532012056) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206611) (lf 9150666047623862812768) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443547861) (lf 1004423677276291154) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282159239) (lf 138551552344088) (lf 97861903990832) (lf 12282159239)) (node (lf 138001260109995) (lf 7896071240443822080028) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869853) (lf 1099000914021089292) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719069) (lf 945830694041813000) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564833) (lf 1008919579315667022) (lf 8560199078488010473528) (lf 1564833)) (node (lf 1026937276495052932) (lf 9150548926545760272430) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1597603) (lf 860288695038050342) (lf 1597603) (lf 1597603)) (node (lf 3211529) (lf 8560036924712169029644) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1677795333) (lf 3457359) (lf 882786898073387028) (lf 1677795333)) (node (lf 12550791339) (lf 7896134284241535614992) (lf 12550791339) (lf 12550791339)) (node (lf 7584096337) (lf 8855392031758801862734) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991730552880) (lf 1004413780731969604) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 3359103) (lf 111056043720740) (lf 82209907429036952849072136)) (node (lf 16443187349) (lf 1080969471201902616) (lf 16443187349) (lf 16443187349)) (node (lf 5839151127) (lf 1004379691844468744) (lf 5839151127) (lf 5839151127)) (node (lf 9150697582724241866934) (lf 6124949611188743929864) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 878307492130979886) (lf 990895278289027120) (lf 10537361547)) (node (lf 1548475) (lf 8855392004271011168284) (lf 1548475) (lf 1548475)) (node (lf 121510733455517) (lf 1004410478975811604) (lf 121510733455517) (lf 121510733455517)) (node (lf 974943) (lf 7231970428395444469768) (lf 974943) (lf 974943))) (node (node (lf 6509830173) (lf 1008923975214694486) (lf 8117450201319434911804) (lf 6509830173)) (node (lf 15637979273) (lf 9150449851752004452406) (lf 15637979273) (lf 15637979273)) (node (lf 134155989721284) (lf 990896932522786854) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490073) (lf 828739302619283468) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 76973062357004) (lf 1204357)) (node (lf 1400995) (lf 864770297587499024) (lf 1044942872669454404) (lf 1400995)) (node (lf 6241787979) (lf 9298023806540972556346) (lf 6241787979) (lf 6241787979)) (node (lf 136905372803301) (lf 6375997488) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 3318163) (lf 1044926379994693668) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 9150593946049359642640) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605092909203) (lf 8855401042256591503444) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 990900776048754758) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 1008895936393117712) (lf 945847186716229670) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1008926169741606936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248285167640) (lf 990866691188293640) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1153058410315186360) (lf 747672307484622856) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121508719730843) (lf 1080963977066709046) (lf 115454224498736) (lf 121508719730843)) (node (lf 516143) (lf 9297978763947629002798) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 122607492284452) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 990866690986868744) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 1044916484390027284) (lf 4630585349)) (node (lf 3288653861) (lf 9150287701274697891856) (lf 990902975944425546) (lf 3288653861)) (node (lf 6241689613) (lf 7896134310629814681664) (lf 6241689613) (lf 6241689613)) (node (lf 8389501035) (lf 1004411580500721714) (lf 8389501035) (lf 8389501035))) (node (node (lf 3154255887) (lf 3375473) (lf 134148203610148) (lf 3154255887)) (node (lf 7583834161) (lf 819750793317302296) (lf 7583834161) (lf 7583834161)) (node (lf 64327135158293) (lf 8855446079352376918102) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 115461539381328) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525670547) (lf 117658683621400) (lf 909818389563260966) (lf 117108525670547)) (node (lf 12953526455) (lf 9150368772665060474908) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 1004411577950584844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 747672310303211528) (lf 2072701) (lf 2072701))) (node (node (lf 270359) (lf 981891934036115520) (lf 7453331383668640809016) (lf 270359)) (node (lf 565315) (lf 8265069182209072152622) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 120952655151140) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 666609717912698892) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 7305739396888977145876) (lf 9597689991)) (node (lf 3825606665) (lf 8264979093723850162192) (lf 1099005860212736104) (lf 3825606665)) (node (lf 131405532684431) (lf 8855419045659984740416) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 1098983324787834936) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 3449251) (lf 990895278289027108) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 864793387331960856) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319253) (lf 105013293342740) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147447) (lf 1098993770618060882) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 927848736091652124) (lf 97863783039024) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 9150449837458353291292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767837) (lf 860280997248581652) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345000124) (lf 1098953083654111240) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564827) (lf 1117005970372755534) (lf 1044936275599687736) (lf 1564827)) (node (lf 12027736546106338197510) (lf 8855446057362144362542) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852597349) (lf 846767995786592294) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 882782497342357516) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9731907717) (lf 3211601) (lf 1044916484390387732) (lf 9731907717)) (node (lf 15772115115) (lf 9150512881256066826256) (lf 15772115115) (lf 15772115115)) (node (lf 12396716473473078771728) (lf 8265105228598277226574) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175186152) (lf 1004418178778546244) (lf 16175186152) (lf 16175186152))) (node (node (lf 720655664502898824) (lf 3506559) (lf 115454224498724) (lf 720655664502898824)) (node (lf 1098981675520901268) (lf 963883575726948376) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 999917328870719638) (lf 74773166325768) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131113) (lf 7231754255613330292744) (lf 8121131113) (lf 8121131113))) (node (node (lf 14698111123) (lf 963865988708352046) (lf 909834881834975280) (lf 14698111123)) (node (lf 16980091067) (lf 8265105201110486532124) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218653) (lf 1004413777510744084) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 8117414143935113560072) (lf 2105591) (lf 2105591))) (node (node (lf 4362346513) (lf 1117010366271782998) (lf 7748542341442337062972) (lf 4362346513)) (node (lf 127556637982856) (lf 9150512902146787754038) (lf 127556637982856) (lf 127556637982856)) (node (lf 6912794663) (lf 105014501408806) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 8560136003903971360780) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 990868891083964428) (lf 1204359)) (node (lf 3691372583) (lf 981863889643962384) (lf 945863681135755332) (lf 3691372583)) (node (lf 7315480645) (lf 8855392020763685584954) (lf 7315480645) (lf 7315480645)) (node (lf 1117024664621465828) (lf 120952655151152) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1140957189) (lf 3473761) (lf 93463857414180) (lf 1140957189)) (node (lf 855780147877691534) (lf 9298275985030361579536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 8855419056655101018196) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 1099000917913403462) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 1116999919636250640) (lf 1098969576328527910) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1080987063388209176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 1098953083654496264) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615675) (lf 846751500763168776) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719763613) (lf 878307492936286266) (lf 134148203872304) (lf 121508719763613)) (node (lf 1564847) (lf 9150422825756193669166) (lf 1564847) (lf 1564847)) (node (lf 140752589668572) (lf 107764957872164) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658034785) (lf 8560235080896750436360) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 801722100888240148) (lf 4630814725)) (node (lf 3825606695) (lf 7600842263873569800208) (lf 1044950569250865232) (lf 3825606695)) (node (lf 12249052440094292082700) (lf 9150512907644345892928) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1957999) (lf 882810542673657912) (lf 1957999) (lf 1957999))) (node (node (lf 3154239495) (lf 3506545) (lf 882806686598234148) (lf 3154239495)) (node (lf 32439284424723) (lf 963865983540641816) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852433477) (lf 9298239994716249522262) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028053) (lf 122610311200848) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408773) (lf 123156241842200) (lf 91266713518118) (lf 14295408773)) (node (lf 136352328261814) (lf 7600896313666168111132) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555817045) (lf 122604942393356) (lf 53332555817045) (lf 53332555817045)) (node (lf 68726792364093) (lf 8117333079141820743688) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778267) (lf 1080971125838446656) (lf 7453367412465659838520) (lf 778267)) (node (lf 1614019) (lf 7896161322331974303790) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 14966161444) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 882782497342259212) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 8117396136133673811988) (lf 11208351879)) (node (lf 10920940896786848202788) (lf 7822284257551779889168) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1071978770998018190) (lf 9150593972437638709312) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129722695729) (lf 1004411581171810364) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361882121) (lf 3219847) (lf 909834881834975268) (lf 44531361882121)) (node (lf 12685090995) (lf 1080966172666970136) (lf 12685090995) (lf 12685090995)) (node (lf 134704470204565) (lf 105015306608690) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 120953527591004) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410057) (lf 1008895937198424092) (lf 909828284765110320) (lf 3825410057)) (node (lf 35738222026781) (lf 8043708243428550230044) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369941) (lf 860285395295158292) (lf 8389369941) (lf 8389369941)) (node (lf 1056891) (lf 7231952413996934955016) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 1008922875703066708) (lf 8560280143281303289912) (lf 1826967)) (node (lf 13893165191) (lf 9298239972726016966702) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 891817740720455718) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 945832893065068556) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2885787659) (lf 3277139) (lf 945837292856688660) (lf 2885787659)) (node (lf 12684976269) (lf 8855391997673941401616) (lf 12684976269) (lf 12684976269)) (node (lf 102157552558725185994768402) (lf 8265123242996786741326) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 107759388057668) (lf 1990771) (lf 1990771))) (node (node (lf 87970662170760) (lf 783715955024183312) (lf 134148203872292) (lf 87970662170760)) (node (lf 1499191) (lf 1117005965339246616) (lf 1499191) (lf 1499191)) (node (lf 6510272597) (lf 105012487651336) (lf 6510272597) (lf 6510272597)) (node (lf 113643749955258445950943288) (lf 8559919828922833928200) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043618171440365453450) (lf 1008913530592428078) (lf 107759387836464) (lf 8043618171440365453450)) (node (lf 16980123837) (lf 8265123215508996046876) (lf 16980123837) (lf 16980123837)) (node (lf 9298167940976811344028) (lf 1004418175557320724) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056439) (lf 7453367386077380771848) (lf 2056439) (lf 2056439))) (node (node (lf 12953329821) (lf 1008926176385433690) (lf 103361341423676) (lf 12953329821)) (node (lf 6107553867) (lf 8265123229802647207990) (lf 6107553867) (lf 6107553867)) (node (lf 15638257831) (lf 1099000915765919782) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 8560172032700990390284) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 7748542315054057996300) (lf 155653)) (node (lf 1008911880453062800) (lf 1117015865977405536) (lf 9002902928456405270596) (lf 1008911880453062800)) (node (lf 129207314768011) (lf 9298276005921082507318) (lf 129207314768011) (lf 129207314768011)) (node (lf 15503777959) (lf 107764957872176) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3277145) (lf 1098959680724369428) (lf 10403029131)) (node (lf 12617859212) (lf 8855401004873196158992) (lf 12617859212) (lf 12617859212)) (node (lf 133605092925651) (lf 9150593980134220103758) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 909835982755938374) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 878307490117713936) (lf 134148204101668) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 1117009263874179096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120885273) (lf 1004410478170505224) (lf 8120885273) (lf 8120885273)) (node (lf 141303956283577) (lf 6936642379230459625480) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127537679366701088780) (lf 878307492667850806) (lf 1044943972181000240) (lf 85837127537679366701088780)) (node (lf 2072765) (lf 9298167905236374257692) (lf 2072765) (lf 2072765)) (node (lf 794719) (lf 81371108990996) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 882780301003620360) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597579) (lf 3309875) (lf 81367081975828) (lf 1597579)) (node (lf 100617059360903) (lf 6420169578360718196752) (lf 1098986069003436100) (lf 100617059360903)) (node (lf 6241787973) (lf 8855446063959214129210) (lf 6241787973) (lf 6241787973)) (node (lf 16040943819) (lf 134148203995184) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 3309923) (lf 108856349163556) (lf 86321394720901)) (node (lf 4362477615) (lf 927827290380009496) (lf 4362477615) (lf 4362477615)) (node (lf 7852433491) (lf 9150666041026793046100) (lf 7852433491) (lf 7852433491)) (node (lf 13724936103172250681428) (lf 990902975072010314) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 46731190542357) (lf 100066497314840) (lf 7231970444888118886438) (lf 46731190542357)) (node (lf 3825655833) (lf 1135043453861691416) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139091) (lf 860278797688422412) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 1044909887320260616) (lf 16980598971) (lf 16980598971))) (node (node (lf 6936696433977169445004) (lf 927848738507571264) (lf 1098999263142838320) (lf 6936696433977169445004)) (node (lf 96718788228421268019740704) (lf 8043645202929371578414) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 843877) (lf 111057050353700) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 1044909887589253128) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 81369229557780) (lf 13221601413)) (node (lf 7046750217) (lf 8855220860888101011472) (lf 1099005860212703312) (lf 7046750217)) (node (lf 61028197556295) (lf 9150539929242110165056) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 101161445752888) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745239183) (lf 3277173) (lf 1044936275599491108) (lf 11745239183)) (node (lf 12550856883) (lf 1135002771930857496) (lf 12550856883) (lf 12550856883)) (node (lf 64327672045589) (lf 9150666044325327929434) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 134148203995216) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838921751) (lf 136347495194648) (lf 882803388063301680) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 9150422815860589019164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 1044957718492545036) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 891787497708060680) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319067) (lf 963883583041880142) (lf 882806689282687032) (lf 1319067)) (node (lf 11953940565910645915652) (lf 9298113871936450363438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925283) (lf 122606686961702) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 1098955282677268492) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3490125) (lf 882786896194338836) (lf 7305658333200028598407)) (node (lf 10994736881380318601250) (lf 9150449830861283524624) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62128917192783) (lf 7896161339924160348238) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991999184944) (lf 891820484734795844) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 82209907356971112272592904) (lf 3473789) (lf 909835981346619428) (lf 82209907356971112272592904)) (node (lf 16443138197) (lf 963875879145439256) (lf 16443138197) (lf 16443138197)) (node (lf 1098999269653250196) (lf 120959097626716) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781975) (lf 134148204101727) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 819750800632234030) (lf 101162317971504) (lf 6107144219)) (node (lf 12953559227) (lf 7896161312436369653788) (lf 12953559227) (lf 12953559227)) (node (lf 139103322218715) (lf 1004406080929234964) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007727) (lf 8560117987306438590472) (lf 1007727) (lf 1007727))) (node (node (lf 2214830105) (lf 1135023667417153620) (lf 7453367414664683094076) (lf 2214830105)) (node (lf 15637995717) (lf 8043645207327418089526) (lf 15637995717) (lf 15637995717)) (node (lf 16443580645) (lf 122606687223846) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 8560090967907697573900) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 9002920912068589207564) (lf 77978150488493595035746308)) (node (lf 352291) (lf 783705503086870544) (lf 909834884116725828) (lf 352291)) (node (lf 1053962173196812426) (lf 8265006138411358617658) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13282196226605860044900) (lf 111057050353712) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624270987) (lf 3473755) (lf 882796790993436708) (lf 13624270987)) (node (lf 61026184060967) (lf 8855419019271705673744) (lf 61026184060967) (lf 61026184060967)) (node (lf 133604958691475) (lf 9298276019115222040654) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662515) (lf 122608834707526) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 954870333050617872) (lf 891803990382477350) (lf 10134659219)) (node (lf 101717107859607) (lf 1080981565829988376) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967193) (lf 74773166686216) (lf 8120967193) (lf 8120967193)) (node (lf 9445854497302812360888) (lf 8117233999950018412552) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736230924) (lf 963870386754863158) (lf 1044946171204288560) (lf 85837127663781805736230924)) (node (lf 532543) (lf 7084369475098456277038) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 105014500835364) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 8560199052099731406856) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1089541) (lf 3473719) (lf 909808493555646484) (lf 1089541)) (node (lf 1035923583015338118) (lf 7895909104260166680592) (lf 990902974870585418) (lf 1035923583015338118)) (node (lf 6241787917) (lf 9298239979323086733370) (lf 6241787917) (lf 6241787917)) (node (lf 15772246187) (lf 882810542271004722) (lf 15772246187) (lf 15772246187))) (node (node (lf 702640716170477700) (lf 3260777) (lf 120952453464100) (lf 702640716170477700)) (node (lf 62126769446959) (lf 1080949679992307736) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995624981) (lf 8855419057754612645974) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028083) (lf 111057922941002) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981046450943836164) (lf 113262784528408) (lf 882796791798988838) (lf 10182981046450943836164)) (node (lf 8120705081) (lf 7822203199355556839452) (lf 8120705081) (lf 8120705081)) (node (lf 120410684874907) (lf 882782499154460684) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 6789149491433807593480) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414155484147122316) (lf 963875879145439267) (lf 1044932977064804402) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 9298023799943902789678) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 106994141370981130044981282) (lf 14965932068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 7231790286609372577804) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 1098959680723877908) (lf 2617319431)) (node (lf 3825508361) (lf 9150404794865009737744) (lf 1044950569519480914) (lf 3825508361)) (node (lf 131405532717255) (lf 8855401031261475225664) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 990893079467360312) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 3375481) (lf 891816085010481188) (lf 11745222791)) (node (lf 16308986035) (lf 1080963973643681816) (lf 16308986035) (lf 16308986035)) (node (lf 121510330785941) (lf 9298240000213807661152) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040563618513108) (lf 1044950569250971730) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642887) (lf 783715955829489692) (lf 945853783786012720) (lf 14429642887)) (node (lf 138001260044443) (lf 8043645193033766928412) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718605853) (lf 122605478903828) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 990866690986606600) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826977) (lf 1080977171206242382) (lf 909828287046959160) (lf 1826977)) (node (lf 1630279) (lf 9298122879135705120814) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 828753597277077542) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260681) (lf 747674511205515276) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1677860873) (lf 3490127) (lf 9002893894868871446548) (lf 1677860873)) (node (lf 11745452171) (lf 8043708236831480463376) (lf 11745452171) (lf 11745452171)) (node (lf 6510223377) (lf 9150539936938691559502) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279994892218925104) (lf 107758515519556) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849055752) (lf 3383707) (lf 945866977925742628) (lf 82209907429036952849055752)) (node (lf 16443220117) (lf 1116998268757737496) (lf 16443220117) (lf 16443220117)) (node (lf 135804116164807) (lf 666607518017028104) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 630578717843881992) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 927837191689322542) (lf 1044938474622779440) (lf 12550643867)) (node (lf 12685107357) (lf 9150539909450900865052) (lf 12685107357) (lf 12685107357)) (node (lf 139103053766813) (lf 1004411578487455764) (lf 139103053766813) (lf 139103053766813)) (node (lf 909407) (lf 7453331357280361742344) (lf 909407) (lf 909407))) (node (node (lf 2214797329) (lf 1008923977362178134) (lf 882808888305942588) (lf 2214797329)) (node (lf 15570878660) (lf 9298023804341949300790) (lf 15570878660) (lf 15570878660)) (node (lf 1892455) (lf 1004423674323501094) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 8117396131735627300876) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1098955282677628940) (lf 1335429)) (node (lf 1466531) (lf 927820693310210064) (lf 107759387934788) (lf 1466531)) (node (lf 7315529803) (lf 8265069188806141919290) (lf 7315529803) (lf 7315529803)) (node (lf 16175145189) (lf 14965932080) (lf 16175145189) (lf 16175145189))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 91266713174052) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 9298167898639304491024) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056162730178) (lf 9150548947436481200212) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 1004423676470984774) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 990883183661023270) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1080983764853276696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1044909887320743944) (lf 1794139) (lf 1794139)) (node (lf 1153058410180968632) (lf 74770012209160) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88521223348365) (lf 1080971125167358006) (lf 120952453726256) (lf 88521223348365)) (node (lf 1581247) (lf 7084387489496965791790) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 101161445556260) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 1044909887320621064) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 81371108507668) (lf 2483134469)) (node (lf 3825524773) (lf 9297861653864642740240) (lf 1044946171472969802) (lf 3825524773)) (node (lf 7315431437) (lf 8043708263219759530048) (lf 7315431437) (lf 7315431437)) (node (lf 68727060930661) (lf 105015306485810) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301739535) (lf 3408241) (lf 97861903990820) (lf 5301739535)) (node (lf 7583703057) (lf 864786790262095896) (lf 7583703057) (lf 7583703057)) (node (lf 6241820741) (lf 9150593984532266614870) (lf 6241820741) (lf 6241820741)) (node (lf 16980549875) (lf 115455096930384) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295408787) (lf 117660831105048) (lf 909818391442309158) (lf 14295408787)) (node (lf 16711622839) (lf 9297942725255005323292) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 909804095509356556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 8117315064743311228936) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270351) (lf 1008911880586788928) (lf 846777890384609336) (lf 270351)) (node (lf 581699) (lf 8855364992568851546158) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 127550328922148) (lf 1876163) (lf 1876163)) (node (lf 17248952513) (lf 76969035464716) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 7453313349478921994260) (lf 10134560903)) (node (lf 7046897713) (lf 8855274904083629555728) (lf 7046897713) (lf 7046897713)) (node (lf 1071978770998051014) (lf 9150566950839874437184) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 1099000916973879352) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 3506553) (lf 1044938474622779428) (lf 1187857)) (node (lf 133602945163411) (lf 954865381221548056) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206597) (lf 14965792804) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986798647) (lf 1099000918718709842) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677893641) (lf 954870333855924252) (lf 846777889042399280) (lf 1677893641)) (node (lf 9224227824150619963546) (lf 9298023790048298139676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389402717) (lf 1004396185324437524) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606779068) (lf 801715505831755784) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1826971) (lf 1135020366734786638) (lf 101162318168120) (lf 1826971)) (node (lf 12027736550504384708614) (lf 9150593962542034059310) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258181) (lf 882810541465698342) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 891789696731316236) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79174032212100) (lf 3342673) (lf 81371108868116) (lf 79174032212100)) (node (lf 15771984011) (lf 9298086833846011674640) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 8855401038958056620110) (lf 1728595) (lf 1728595)) (node (lf 17181843694) (lf 990899676537126980) (lf 17181843694) (lf 17181843694))) (node (node (lf 720655664502898824) (lf 95668450910254) (lf 120952453726244) (lf 720655664502898824)) (node (lf 134152768077972) (lf 981897974504865816) (lf 134152768077972) (lf 134152768077972)) (node (lf 1108007568553951382) (lf 122604673597448) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077753) (lf 7453115184498247565320) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 963877534318641198) (lf 107757508788272) (lf 12550627467)) (node (lf 139100906021021) (lf 8855401011470265925660) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053717661) (lf 81370236452884) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105583) (lf 8560136001704948105224) (lf 2105583) (lf 2105583))) (node (node (lf 6509830161) (lf 1117010368419266646) (lf 8117477222917199183932) (lf 6509830161)) (node (lf 15570878600) (lf 9298086854736732602422) (lf 15570878600) (lf 15570878600)) (node (lf 16040927463) (lf 91266713640998) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 7453367388276404027404) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 1044912086612508684) (lf 1335431)) (node (lf 6912598055) (lf 1008885487810838544) (lf 9002956971651933814852) (lf 6912598055)) (node (lf 5033730061) (lf 9298113878533520130106) (lf 5033730061) (lf 5033730061)) (node (lf 1925227) (lf 127550328922160) (lf 1925227) (lf 1925227))) (node (node (lf 1946296333) (lf 3490145) (lf 97859890708516) (lf 1946296333)) (node (lf 1071961176664260774) (lf 783712100156669976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 9298140914424935563348) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867109) (lf 111057050402890) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161436819) (lf 1135014318145765392) (lf 7231952430489609371686) (lf 14161436819)) (node (lf 1515577) (lf 1117015860944044056) (lf 1515577) (lf 1515577)) (node (lf 104575551798932480008470554) (lf 1099000913752653832) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 882780298319003656) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386137229) (lf 954870335869190202) (lf 115455969345584) (lf 103914386137229)) (node (lf 1581121) (lf 9297996778346138517550) (lf 1581121) (lf 1581121)) (node (lf 123709958095008) (lf 107758515421220) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658034753) (lf 9002956938666584981512) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 828743699055116308) (lf 9463472261)) (node (lf 3288653833) (lf 7822203192758487072784) (lf 115455969345616) (lf 3288653833)) (node (lf 12249124504285802479628) (lf 9298086860234290741312) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7584211023) (lf 882806688410271800) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723143) (lf 3539313) (lf 891813885987192868) (lf 5301723143)) (node (lf 63225878470707) (lf 981880382318559256) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704818709) (lf 9298276023513268551766) (lf 5704818709) (lf 5704818709)) (node (lf 16980582645) (lf 127550328922192) (lf 16980582645) (lf 16980582645))) (node (node (lf 954848892909928580) (lf 123151745310744) (lf 1044926380263669798) (lf 954848892909928580)) (node (lf 33539064487979) (lf 7822257242551085383708) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321755) (lf 1004418175020449804) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658419804) (lf 801715503818473480) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 188431) (lf 1116999922857476160) (lf 882806687403638840) (lf 188431)) (node (lf 1630403) (lf 8043735274921919152174) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 134148203995172) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 909804095509135372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 8560117993903508357140) (lf 13355835527)) (node (lf 10920940896786848202760) (lf 7896071233846752313360) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 8781650092016033906830) (lf 9298167925027583557696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722499121) (lf 1004418178241675324) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398541) (lf 3375485) (lf 107757508788260) (lf 44533509398541)) (node (lf 12416606357) (lf 1116994970222805016) (lf 12416606357) (lf 12416606357)) (node (lf 1098999269653364932) (lf 105015709261880) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130775) (lf 122610311331932) (lf 16712130775) (lf 16712130775))) (node (node (lf 84626873552489231146975240) (lf 1008913529384468508) (lf 101160438923312) (lf 84626873552489231146975240)) (node (lf 68723839311931) (lf 8265069172313467502620) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241820701) (lf 1004400583371014164) (lf 6241820701) (lf 6241820701)) (node (lf 1056887) (lf 7453313342881852227592) (lf 1056887) (lf 1056887))) (node (node (lf 1564815) (lf 1008922877850550356) (lf 990893080339775544) (lf 1564815)) (node (lf 15503909063) (lf 9298276001523035996206) (lf 15503909063) (lf 15503909063)) (node (lf 7315693605) (lf 1004411579695415334) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 990868890009862156) (lf 3522833) (lf 3522833)))) (node (node (node (lf 5033271307) (lf 3293523) (lf 9002956945263654748180) (lf 5033271307)) (node (lf 12617859212) (lf 9150539902853831098384) (lf 12617859212) (lf 12617859212)) (node (lf 102158438002440724053245970) (lf 8855419053356566134862) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 122608700719172) (lf 7852679251) (lf 7852679251))) (node (node (lf 87970662154376) (lf 878297594512916496) (lf 1044956066809085988) (lf 87970662154376)) (node (lf 31339772796967) (lf 1135020364117164056) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120885333) (lf 801715506838388744) (lf 8120885333) (lf 8120885333)) (node (lf 136905775554793) (lf 630578721870413832) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286173) (lf 1080959579020197934) (lf 1098986069003108400) (lf 1286173)) (node (lf 12953559197) (lf 9150566931048665137180) (lf 12953559197) (lf 12953559197)) (node (lf 1135030266232520860) (lf 990873288258060308) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 882780299124572168) (lf 2056431) (lf 2056431))) (node (node (lf 15100813469) (lf 1135026965952036954) (lf 9002956967253887303740) (lf 15100813469)) (node (lf 50033081278475) (lf 8855446061760190873654) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911047) (lf 882810541734133802) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 882782500026875916) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 8117477196528920117260) (lf 155655)) (node (lf 1335331) (lf 1135030264486920288) (lf 909834882237677636) (lf 1335331)) (node (lf 1053962173398212802) (lf 7600923351756606799930) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1908841) (lf 107758515421232) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3359067) (lf 91262686642212) (lf 11476770955)) (node (lf 1540236) (lf 9150548910053085855760) (lf 1540236) (lf 1540236)) (node (lf 118211795902611) (lf 9298167932724164952142) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 1004413780866187334) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570224147) (lf 927831143100301328) (lf 801731996492890150) (lf 5570224147)) (node (lf 101717107957927) (lf 1135023662652096536) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967253) (lf 1004411577682149384) (lf 8120967253) (lf 8120967253)) (node (lf 136905641238713) (lf 7231790284410349322248) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736280084) (lf 927848737836482614) (lf 111056043720752) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 9150666010240467468316) (lf 16980091037) (lf 16980091037)) (node (lf 778331) (lf 122605479493652) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 9002893888271801679880) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3326259) (lf 828743699055018004) (lf 1335443)) (node (lf 127005875364007) (lf 6862891436130552741904) (lf 990900775847329862) (lf 127005875364007)) (node (lf 7315529797) (lf 9150593969139103825978) (lf 7315529797) (lf 7315529797)) (node (lf 16040943787) (lf 134155384815664) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940485) (lf 3342691) (lf 111055640854564) (lf 9731940485)) (node (lf 3288719377) (lf 954848888546885656) (lf 3288719377) (lf 3288719377)) (node (lf 5704933397) (lf 9298239993616737894484) (lf 5704933397) (lf 5704933397)) (node (lf 13724918087124272316500) (lf 1004423676739420234) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182728842672787832836) (lf 107214597963800) (lf 846767996659007526) (lf 10182728842672787832836)) (node (lf 8120639543) (lf 6862972507520915324956) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439131) (lf 1004393985764278284) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 74774038741000) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117288054694580748428) (lf 954868685058244672) (lf 127550597431344) (lf 8117288054694580748428)) (node (lf 106115557171361) (lf 8265006131814288850990) (lf 106115557171361) (lf 106115557171361)) (node (lf 942181) (lf 122609103093796) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 9003056017858387312648) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 990873288056373268) (lf 13221666949)) (node (lf 3825606693) (lf 9150368766067990708240) (lf 134148204101712) (lf 3825606693)) (node (lf 100949364644900102929465414) (lf 9298113881832055013440) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 122607895183416) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 3309941) (lf 101162317971492) (lf 13892722831)) (node (lf 12282388627) (lf 864791188308672536) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 9298239996915272777818) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 134155384815696) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159251) (lf 136350381572120) (lf 891810587452260400) (lf 12282159251)) (node (lf 103916399648939) (lf 7600923335263932383260) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398294557) (lf 76973062479884) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 909801896485978120) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319063) (lf 981897979403911246) (lf 9002893914660080746552) (lf 1319063)) (node (lf 15369674949) (lf 8265105211006091182126) (lf 15369674949) (lf 15369674949)) (node (lf 1990851) (lf 860285396503117862) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 747674507178983436) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3359055) (lf 7748515297854340235284) (lf 1122313)) (node (lf 10994736874783047434250) (lf 9298023783451228373008) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412305) (lf 8043735292514105196622) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225344864161882050265136) (lf 1004411581708681284) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 82209907429028706310520840) (lf 3506557) (lf 108857020432420) (lf 82209907429028706310520840)) (node (lf 12685090965) (lf 981890277923356696) (lf 12685090965) (lf 12685090965)) (node (lf 1761367) (lf 12818677855) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 134155384815724) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 837765199141748782) (lf 1098979471933243440) (lf 6107389979)) (node (lf 106115557187741) (lf 8043735265026314502172) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890977949) (lf 882810540257738772) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007711) (lf 828737105475076104) (lf 1007711) (lf 1007711))) (node (node (lf 2214830097) (lf 981902377450422358) (lf 882808886426894396) (lf 2214830097)) (node (lf 13356277897) (lf 8265006136212335362102) (lf 13356277897) (lf 13356277897)) (node (lf 15638241477) (lf 945860936248999974) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 7231952416195958210572) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3424553) (lf 990868890010124300) (lf 1106053)) (node (lf 417827) (lf 819734300642705424) (lf 9002920942854914785348) (lf 417827)) (node (lf 8634058124478159274122) (lf 8855301948771138011194) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175145191) (lf 122609103093808) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476885643) (lf 3490139) (lf 91264834125860) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 9150566924451595370512) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 133605361377491) (lf 8043744303011894837332) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 945864779774967878) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 963877532305375248) (lf 909818389160394790) (lf 10403094675)) (node (lf 135802102669479) (lf 1117010363385823256) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956272724) (lf 945830694914506760) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153058410315284664) (lf 8559955857719852957704) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86322065875085) (lf 963877534855512118) (lf 111057922768944) (lf 86322065875085)) (node (lf 516155) (lf 7822239238048180518958) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 122606686879780) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 909801898767892488) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 81369229459476) (lf 1409359877)) (node (lf 1035927981061849222) (lf 8264843985735028801552) (lf 1044946171204337738) (lf 1035927981061849222)) (node (lf 7315529741) (lf 9298276008120105762874) (lf 7315529741) (lf 7315529741)) (node (lf 1126030764498567338) (lf 882803389875388466) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1171471) (lf 3244397) (lf 127550328537124) (lf 1171471)) (node (lf 62125695688721) (lf 1116978477548142616) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135158341) (lf 9150566962934502342742) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320661) (lf 122609103372362) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981046451145187332) (lf 116559171977240) (lf 8560172046994641551398) (lf 10182981046451145187332)) (node (lf 66524816023577) (lf 8264925057125391384604) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675210) (lf 1004410478438940684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 7231871349203642138632) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615890572) (lf 963875884313002048) (lf 1044932977333436466) (lf 8117414157133615890572)) (node (lf 1153027620231151776) (lf 7822347324439237607470) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892581) (lf 115455096930340) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 7453151215494289850380) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 6789203541226405904404) (lf 4764803079)) (node (lf 7046897701) (lf 7084387473004291375120) (lf 1098993765584830546) (lf 7046897701)) (node (lf 113813078204559) (lf 9150548936441364922432) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 101162318291000) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 3408249) (lf 103359462211620) (lf 13892706439)) (node (lf 16308920467) (lf 1116992771199516696) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 9298276029010826690656) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 115455969452114) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 878301993364799516) (lf 990889780730806320) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 8265006121918684200988) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321749) (lf 860278798225293332) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609606975708) (lf 1044909887320358920) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269911) (lf 1080977173353726030) (lf 9002920936257845018680) (lf 1269911)) (node (lf 12027736550504854511682) (lf 8265123225404600696878) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1876069) (lf 1004403883113906214) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 8560054939110678544396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9739988966106397196292) (lf 3539279) (lf 909808493958610964) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 8265069165716397735952) (lf 15772016811) (lf 15772016811)) (node (lf 7583965201) (lf 9298113889528636407886) (lf 7583965201) (lf 7583965201)) (node (lf 140753663541480) (lf 122608700489796) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79724190736521) (lf 3441023) (lf 1044946171204288548) (lf 79724190736521)) (node (lf 103366442500244) (lf 1135012667535654936) (lf 103366442500244) (lf 103366442500244)) (node (lf 118211661586583) (lf 1004384089891045384) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147497) (lf 6789032397843495747592) (lf 8121147497) (lf 8121147497))) (node (node (lf 14698127515) (lf 954858789453594670) (lf 103361341259824) (lf 14698127515)) (node (lf 16980091067) (lf 9298113862040845713436) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218709) (lf 909832138022010900) (lf 139103322218709) (lf 139103322218709)) (node (lf 115457138689183988937637950) (lf 846751502105542664) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346521) (lf 1080981569252753494) (lf 7453376421863937851452) (lf 4362346521)) (node (lf 13289160840) (lf 8043708257722201391158) (lf 13289160840) (lf 13289160840)) (node (lf 7047274567) (lf 1044940128051331110) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 828739304498331660) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 8560235083095773691916) (lf 1597573)) (node (lf 1315106069256880132) (lf 954842291477086224) (lf 1098986069003206724) (lf 1315106069256880132)) (node (lf 5436432397) (lf 9298086856935755857978) (lf 5436432397) (lf 5436432397)) (node (lf 16712016101) (lf 115461539381296) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 3408225) (lf 1098969576328445988) (lf 1155085)) (node (lf 96218744414351) (lf 9150666003643397701648) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 9298122900026426048596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 1044943972181205062) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 1080953530431176720) (lf 1044926379994775590) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1117012562409111576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 74774039224328) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 801715503818375176) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638221) (lf 1116999922186387510) (lf 127550328799280) (lf 103914654638221)) (node (lf 1564859) (lf 7822257252446690033710) (lf 1564859) (lf 1564859)) (node (lf 6510321745) (lf 122607894986788) (lf 6510321745) (lf 6510321745)) (node (lf 8658067521) (lf 74774039101448) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 1098959680723779604) (lf 2483200005)) (node (lf 2617548809) (lf 6862972500923845558288) (lf 1098989367538319434) (lf 2617548809)) (node (lf 7315628045) (lf 8265069192104676802624) (lf 7315628045) (lf 7315628045)) (node (lf 8389533805) (lf 1004418177570586674) (lf 8389533805) (lf 8389533805))) (node (node (lf 3154239499) (lf 3457393) (lf 97863783039012) (lf 3154239499)) (node (lf 62126769446929) (lf 927837185984806936) (lf 62126769446929) (lf 62126769446929)) (node (lf 7852499029) (lf 9298167937122211463254) (lf 7852499029) (lf 7852499029)) (node (lf 16443662549) (lf 122609640030288) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537312389) (lf 119859854393368) (lf 990883183661285414) (lf 10537312389)) (node (lf 136902151184567) (lf 7084369465202851627036) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 909804096918732812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 8560036922513145774088) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778273) (lf 1008913531800387648) (lf 8117414170323392626744) (lf 778273)) (node (lf 614467) (lf 9150512897748741242926) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 12818677796) (lf 1876131) (lf 1876131)) (node (lf 17248821441) (lf 828739301008506892) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 828743700665794580) (lf 11208302727)) (node (lf 7046832137) (lf 9297996761853464100880) (lf 7046832137) (lf 7046832137)) (node (lf 999912930287337614) (lf 9298140903429819285568) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 882808887433527356) (lf 1974385) (lf 1974385))) (node (node (lf 9346855575561) (lf 3539321) (lf 103361341259812) (lf 9346855575561)) (node (lf 133603213598867) (lf 963872580610506776) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330671253) (lf 105014501302310) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 1044956066809110620) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 963877533110681628) (lf 882806686598234160) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 7822347314543632957468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321693) (lf 105013292957716) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054572732) (lf 8560090965708674318344) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1237135) (lf 963886881576763476) (lf 8117513249515194957880) (lf 1237135)) (node (lf 14430101703) (lf 9298167915131978907694) (lf 14430101703) (lf 14430101703)) (node (lf 7047258149) (lf 882796792805621798) (lf 7047258149) (lf 7047258149)) (node (lf 3440913) (lf 909804095509233676) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1138699) (lf 3162451) (lf 1098959680724140052) (lf 1138699)) (node (lf 129205167055019) (lf 7896161305839299887120) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618231379) (lf 9150548944137946316878) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541480) (lf 1044942872669577284) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79724123619464) (lf 107212047581200) (lf 127550328799268) (lf 79724123619464)) (node (lf 134153036513428) (lf 1008919572671741976) (lf 134153036513428) (lf 134153036513428)) (node (lf 1108007568553853078) (lf 860278797419986952) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131065) (lf 630578719991365640) (lf 8121131065) (lf 8121131065))) (node (node (lf 14698111115) (lf 981880387217866798) (lf 990899676335603760) (lf 14698111115)) (node (lf 1581245) (lf 9150548916650155622428) (lf 1581245) (lf 1581245)) (node (lf 1135030266232520916) (lf 122605479264276) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105567) (lf 846751503984590856) (lf 2105567) (lf 2105567))) (node (node (lf 6510092321) (lf 1135024766928781398) (lf 909830486070214716) (lf 6510092321)) (node (lf 15570862216) (lf 7896161326730020814902) (lf 15570862216) (lf 15570862216)) (node (lf 16577798375) (lf 122606687453222) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 882782498147827724) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3506479) (lf 9003056020057410568204) (lf 1597575)) (node (lf 3691307015) (lf 1080943082922508304) (lf 990899677409542212) (lf 3691307015)) (node (lf 7315628107) (lf 8265105217603160948794) (lf 7315628107) (lf 7315628107)) (node (lf 7315742795) (lf 7248535600) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720907) (lf 3514795) (lf 101158828245028) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 819740897712504856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 122609103142986) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 107212852920344) (lf 828753596270444582) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 1135030259721961496) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357961242) (lf 666609717040283660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 909801896485879816) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572181645) (lf 963877535123947578) (lf 1098993765584617520) (lf 121506572181645)) (node (lf 96716463925156082222497824) (lf 7600923345159537033262) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1153045214564941984) (lf 122608700391460) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 8560280116893024223240) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 846758097833033748) (lf 10000343173)) (node (lf 7046832167) (lf 7895990169053459496976) (lf 1044956066809086032) (lf 7046832167)) (node (lf 12249124504285802430476) (lf 7896161332227578953792) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7584210991) (lf 1004410481391730744) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3178869) (lf 909828284765110308) (lf 5301985295)) (node (lf 11289668611578869858322) (lf 1008901980485435416) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7852433429) (lf 8855446081551400173658) (lf 7852433429) (lf 7852433429)) (node (lf 136905641205973) (lf 127558314950736) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237015) (lf 123158389325848) (lf 909820588183650346) (lf 1237015)) (node (lf 32439015923739) (lf 7896044218846057807900) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057755) (lf 990868890211549196) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419772) (lf 828737101985349640) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778263) (lf 1135012667535679552) (lf 7748515317645549535288) (lf 778263)) (node (lf 1663171) (lf 8265096203806836424750) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 134155384815652) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 76971182948364) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3375437) (lf 828743702544842772) (lf 11208417415)) (node (lf 10920940896786848186376) (lf 8043645186436697161744) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 6510223439) (lf 9150666030031676768320) (lf 6510223439) (lf 6510223439)) (node (lf 62129454063665) (lf 990895278490615868) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398537) (lf 3391869) (lf 1044942872669356068) (lf 44533509398537)) (node (lf 16443187379) (lf 1135009369000722456) (lf 16443187379) (lf 16443187379)) (node (lf 990909030104334484) (lf 105015977697340) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130743) (lf 127550597431391) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1080971123422527516) (lf 945857082320945200) (lf 1269787)) (node (lf 68723570860061) (lf 8855364982673246896156) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 860288693830090772) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 828737103596027912) (lf 1056879) (lf 1056879))) (node (node (lf 1826959) (lf 1080980469741125716) (lf 9003002001051137835064) (lf 1826959)) (node (lf 14430036103) (lf 7084387493895012302902) (lf 14430036103) (lf 14430036103)) (node (lf 7852564549) (lf 909832139229970470) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 1044912086343614476) (lf 3178773) (lf 3178773)))) (node (node (node (lf 5033517067) (lf 3342675) (lf 9003001981259928535060) (lf 5033517067)) (node (lf 1540266) (lf 9298113855443775946768) (lf 1540266) (lf 1540266)) (node (lf 102158438020455122562727954) (lf 9150566958536455831630) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 1098986074036666436) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 878301992559493136) (lf 1098999263142838308) (lf 1204243)) (node (lf 65424767508531) (lf 963886874261880856) (lf 65424767508531) (lf 65424767508531)) (node (lf 5839167513) (lf 1004400582565707784) (lf 5839167513) (lf 5839167513)) (node (lf 136905775554745) (lf 666607514057605128) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 33537050976269) (lf 1080971124630487086) (lf 909835981346619440) (lf 33537050976269)) (node (lf 16980123837) (lf 9298140883638609985564) (lf 16980123837) (lf 16980123837)) (node (lf 1135028616763703452) (lf 1004423673115541524) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056415) (lf 7748515291257270468616) (lf 2056415) (lf 2056415))) (node (node (lf 12953329809) (lf 1080987066810892384) (lf 990895279363031100) (lf 12953329809)) (node (lf 129207314800843) (lf 9150593966940080570422) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911015) (lf 122607492284464) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 9002893890470824935436) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p38264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191432185cc91a3234c4684ac786620c9c1968ac6a73f17ec30d539d80ae00fc03a500d883610d4806539ba0da129c90e5399a0fe4884258924aa72f1dcc3bd874e97d70ecc01c812b25860f1224cc69709312b3e5f58acea72b0f041dd84e2a72705ac05181a4a7231e9c3a8538f8b221b941ee84f6a71b45f482684b1233d126608e8498a7170274510538995da0d6c56e5387877e18b42e653858b7a007c1174353872e0d4a40cc62100f616b413388a7107620625f5c32b064a2faa567cacf063e2bb29c1c11309354e0600b801f00e94dfe00d8074a6fb015c117537b8b1e164424a53798c0617fc3c6537784d60d42160c20f05814dd61578baaa6e70f040898498a6e31c941a952c18f4e4b029b7c7ab07594db61e0849890af08442fd822a9037215c40d536b81660a4a1aac39706a94da61cb872506a94d9e0fc80a901f10a861cd82a0a6cb0e540fd83a8a6c70a749b0c6510c9a1732289c4e90a25168e3d985a287631edc1d8535fa6be4d847fc841b20354d869af936108323ff29b0c41f26bf402c80384311fe94d769ae8f3f01b63f429aec0dd01be3bba9add03d02aa3cfa9acc77b0ee21c4a9abc7930e814d56210841d243d214e4498852a6a7041401b84b3254e4d46950812a8fcb224c3f252c390aa1f9e41d87e6913b10c42198efc8fdf16e42dd873085e71e8c1ad81e902ce0e3c44a8897113a23b4470889f10621fbc42292c3030e495415c8121063a0bca937c60524dd11662c680c708b14d3e1ca87b704060eb29a6c7b704060eba9a5c63f07260abc0598290a6931e4c38c86370a921d0c334934791be238445a5345818a03e29a1c38126831eac1d7533f8f2e0e8299ec5850f3e11c42cc533b83fe0eba3acc0a901461d6402d802aa673176499bc03111954cd64098802a66719fc25f810302560b0407e87dea6634bfc3d2878ca65f0ef42c9859107c54bee10092faa64f1edc993532d8e021c243c6532b82aa12fc095407f80fe099a410c26d04de103207ec8d9104103de07e81c901ed4ca615482b314714c9e2c682030b454c9606380f4a6474c8c2f085dd24494c8e87085d921c54c86124823d21194c7e851823722154c7698e92150bbe491a98ec5d90bb6485a98dc11d09390c0e1c88302a5930e349645319877a017406883e2a5bf0ef42c992df1bc94c5e183926ea62b00ac93a82d5062d4c4e0448408a62305bc0b58408a61f164493b802b02d20782986c83d261723b440d5309a04a08dc81c53078b0a16640c29305912e4c0e47087eea603215c43352ff8e421c7c2e652fd83fe4bee06280faa5f342a488882371e914bde3128654845b084411652f58112102a937c21124dd404e8cc841b230d3fde80992151fee481a809d2f5083a106c80952f5a46210d480152f38c52102c20380230e4e1732978c23721f13e267be8f9708363e22977c39507614bb62f287070c354bae0dc80e8a5d31c8c2b68754a5cf05942904ff78846106c7fb52e58c7e0aa433552e38c7e086c149528b8b26034494552e18112103296fc06307c54b7639384890a654b6e2b683890ead4b667be8f97086a3bda96bd2d7242a10cc80952d7886210dc7fb52d5a01e490421a9210a5a7031407b52d18b0a07dc9648599259f2114966c89f11394b2e0ff80faa59307dc1d252c78722086c31f8293037a0c12962c043251e00aa961c71d02ce0d0a960c6430f194afe2c783970e5e1e320d7c6110e1506b60d681c5035d4af62f9805107a94aee40287cb91b61f2a95cc6490ce94ade10087b725291c56399857e8e231c543b98710a56b1ef442552b38e6a131435452b1841200d410b48cb8412085a427c84f115f232c45752af8e6e1aa23e0c7c1118a1aa2956c6e9029e0c5a955c5c70b660f2a954c4b3020a04b2953c5e1042d4a96374814f09e94a8e09692a190121f8e45887e28ff7070c44488e10ff54a7e37e87030f194a763238674a537192415052998e4614ca94bc1cd038e13d43c684850c56173294ac58d0b454a4e1df92928cf317ec186805f045d19ce33987750cf14a4e316809308154a462e686550d121e32947c10f021a0782946c82111b222fa945c65308b14a261cd865305414a1e1cd829ea4bb164c329845c8eb3063c0ca80a303c2043492e47578eae1dc43ac525d842202b4015818f032a4972942c59308b12176449885c90af23b445947bd8f7a215a431c8b910c54a061dd92809027236440948ab883e45da43dc7c110f51efe3df88aa90b31efc42c52838de63f8a940c5e909b60f2a14dc39b053549fe41188159196205293ec1f10b0a11b4036859924f703b493cc89b0fb322e43ec52778292053401552758296051c01552738b1e031c061802b091614cc298862908150ebe1ca83aea4e31c8c0b78532a4df018c11747c9906223b446e43a3871a0e8a3e3c63f08d61e7c2c380b303ea166444a889b0f921f1c44387d9116e1484074926d884619a2935c5090a0e13ec58752698cbe19748f0526788623e4a932c1c7039e06aa931c16b02de1032930d261239a10d48dd5261884610748e2497f8ef21dc4138835491fb23f44dd8905055e25aa47ec8fd12fe0aac48c525fa4be197432c916ca4bf45bc32f920091fb0ab415b88fca4bb017c0f0525b855a0adc5235259808a0f2a92bc4a3096a41e292ac1f70741) (ReplayFast.packedGroup 6 0x19a2a23c6370f2615840b2871907f61d0ca108520a88b1d0ca21c7f711d1510606380faa87f059c290543d84f20a02a1dc261050150e60629366a86f0f642e6543580ae08b2a19c3e901f550c69f18598a5d74bac0c4542f8bf608b2a16c1fd252950ae0b78534a85318f4224542783a203d2a12c1650a9a508e38c8520a84320ec473541f82f21cbc29a541d87ae115aa0dc125030d50661eb845b0cdb1e0c27b46678cda1d7c333541783d250563d083a2a8271f6c4225411818a4a1aa07c57327f9503606293f0a8171e8c1d192cfa59e1662a04c0b50891501e45b866aa80b109c7e948bd908e22f2a01c2010b41500619582b1073d4ffe1009294a7fb07f42d053fb8c7a19aa9fcc59927ef4b3445d53f590ce1f4a9f9c0c504d64fc63249286a7df194c94353ed8c820a4a9c6d3b127194fae07593e98fba19aa9f3c87b10a14f9638c851ea7c71d0c4588896a7c34cf49efd27901d54f7612290ae87630e541d847c58f8a22529edc1fb25dd4f26029805503c14e9e3e187fca4f711c493d933ca737070c452537781d219a43eec7dd11794dae323845aa6c7006403a53558bbe4f129a9c3d709ed4cfe38c88b8a66702d4075532b8c8e19da994c03927894c8645b8668a63f192414e48399072228298ac7410bb21d0a94bc213252d1d660218758a4e703049394819841a2062179c54105e54c1e1cc93148f8f14f43e3429f84220a7a979c39b26c54b9e1079332a5c707ac98352c785524b1a96fd3b127354b5e990931ea5ab00bc99552b38bb24aca968c5e1255d4b0615492e2a54f0e349685255a5ae4b52567c3972791167e2c6859e91e7161c9d348f188464d52477c72125810f2e1df83ca91db0e4c9b548eb87364dda470cac7159d237e15a932891b70e3499f48d984124d4a311c59125bd01fe311807e918b1ed433a4821877e208245cc58725cd227e01b92a691271784465488f877e4bca0d7c6db035d0afe10782be874b0e341d2429187260a42132c20d04c909a6106826884cf083413345998b0a16621e7c3b5079d0f561da83d4860b0e44182429387260a4a180c39106010d061c78340852b0e4c14a428f87260a3a131c20d04c50b0e10782c290930e3492a43a1871a0e821cfc38d073d11f61dc847c87a30ed41e843d3876a0f4a23cc3b908f112061dc848088f70ee423d451d8b0e1472290c5870a4111262c584488a37161c28d47d190921f42040c8490101211e42488469073212441c47dd90921f720e1c89f03851fd644f87f490cb227c432486d913e21b241dc89f111d1f6e44f87da8fd7227c3f5400d90760032406c83b10191f3e41d87ce904f20ec41347c391261f0a43ec89310f922de45c88b690d722e4435481d91722072458c8e111bd2226470888890c32384430483391c220ca400c8ed10011f1647687c4910f23b4443486791da219a418c8ed106120a64768828914f22c4462488591622212441c8db110521ce46d88728f7723643dd487791b221da3b7c8f10edd2296479876e914723bc3b7480191d61dba2d6c8a30b591ffe45385ac8ffb22942d641c38ffe070a3fcc7fd03851f4640081c28f8b1fe40e140818fa20202006c7c500191f0e3e1800c8f771eec00642178412176410b53d9808e135c9dd4343871e0d0a1a2c38f0689147e2c3851e888f162c223444b8b16112a23fc3b908fd495e25e9256a74b0e5c9d252998b1e4a622d1c58d0b454dbe1ca936e8763080c1d8537d84224df292cc3bb24b14e1e1099386a6e30e5c9b8538387824e0a98bc605262d4cf60fa933ca5931e8c964534583fe4d12988c3bf26214c4e1df9312a6371a5c98d52e1877e4b82958c5dd25614bd61df92f4a57b0ed495e52ab808a4aaa96ec58f25b94a6e1cd929aa4e315b4938429d87360a72151c39b054511762c9845ca7af0efc92c452f8b1e14ba9ddc3bb0795103e1df840e88130efc2044407877e101a22bc59308ad11562c9845488b7164c22d431587320c5218cc39906310c6e1cc831a892b0f0424a4357872e0d5a1a8c39706a10d3e1cb834e845f0844117422b842208aa118c211046112761e0849c892f0f0424b4229842208a227cc59109f113de2c884f689eb164427a431387320c4a18bc399062d0b6610a82d884f3084c13c43e3877a0f8a205c3bf081510361df840c89370f0424d44f18b2213c2279c59109e50eae1ca83aa875b0e541d643a9872a0ea229bc58f0a6d14ce2c785328a63163c29845358b1e14d2931c3bf24c516762c6859c8b3716342cd45a18b1a16829c2c3bd27754dee1e0937a8b97172c9c2534383f64d0a952c59125494ab61cc92ac8cf3084433c5281808e4a029eac0fb00b608b2469c8990fd3234c3f4429f845208bc2ff829ea7a70a6c06680c500e94f4601c83c4a79f04b4961d2c30789203e469880e9057234c41553cda51a0b029e5c6490ce14f26135834ea78f05b40d253c58d4e4f0e1e28853118d4f060818beaa77f07ec1d753bd8fca231a9ddc0630c0a0f8a9dcc2150e4a1c7c16c53b7819a032401543c587660f129dac5bd003e08b22cfc56f0b3d25fe0ba897ea7674e8433753b1894a12fc25d906689330f0424c53af8736031494d53ad83d20d6c9d5c163030d4ea625992188fef21243fb53a782ce1c7423b851ea74b1c941a853a38a16141c27e8b0aa743)) (q (ReplayFast.packedGroup 6 0xc0437d82b90d360bda610c76f03d607fc6158b872b0a09849a280972aa22c8c2ac947918422b6aac6c76f03d607fc6158b872b0a03149a2957f0532025caa8958d16422c8c3cd8559288a512c56d558d8ede07ac0be81ff018a4d14abf9579066649bc2e58c2b170e165404b9551072a1e7c1bb83af0ee21ddca3c955d2aaa182c92885fb26fa4bf2928d2510afa5624ac5c213018a015caa09459252655940b98536aaab2c94a228adc8edf55e419981ff18562e1cac280c5268a55fcaa895550ede02a4558476f8f1e49bc0548aaf153e0e443698aad0c6e2abc305858528f22a84235871b0ede18f4aa08aa48edf198c45b876eab13469c7d28249220155e60ff91e2aa6b093485755238bc60f12615c33917c31ec49774b87ab161434abc879503e207fc0629345010e55fc10c82610426025cac280a9014e09eca3c8555075e0ea43b983330b9649bc5f08b87167211ac0a08599113220ac18286d72aee2dda5f0c55503e230ac31b8be09843058c1af953497c31e540f8944517c2548c0a0889910560c1436b9577184151161af9444985730ac1af9588aa6b54d4a3b558b83fe0c748f15589970e30ac2ac947702c654d2ac3d58704aa091c8805587a162093c8d34f659eca561c862824922c5561e12b8251213d3d9679f8f6504963c62ac2c377297155e60ff95790666478aac1c50d0a0632f2ac0d27500560b1c18b557f854255f63ba9554aaf70b2c1a95579a68a03140ff8377075e1dd415092fd072a1ddc01e85cb0426021c02b802b2aca49bc3d887732aa2143428184f1197955de93b84f6a58b021c10992c4aaeb1b4c19486faaae7141465b55718a9a151c651556f86520504aa9c6d30609478e1bb83a8984f309c8f086f724a5309e37986f923c52e0e6138ccf17060d7caa9556d8a0a142c648553d82c60d7c38d953ca7f7182c9fd556b829e13e2ab4c7192861559e0b481a4a4174d7c478920b086a48caab2c11b022e0782ab1c48b0af955862aa85570a7a2dfaaafc48309e155762aa85571561556e24184e2aab304d401548d391a60572aabc5550aae153c5b7555586ee0ebaaa9cc851996333c6609447170555461bd9340aa9f07f42b8859caa9b5534549845f14e5553623684631909552e3cb87190a9251b2aa4c39702da0782aa3c5670b415366067864729b155160b68354aa871dc433a5539aa72332aaa0c65301a2116aa87c1452a1d20ce419883eaa7f4c3414854ad86ea52b2a9ec831068954ee38e943eaa73117c6445537aa6e2a4c2358a96aa6f11b42378ccaaa6b53fc0c453218ac218dc3c981eb08d6520c9909430aa67079c3c9809d29814bae0f387db0fea4baaa98c09d03ce11b4a41952fa4f203a29b4c16d26d154b61358354aa57033411282a08ff31fe40745529890613d2a88c6532a21549e14d81d7063554963db85a0aa4707ac2359482aa431c643a1551f855e19a2a8ed4ff030d546e435889aaa33140c6275517829e13da5dbc0b501662edaa18c795286154569db82a0aa270f041df8530aa230344150550f8dae0c0aa86c7d110dd542e0b981e0aa134fd407555078ee21dd4a82c5352a0707449424c238e361c646115501a8860622a7fc7f5106d51160b1871b288a0622990c89b0eca4c82a7ed4430e8153ee1369286a9f30d14290883b106d53de0e88534a9eb120c952547986ca51e29f7c0d127dd53ce038802aa9e31e043aa547383fa51caa77c1fd0b4553b6396827306a94f2601f93c9005553ae9e48074a9d3074407d54e78402168aa72c83b02ca1c640e184eb0a3d538e1ed8456a9c33ddc893823721ad537e0b785670355502e0fb940aa9bb05e41a95013a02645d2a6dc2010f524a52a6cc3db08b5535e1eb83eca9ab3e5479082391e65534e0928184a9a3222444b54cfa8264b22a66c06d01d5532e2d892e0a9930e8ca63c189298b1fd442254c3816a03a2a33d4670789530631b948ca97f0fe494554bd83924a52a3fc7a7257151e6a3f826b075e07140e49478a9771df4a2554b98f6a4ceaa07c7a9281d4da61359368a61f029498754b784c251d60b19474a96b18fc960881b0cd152ce0b4816b005551d61af9474a68307fc9a054b182de06aa3fcc7d90ff152be4448868a95b05b49b4413382d204cc0d454ab8ee61dec3aa54a98f521c943aa54a79fba3f4c20c8fd6a94b10748bd54a38dc21e32a50c3fb293f190422446918d221e32a4ec1fb29371ed41d754998c820a42a4bc775054151ee0b6947aa92b5254219842122e552568bb841d2315524e3158278a9231c8c2b28754a91f1eec40188caa91b02cc31f9376a917058c1ad8188a9130d843cb83a2a90f079ca41945786be515aa42c0b3055603a2a41c55929031e542cc547f84d61dc43ba835503a2512aa3ec89b116e1f6444a930b056a02cc31f92e511da0914075547b84d651e6a25877d06a951de0b194758e360d12a39c7b30b4151c63cb946ca8df1ed433b546d874651ae3a19469916220fa9f1c79f27c64cf2a33c80d10a9519698587d2a8c71c741fd8520a8c309bc317545fa4ea0c62a2ec0bf0895516e3978536a8b3029c050802aa8af058c2ac81eb112e4c0c04e8188a8ab11c415b940aa81318f4a045453808602b2a28c3a3282603a2a27c0c301f5512631f82ad28915136062944b84d64a1aa24d417117a) (q (ReplayFast.packedGroup 6 0x2dc6a7878b0ef21e1c94093d909ae0e2c6fc85b11be637bc3378659085e10546928ddf25c2148c6f3870b094a1bcc652438b8bce4f6215fc5d70076128c0c0d467119502ee2f783ce816f02dc05d89be82a7148c97040bb816e02ecade81811b1a00dc0a9880b0fca049c05b849f0ef21e1c25e84a71baa379c3c085e90d1634940bf8dd105d21d346e586cd2b8a1c4a0c0c0b7093e12f40aa8dd52b5633da05bd5bd1b1a00dc0a988031016202407e87e5114e04b40958be30d4637e4ae38bed2b7a06046f58153100603f440488a71b1a00dc40587e5025a04ac5f186a31bf237cc30e8807115e02dc66b839707160e6c1ad83610c721e846098dcb05be371c15f86850d061a040a08de7060a132c4158b970c7e228a609d5bd02a6363401b880b0fca2e325f6d5bd030237ac0a9880301fa20244538d8d006e202c3f2812d02562f8c3518df91be62fb46e8817f1a4a1e046ea84271bc52fb605b82e905c6372c6e3832105811a8e05b81e90d461aa435383610f2e0cbc6e883a11b96210416d882b1b8e55bc1604be39b1a00dcade815310161f9409585e30bae37546f783eb2b7d054e6c6803702a6232a0c0cd8d041206046fc889f030237e43518809114e4acc6f94181ab7206046ea84311be5060629c95bd1b1a00dc0ec877903961e1c2f495a90d92133c2d08de709ea2f8c0c08dd11be60ba42ee8dcb02ae4d444654be3ab7a363401b812d0fbe21dc1f38ddb1bc613a42cb847b0a9232da5c6c157025526fe25f8df893531bcc25f86a68f0317a4ae140b7816e37bcad28d8c84d32e341948ab4816f363405b81538bba37ca05dc4b91bd502de6c68269006e232c40581531bf257043c087e52b7a363401b820919ae0e5c1c5839907360e54095812d03ca02ec6238c0917422f8c4d486bd02c6050462280b72add02ee3f28d8d006e56f4096812b03ca082466b839707160e641cd83950d861b2463189bf18262fb45d6956f02c6050405bc82f038602ec05b87c2ab8357043c0c1531bf217946c68269006e232c40587e52b7a127c25e8dd50f02049c92c95c8ab971a2c366478182aa12f43c055c99a4a09a46c6817f1ba20ba46e584bd1baa571612683eb19ed57060a98df90bca363413480371196202c3f295bd025604b4ae095c51a4a05fcae3cdd105d2055c6e555c59b1a232c40588532b860f146ea55c389aa4962ae0c5611bd51a8e33f86a31b8d56f608281031bce56d46e341539b1a09a401b88cb1012229c0a995bd1b8e19fc25f8399072a1a9c376833aab7f055467b55bd9b1a09a401b88cb1012229c40188770d4656d46f384b311b204146e1c6a71b83141423e41538d36363413481211b960bd4ada8de711b2054c67b8dc31b823492adac397073249fe08e869705b1370e1f58dd50852378a6e0cd8d04d200dc6e188cb1b962024453869b02420bd43518dc09b87127c2638dd51187179c92c46a3872e0e6433d867d05b204746f342699b1a353c13482e71b96091c6e142699b1a0e5c1cc82691b8e0b7417281111b9637e416c85e10cf61a8c46188cb1012229c6e0c6f70d4d230e6c6803100761e06ade8cf68d470e5c1cc811105b21a5c6f382e5094a37e230ec6210c3a3702134cd8d1be617746e887810ef20e641cd83951b8609a41758df90ea20cec33f87370dda2eb4351827f0552230c30e88af0c7109a66f982b9072e0e6c178828704fe021c13c862d1bbe106cada400380060014134927f058556f61f58dd4ab7356e46e155bb98be0ca45f455b99b1a092467b55b782564ef4353461d872e0e6c30e861f04f2024c6ef55b5a5023752ad9d28507c556c6342810b08f956be46586a72b5b229c40455ab8bd256a602093baab4f19fc35355a58496370aad1c68b270556863bc87870e15567e1cc839b2b3b015c114551f8c7e547aacdc38f0e362002a28c7a103e60adca2855998426084414e4695892613e2348c6950d21565e38d8742a9f700ac9db94fa8f8f0abc3e35595813a079c0c454038f66500aac9c6b30d8a4d82ac8c5a12b1f1dcc27b558d8f6619d2ac5c1cf0a6d527e05f949eaaff4a1422d83ff286d55f63b994778f0619c2a09c1b90a414d160bc872f0a654b163d286bb0e1d49463d7870ea49b0304061802aa46b15c4900c7af27f93096a0983a48687058c38d834297fb1b9c18d4b878f2a14fc2cc4b838a7a0fec22f922c906b0df41d7482183ea119ca61430183fe0314180957d250d172e2ac8188860307fc61593452aa203141098261010e55fc10c95850602208405480a704f651e49a683af07521dcc19985cb24de2e0c6658ccd1702309458d883517f92e0e5c18637199d2e0e31b8b1f170649dcab9483586be51dcab7882b10692e0eac68b1e904320841809585268a554404b81ff015209eca3c934d075e2e046668c2516361e3c5c34821860207fc6159585018a4d14abf82132aa20e54054827b28f24d341d783a90ee21ddc19985cb24de4bf402b937d2b165504a2c92c50bf620845c195650c1649349009251210248d428b818116f5563627b95729843435c7bb824922dd2e1e0f287ff8ac251123b7c80d0ffd0c06ac68c210f3e1dbc0f5817d2af20ccc18e81ff18562e1c06293452afe086404b955104f651e4aae8637164a2b4456f860b0da6058c235859925c62264090882b11a2) (ReplayFast.packedGroup 6 0x37a49c28e9099f316442c98d07270a33e26e7c5910b2639049c28dce9a4f16442c98d26abf708e41288cf8ab8b16442c995fa9aff134cae24d559b0e369c690858f0b2658346a682091afe35142eb8d771aaa3a1c6c5960b076e16b43df86592ad5355630f86211ae6103c6aa4d7f9b4e3484b078d6b0f0235fcafa841f1ae5583e2c78593083658369898d72ac1716442c7867d0cfe58266bd95c31ab9581e454860cac0b129464a527b83ea49eab01c4cb2b9118c6318860c9c43135caf04da79b4e103c6ddc0970501369e6a28da70496383c2118e209b4f36ec2118da6ac03105476355ff888613a457955e7834216342c784d92bcd57f626695c4abf717c42f793bd9b1e4e146d14ee18b1a163c26a8ee1277957e617487129d0f16442c985f10bde35449c28d6c9bc316442c985f10bde37849c28e86aa1b543422455f78b22164c2f885ef1d2b37649c28e669bf716442c98dfb270a3a6a6f6c5910b2617c42f78ded270a3a52afac58f0b264c4aae3d5c70b1a164464a85031941571e2c685912adb1434ab653bd8f0216340e681d50b1e4a04ae34ee18e9a15da75fc0510be60f4a755c67d277a4aa26a2cebf1d5635142178ee09d57163c2c993131d56105477055f38a1a31daaf8cc6d0a0a31929bdc49726f6006c2dd932eabcb05f4af255ef8efe1ddc2c6858f0aee15e40d187509a4b16cc69255ed899e57223e0c7c110a157ae26895c4abd3170424e440f8b1e164c049862d081d579e3a6857aabcb1ccc2be55e381b6110c50a55e18b1e164c2048407002216c49dd55df88d62be205ec75f0b3102e605c80bd0f75574615b95d0abbb51a439f55db8b22163cae155d982564ef69de86a8abaf1d54174874ea93302fca4c55cdab9a1662aeac511109b220c42655d38b1a16442c995d31506117c53555d388da16342c8859308c631caae8c7a10c7a07cc2349407a80e0e92ae7c79f08e24cf4ae6d3f70cd5501ea038842ab8b16442c795c4ab931a2c9bd55c7834a15e2ae2c113092d570e1e0931a9a670bec1604d279a664e146934b6796de14fc5b354a78e5e05e41aa4ad386c20d7c569546d8f2e1c64a365495a92a529aa13c36f26e12a4e0e294268d472a4c35149a98ba626a26dbc7e510fa36daae0c5fb1c5956fe43e8824a8ef51dc38555bd8c3a21faadac6f30a1d56ae391852e9b870824259867d020a23646e1889ea54705fc95188ca9b87200c4048877114e370aab7c6a10c6e1832ab5c6f30c19548e104889ea99316e411654678c5a10329a8c389050d4abe12b90b29cff0a04143836b04f101e61dc810900f21eea73cc57702de160271dc16f0a6d38b6183822e9c0b1c943a84e038f2e20cc1d04dfda6a24ac26c4c77b0ee6359e36387509abf1ba4ab54d5b84e205d41a7428b82160b0c14588ca9aaf148c9c14d538076548a695c35f0d5100266cd82210012127c0c04221a55e366a004cd9b0012354c110433f85820a2e07e8802844334ac13d8dfd1ade38b46b3810306b202dc105839b072a355c14582211ab62e841748e7f07060e1444f8e79165a2f1440181e90e6a03f419f4d5b84f637f4ab780b6851709ec6fe8d67016e0e641cd84bf0515355e13d8dfd1ace02dc1cc839b0cfe0a2e73f82e91c76381417e815705162aca110cd67016e0e6471d82fd0441354e0048d531b3508860ab8ac8843f082c10f8221274d354e0c084bd1aa612ec6c44d53816e0ba411a8d5e97c707a4a64433f85820b0c17e833f0312531446d42638bc600ec46540099b36002413145ab97c62292131c0b70466380a004cd9b1ade4abc01d85e31196202c42980092b4a356a004c03b0bc6232c40180fd1026060425e8d53067a355c13282630b5600241614d579aae02da0c0c5e30301355e1458d569bc7211c46b4dc78b4e0f126e0c79d074936a62d885c10d9935be6b78d9b9b52366a6dbcdc1025536a66db84271b5135be05b8d6f0bc61784a334b8d894e2e326c1c013004202b26b7c0b7046a378a6a9cd531b8e35bc20d8d829bc74abc6f180b70466355c05b82332b56388c16f8e00ab5702dc119803b2b6a232c70b867d09660414401880b101221dc3f288a708fa04ac28286a6a8cf39fc16f82351c754abe05b82331c093b4e259867d255d37ce171827e9bc7378c2e082e11be634acad5827e9be70b7417295b505723b4ca338df2ab730c8c1978ab2a8cf00eca3388929be702dc11a8df2ab570e5c1cd8dd09da712ec2518ed2a6ef18dc9bb55a5897a0f12ab7c28b1c09000e19e80029ca70abc15b8ab49c531a2c9b64df9820a04aa6f9ce5305ca38a26f7c5c104f137ae37686a69bcf21743fe4181807606026f1c3970732377e08882d89bb70adc1578ba09bab131c9e04dd1810e09e26e5c1a304fd371e1cb839b1b1b18b404982789a9f003c9dd4d2580264eea67bc103100e4ef496a48078ba6201a66bc3d50b5211f2609c47d17db21ec42d47c782ce1c743e34a938a0a143454146a3950e28842818a92816f1a8c05b48af8ef20e643c38395115d2f8e2c580bf038526fe5078323142522be19d86c30e15201e33f89a88d47201c1cc839b0d45228e16c82f4900f0e641cd860500c608c2351c8572b3e0fd2341c6190e1502de05b8deb1bc610ac6f94681803202b230ec80d119502de05b8dd51bc6109c6f940b79bc6)))) (q (q (ReplayFast.packedGroup 6 0x17c1174f1384a608ec789566d8a1a2a427e1d0e11f8610748785641ac8243842148fc2acbf597c5908ca50a12332ab35cc5908be30e2b34caed18b61424622566780c608b2792cf13047e3c92b2cc05f2cb159962868a1eacc72834b30c50d148529c6538845f1521597eb2f8b1b0a0e2c0ab2fc50d0a16327ab2ec7750f061c4a9cdc6d302824e6ab2dc05700aa0c6a06ccfbf01b23c82b2cc30d045d5956b2c865d2ca95966880865f21f1595e2118448acab196c87b5653a0660554792565183ae03cab27c1ff25dd59362a483fb2465592e3ba87830e1559260b68352ac8f031414d5645913622dc3315643818a3ef60fc80fa9f773ef486d84231f753ef621a841b1f795906213842f1f7548de9129237083a4082b1fc1f9034958f601c84c70cfe4d52b1dc103171958e62d985af060e38b400d82d88eb308443ac527383a249ca755c4b31d550a2e342828a9bfb00d46fe54fbab3253eaaa1c77d2a855236157948ca60f171c98356278dc2589aab4c53f2ad1172e0f585caaa6711bca9954498f425122b1bc4bb2c5549ae9d1926aabd707d4af553358a824cd2ab8c5412ae1528605f94a0a8f70dc4a3d546382ce518aa42c1f3290951560fa9454a80307b4a0052c187264b0269ec49f1a791a56370869486870d7c1a1536986e64da2aa3c1fd2a8d52260f49488a9bf07f4a6f548383d6520a2cfc7a90b3d01fe106807ea58f0c9c36992c690931e8c42455a389a6568ab1ac0c726d549c62c79270ac6707140e880f8ac63005400b93a09c8312cc720562f9eca091c12a8f24ac5b01ec3108266ac57177c1e256298a461032b13c5c90b8e49dc01583df09ed58960658456aa2f1ba4a8b56238bea17dc3c6483583f620d2b0dc56b2c3558863698302ac3f0dc4b0ec26b294d546e0438083250d112e2cc951b0895586e241961982de14cab0bc1fd0b3958563c1877d0d324e820d3c1cf038e069ab09c05d03c154d612982592a69584619a822a99f702dc11b823319f524d62c980c703c124ce49989350b99583e0f481f303de282a4f9c9f30a06280ab06c1f703de2c72b05c5850b1232d2935d26b163a49ac27f8cb4ac0318b4049856d081957de32585ccabdb1df494255eb855e02cc238952f26794a9e3d192a6ab9302d4234863d089554961019524ab8b1a34366550b8eea1df43a7548b8f4a1c2a9e6c58f2a154f1610080f8a77b14f499e537b8d861c426a5c63d2b9d34f625384bf097a3a0cae48e729a43348425384bf1a7a580c6a5533582ca4c6a994c1eb030d4c6e0f581889d9707a4a454ea386460c8458e4d259a4a125a720c0371d552e3633f82c08b2f3904af68ea30b2e3b8476545979d462e342cb8e4109d23b840ef81cd1d7603e4ae952a39dba10bc75d4ea3971a165c720858d0b2207340ea858f0a723a8c2749281034e4a8c2ab854b19554a8e2c685910b1e2dc429e8b729d47165c72095ed1a7a10b475b45979c8257b45c686072bea1e0495185971d46104c75b4597abda1e0495195f509d2165c74f841f1d85165e3c487770b1a16442c9859718e6118433b8cb2a54757d47658ea709d21e243bb858d0b22164c75d844318e611ac33b8c749da321dc23e4e9589d256c2748c105020638da743c2b501d539065c683cd0c0e0fb25b3cb6716d137de6358c9f08ce29ea000c001078937b6081867f279a201a44fc209113e4cd403f4de59d463adc20a8ed09bc33ac4b008ee68af706943a8857a971b2e346994d7f8b22163c9bd4d338b22164c9de4b8d971a094467c4d278b22164c74a4cc98bd249625c6cb8d1b462e341258e0a971b164c2c893851bca0f9c6ec84271bed2df60828b8c8be312cc35342bf8bde17c4b0582bf1bf62df4afb8e872b892df65be85ef0be20afc6fd86f30f0a181c3bb870b2c1633246aa8b0509ae349a664cb7d0bde17c415f8dfb0de61e1430387770e16582c6648d2709922c12693c58f162e163458e853d1bd933265be85ef0be20afc6fd86f32c1616942d486a7118e1f9472095c5020a396a5bec7850c0e1ddc15f870b2c164f142f785f10bda571c6bf8b7d0242055469984e319f20f9c6ee80571c592df62f885ef1afe39043c286070eee0afc385960b2b8e37ec37993c50efe163c6d38d551a4e571417381391d0e57dc26b95f51bda1d4c6f0851716fa15846644e878de616942d48e909aff17bc2f882bf1bf61bccb0585a50b5216442c7860707824c6c6998d552b8a57ac74895f69a6717bc2f882bf1bf61bccb0585a50b521a9c45f80fd0bda055467c8d7f2bee0f9c6ee8e3326fa040c6994d7f8de616942d49328857f582c2f785f10b4a16a42f685910b1e0afc72083c1263635fcae484cf0d163a1cafb849d007203fc00d83c517d64cbc42581551bba341c71980fd2545396e01b812a857f0afc23a960b278a17bc2f885a50b5217b40ed81d505d60b7c17495c51d0e047c01b81051cb604ac3ef80fd04a233e41f38ddd1c664a8e699937c9cb700dc1dd878903be055467c83e70082377472d821100ae50d4951802b1a4e021c94342bfabee0afcae2560b8bde17c424f960d1bf65724b058e41094657dab06c5ef0be2181c25284b7097e39046f695fd1aa9582e24f85ef0be2181cae48e410942369c6f687811a4d4f162f885ef1b9e093cae24e9180764f12720c5910b26) (q (ReplayFast.packedGroup 6 0x10dc219920caf771e5c1ae94632842565abdcc45f12115ede04e9444af6b0fec80157b38a0a3142bd8c21304f95ebe6c68280af5b04e40d6541b8abe506a513ca2714520d7c52757ab8c6e565ab8dd71b28e95ea62b78752905b0b3c17b481d903a20b2bd3c03d0159289e1ae8361144d5e862318c829bb7376cbd08c42af4b07bc0f28a28af475e241558bdaaf430aac5e0579f94b629ec1568a3caf3b021c13f579b86d60d52bccc50d11ed5dfebbf8a66af2f22c439e579588d6298a93cd2790b315e4e3be973f2f0e4e82bc8c19704095e3e1eb9516af1b047424d5775aeea09fa451c36b11455e2ea629738ae4b0b14b928352af1331841578bacaf0f0e146b34a4d87060bc24dfca4d137e0cbc1948a4a949b299451083211499112e3ca844aaf0b15c4a395783838a1682948c78b0efa1e243ba8783070a09fc3a882130d6a57dc3139290af03496c9ba850d1ca55dfe52482ad15315dee42281550fea062abbcd77f2ef228fa9bad3752ef55dfebbf82af055631329bad375056e5e02bbfcba3056e2f22bbdd77b15215de652e82ad15094dd662c82ab17a5496ebbc925b18be0aac5ec525ba4b64dd2bbcd779152d394ebbf8e5314260ab45065781855e2e9abbfcaeb143e0aac560577d8a1629e2bbdca43055a2982bbcd25b14c95bae3c196eb2bed5dde13f83af010e0714ba44bcb8a062f2ab8cc50d2e315dd604380acaee7044c26e5771802a008c056576fa5de071c18c4681801e1a02bb6c38302620692b5ec77d0f065af2bb1c0ef2ec6516214ac0bf05292a7e5518323153d5daeb868323124d5da61c28286aecf26f41908996aecb1ad416482f0aec71e2c3c481152d115d861b88282aebf0e0c143575daa7a20f2badc7a107415d662b48ae6ae83023cba257398f3a0e82b7cc3bd2df15cce5a78c0d06be3172b98c113027959de1568bbeaceb59dcb98967516355cc62868505196541beb9c906f2e625d04b3ac501161941beb9c97332cea41bab9cd7392e625d042808ae5055a2aeab98c50d0a0a5cc2b9cd73320de140cb9c57578bfa0f8a835c41d20d555a631b9568ae9b5d3429b57558c6e50c2b7cc3bf2df25d4e0638456aea31e6c3ce8c58ae9f11845ae574d8a6a122c2c0574b81860192ba4c77d04f60d4cba2569f959a0c8c57555bbad3e56eab96c05f2e595d1e0fb81eb03e22a8aba2c62704f159460e39650ae87030c0a58064a0df41bc590507598c22d441af8c0ea0df2bb41568ac2a0cb41bc83a841b20c95d0658d8ae9055a2afab9fc3850d6a4e42abbd6d92aed0b5610a85cd05aa5162b81c1c72e055cf657481e5169d5c863469720ae77084c140573997960ab46275731ae622f1ab35d66b08d6118461b57378efa1e0c2e38699091a00aab7cc5bd2df15cb63c5877d0f121dd4b9657358c4a102ab99cccb18b60ab45ea573199660ab4625572f810a020c0f0572da6f208c2b95c4fb189d5ca62808afeae4f496407b54e9838a53a2a13c2c5284e5c960e78316ae470f041dd84dcae435b54271571f936e117c4d2571d804204f2b88c50d2e215c060e39700ae371f24acb57198a0a2f1ab8bd3d506355c562328b9eae2711841fd9230ae23142c620564d8a16311a600cc0117e259345fd570f8d16044c17b564986022bb21b6c36d059a5922b72c56b2dc95c3649583291309549e1098211042a549ab85c33907613cce7998249211d5c261bc934cae0f071c27a54dd859a5372b82c317062a052c116570383ae03eab80c1d701f15bfe24284f4adfb07141d756b98abe5ae2b7dc6bd0e1d5be62e18654adef0f5c27856f58bfa0fc2b79c16d06da5bc61628352addf084410a8314addb17d430d551d86860d7c0b1951cadd70f5cb6355f78c9e57dab74c2cd06a541ee83d84a320d55b9e3c58789251e04f2b72c4892c315b8e0b69426adc31adc34c56df89121a62b6ed4c707415b6e021813cadb30f041de84f0adaf053c18d92a52dab08541e086970b995b4e0e3866cada30b2418b56cf8eea1e0c35883350e1d5b3610982112c8d5b2e29c84e4a05b40ac816841b20695b2615c8698ad8f121427856c58b9a1214952562fac5e094c7b256c38d3e1d02b60c0d303c15a7627b969d09e15afea3194af29415af629b81cf09f15aee38c81652d731d04a21d443030d5ad622f844a9e6f092c1198f36ad675accb5a56b78c2a19cab5ad0f7046644e29ead43527a95ace125823f211d424e12b823d0492424ab47c7910d3e5a3ab58c56d28555abe51d845f14855ab6236846317655aae10185a2ad53053c18d5033849240cab53c37929395a962ab809d201d5a8e16282f6ad430714299569f865e0c84601569d8292126ab4dc2c5284d3e0e86f82491f055a56b4a825704963c82b4cc1412c415a5e29a852f02e64db2b4ad0f704923e52967c7a3259e2122b49c5650a695a462818c92ad1f156c3a3568d878e1b2c2f5568b87ae1952b44c11903c149869308fef1fce106c7f45687829e0c62b42c6c70bd549e693c80e4ad07071c94a568183d259fe1b088daacfb222441f567b82ca5404a90418d910e518a0c5c18b036206326b3c77d0eea359a982c55929064c140c65679a70a4c6414d567799962c84b3ac503197159ce12a823b21251c363ba87830e19196e93491d50cb6474a386c6c10e1959c61988aeaacdf) (ReplayFast.packedGroup 6 0x60763cf879518c15c561549714ab4b131c0c05533805e5692720c5e11c813b4e2ec8ed284e30abca99417584e205d2c01c5e330055ff60cf97fcaf4b07b4bd256ff8dc25bfaba8c7992ea15a4e3919692ae7f1c7cb9f56d18dc65b42b4cc3292d31537639794dcad8f1b84b63545d8c825172b1bc0332c6d57be3c095eeb02f1ebc9ff56e58e4e5b921b6c72906d95ac639196b0ad0f1ba4b4356678c0a599a34ac1490d294a5e0e59296a9cb161ca72550d8b1654326dbc1051b6d52d61c994b4a98311bca6057efa22e08d485757cb8472442279bcf3720161df43ba83850ea21b24039978727755d8e195832d16093fa621784151fd14a460a493cca0170e14143877d0eea0e143a886c90eaa5e1c9ff8f3725225fbc03880ef01e20284054827f0af260fc10986272f965d8c1e083bf077a14dc1f681792dda192413c4ff79fee3fd68058427085e10547fa4fef9fde605c213842f1fcd605e7f5843523793fbe8ea91c508523fba8ddc41523755f7e25d8180aadb10cc2128feaaa1f1bdc37c91a8a5233cdc9488649307a60a43be8783070a609c13f82870d7a607404381cf302d3286bef8ca093e7543c4f98946aa1f543c49d850513d5543e286850112654646ab6950ea0874644821918d1bda4522c28c425082645cac00c4f10a465a72b9ec23922315be6293817aa5234a4432996f90c9e194cb9e55d7b00212ec25e904ca5233cdc03895d70efa1dd43c19551070a5e1c94887510d7a6074b76833b029e5d5c1f68781050d613e23584611391454e82591a722a637b48d5584d901e2102906c625080d402e805841708524832805cffd0822402ac25c4b10301612637993c2b08f5accc16584588ca31b42868af08cab17d432a5843a15206048ba53b18a0a321296fd2df276212f4251907cad235a4464f49418a122502c20d3830ada5cc2c1fc03f2dcd60f602b91beb0771df43c184f93073073c2995837972e2e841ad8b2c82eb05d4bcd5835807200ec81753c38bbe00e426393c30d5560ce7ef82391f8d60c6c18904d09824102c18c4c5098645f2c17c2a505662f02c16d0a9232e08e4888582b854a2ed2c14c37b2971609e1c29390b04b0cb458e40f3818a03cac0ed81d067517fe2ff822ab04709acbcd48bd917a5fa2b48d6911606608627d8b0cad231424b4857f997ce0c945744be997d20c9457557e3aff20a941598bd2a7f35f8c62d53dd8f3e4fe43344f259e4a4f729d3d3a72fd1607e16293a4ac8b1e7cb228598b03b0b7c18d5815ab125f6e7a8825121614bc689d92f11f2d3e962308c849e733ce489e9101046e3e9279cd7db1e4e08e479c57db84a2605245ec8bd0cc94ed6a0a93a7917a5f9a79bcf3701ed014602893a69e6f3cdc1c297db2f26424e109827e9e6f5e1c9da981c9e4b424c79b8f24b03b1df43ba83850ea1602ec05833ab037140c63a5819928227bc28189feb02f0b7cba4827eb02b42541229100b027414483084af20b160461268f2aa76b1af4b7686c90d6a5f749da56f5820a12c45f553b5870a09fc3138213014e4eecb7a85cca52317fc1c2827f05324ed4948580f85f25f94178580d85f2602e18382f6a57700c403792bb119560262f091aab00f006c11758059f1210442138f8eb007176c2ea9100a3b3175c2ee85e3244544d62089134a37f17fc11650eba1f2106c8754f9d80664d527bfcf7f098e12c48ec4f7fa38e12cc8df4f0b9efe3c1c78584af1e213dfe7bf84c709623e727bfcf8709663dfac00d17d097e4102bfec043099a5cc29eed3dd1e9e5ff478a53ddb0024f74843580184a208dc88b57ff9e9e093c78a57fd84a208e479546a98cfa1aa2bfdc2a915695fe662c82a9174d359e3be87750ea2359c35a93a0afef1e7cae657f38c964b84ba954d5afe65352bfac6bd29155fcebf9824504a2423abf9d0f7046e44e2bf8c61f227d5fbe3ba87832df54bde22692f6a49f493c91284a52435493e25184bb249d4436027804d22195e3634b978cafdb00dc78357cb85de1d3417a576b8bb64c8aba3c35b13413a8e20a842722e530a66148ea2ae231df43ba87511ace5c42aebc77d0eea575ab9ed78725215c4635a95f6ae1b3fbc20b91cc953f2a7cbe55669acd25c44bb54ea3ae8e5cf254fc32f153d2ffe7518bff065e2b2a617d70d185d41e683c84af20d15fae0b2854126515fa63d083a4afc7312c2828ae8aed75f8c574570daed60cbcb8657e78f4219a29fbd3f70ccd5f96088813cafc7141c57157e183ca534a332c7a10cc95f7e64a850316095ca63d08665117a50529d1d56d2746543eb948b0096732ce4a878b76afbb0ef41dd83f2afb70ef41dd83eeafb309b4050828098535d1c0f781e915552d06614835d06c22d02614cc2906b62e12bebc11d09c55f56135816d2fa70dc41aa57bb8a925eeabe8c26b06e609fabe7c09704f95f3638c81650a9a147aa21d4430e855f2e59c8321155d5f260f781e9155d5f1e135836b04fd5f16a318c54af87218444b57c18ea25e1c35a93609073520c41c9474af7f54a42be4bff9d462ffaba6c1732e995ef62cc976788d654e2617d76712912e2e5c5835d06c22d125c5cb8b06b630ba451c8a305f15e8e2448580ad1717f4b4557898aaa1662ba0ca2714cd4d7e3c587890c4e09e4ba0808b03c1482ebd182b72f1123c69af920b11e2))) (q (ReplayFast.packedGroup 6 0x109c6d98d9d0b5233626cec4b71c3d21d668d884d084e21d46d98d9d085633626d9c5890b0a39c437984a51c0e143a6cec8750b5134c60228089015916a60168d1b0b52344e25f84a527b235e22d4cd1b0de6213432c85d31a62221444188ad118218342d486a699b33b242528db290eb213420a8d1b084e10ac21788751cd239d4696852302a617049c18d6919b2367243ac84d085e196468d85d310ea21342158d1b005a01149dd83e70992344c12b8e1a9d1f033c0154e578b1616242c28c772f9631ca70fce570f7a21dc05d98c91d1d383605d98b91a6136ce6d98ec89c0f62ecc644d13893e344c69884c9110263446874db98de631b2676c4bf19d936d625f8d7c9b4b10b46a3484d9b6a3b6c4268d1b0b12161437984b71b4936d6426802d1a3616242c293d91b0a1bcc25f8da58a1e22043de80bb1d320f9c6dc82511a2d21366d284291b4a346c6a3884d095e632443c88831b69213642684111d59213621283f91d9e174c76d98cb0a4617049c18d85007221326d9d8c910f2220c6984da59b3a092c7034da18b16161c2c4858519560f5c63d4cd9897e34c444088830f7a230405d824f100e399471e8239318d21ce04f81f901f111ce3d4859a805b00b42f3867308e5173e3d6988c88e721cc68d86f3005a387c32c85cf0bce16bc2c585890b0a11cc66c8cb330fa320a66cc04507ea3364b259817025e1ebc0e481fd0e1602b434086dd011256ca66cc58b0b123224c3e8cb890e31ebcc4644739a3616c401688730b9e387c2f384730de619642db85b5085610547068e1b25ea4b8404480450b12054c4388567015a031c03880f1302e516466c9291197121c62c4858519660f9cc6a44738ce6092c32c80450b16161412b8cf310e211cc215841501aa36cc6d2808925c2054c056856b1b5e159c2528c9e90e321c43de80bb07ce368270fcdb90496387a730c01b027936d669884b7094a12fc76d8ecf2ffa3612698c5890b0a56d2691c65f1c3d21d66988d228b9f173c6dc842f1a45173e2e788751b69395e2c48585110256d26dacd470cb234c6698825119d134c61f38d311a8717bc05d86f30f7a581a43ac24b085e387a439c02d0bce21cc6a185e7085e3b7a439c02d0bce36d476f85b11a3621d44394e1d8ace585a43ac17d0856105476b8ea902a6067c0d18ecd1b02398439b8e4090e700b402285e71b6a3b7c2d88d1b0b16161c2c485851c3a197443980ad01aa11cc438887510ee2034a918d810856105476b8ea909ae054c766867d090203fc09e487381121054754402d8b62346c2c58585319a634c73d842f082a34b473481531ce2630c43f887910ee1f9c43988bf005a6304239402d81aa16c404481531ce2395c056803d005a01b468158d78dee56bac6ad27709e5634ec668e7b085639d2c68c877319121362c4858509761bcc1e2884d0a1d6336c668d1ab19f01641f658cd884e63329c1c4cd2705355e2668d56b19b173c6dc803b319e1094c6658cf895e633ac66c42908226332c67c3c527ce6322c66c5b131973b6c6a38ead02a63b3ac64c5870b1219f423c4ed381e224d272bc19f034635a47698e56805b00b40218d69096637e2c61c67d0b0e1624c6158c79c5e4c5c6eb58c5811200aac61c4a508f1630632e8e06b17f144402788810f7a0f42c5ec5890b0a055425385111dc662ee43b8880b173221442d58b78106022494240bb8b16162405d4ee5910a1442771c5870b12041423d4e81822600aa712c7b30b3536f602783d09a3736f47728e81316e346c1f58ee304963892c5bc2491c493b962138ee4b16b1eac1d558b38f3e1662149c0bf05254b3e0fb92ceb1630e6436f878ca8cf024ca3358af8dca13dac56c16328ea53fcaca55af8bc256bac55c22f253562a694980c90815629e8d1918b08463f72c52c5610a922dc2c51c6930d1e1e32c50c6e10f1a1a4c27c40c981924a1ac4fc5fb045d56fe34486870f192e3633f810b171a56fc23e589da5c21cb43168354b13701b45855899826204dc9db5897996e0d7460f53ed817e4fb2bf5c3612fd51fc63d992b88ebb05040c387f126061fa4415883f02ba0e841cf823d0eba0c12c4ac6db0db21732c49c7b106724f6ac48c63d08d219a2c40c1f33101623e2b7859ab11b1b74385588b8dba62261eb9353310f075c22d58858e0e1c243a8588383e601b41589881984a03aac3fc2b72fd161f61eb83f4b0f31844c3c587b8e461c7c3bd948b0d761ae4b4e83dd25fd61e630b92feb0ef1e943a752c187ae550240dc60b0f3202cc972881b258161d626793baafdf1b7427b57cb8f5e166abcfcddb2f3d090ebe597ef049e090c84358738f5e1682c38d59900564edc02b82a0a24308cc1239120b0b3084415143a383e60e8a149c641293e61641494127a542049ac37c68b092960c6c189177234a131c823545188d25142be5d1632f96427ac36c1c903a202a4b1f976d026e4932c35c4f70d4561a62ba8756b0cf3d3420f8f46b0cb183c30a92feb0c7374413f58618ee21dec385585f8d7a61761c28756b0b75264a4f985990da207ac2bc5971a8904be3d79294825304bc0028128ab9b1e7c0f595ccb0ab0fec31e87930c6e152438c8663117620ec436852130a706e4224557b81263634abd802aae670cac18f8aca97130d745c44b4196825ccac14c2993079) (q (ReplayFast.packedGroup 6 0x109c76f4dd79a3600b41e5808d1bea162c2c289cb13921624639858318d208c41f48dd725fe13cc278971d039e071c0ec814910ea14dc20293c8a5ff16242c2858b18e602342488c691a3600b46fa83ed25fe01cc01f8a6f096e36d42919325190e1a7c642861908de320a97fcd1b005a02342c5858518d237d41f68dd70b1231cc24789cb13924bfc0e7927715ee4e5c29a84050b9a1844a00c50b1909375e2c585851396272439195b3190e18446eb53978b1216142c58c731396272463492ff24ee0534016808d1bea12442918075272e027c7fb53978b16161463496bd1a354c9604693251a354bfe68d802d011a37d42c485850b1631cc24884f72fde1dcc3bd8c850d3e321c97f8523264b15b4b5e52ff8b16161468d8c850d3e1d3c6434df58b1616144e589c90b1231cc1f380411b424eea6ebc69f1909368624196c72abe13cc3bd86e5039e49dc2e684050a6d33a6afb845508b60ffc0eb98af0b9932fe0e781d72bda14da633d58b09e92fee0aa8ce88b3f07442278536811b162c2c385890b0a02342cf8cab18f636845f7c4f309e2075c3c1845a909b07e4992459f8b0e16242cf884d19622fbc65787af0fe52fbe2c485870b3e21346588d1b0d3e2ec66478b718b12161c65887f3264e3124aa798a517612a2e09786dd2e0d21362cf9327011a346c3b3858b0b0e06dc3b08a8b09ea13c40e3859d025e4a5429c87b3109a15c45b88c3516b62bd463f8c8118fa0cbc1b08637179f51ac1d04b7195160234b7b484d87ae2132545c08d0ee64a540e384f30b3614e4a1693ff0dba167c99383d70b16161c0dd81b70ec230d45ad8a6d15ea31fc640832f06c2279eaca94c50741167e0468d1b252e1ea49ff9295038e167c5fd84f50dba0f5c2c58587197d167e01685870b1227a44f38a8108de32b454592ff304d02362c38589011a167c5e78cb1252e503c3d48c8f092e2dc49ff80130042044c5408b09015a049404e8d1e979f023499385890b0e167c62483cb1a361db40db87f30f5e1ecc6578cad0d3e323caa78b7106c22f3c29c87350b3a5ca410082b715012f3e2c4859f0b0e346c04687f30f5e32bc34f8c8f264e31245d8c5890b0e553c5b883610f6632b43b381b70c6e37d23f9d3270b12161c624859b27fe50b429c8a8116e22c241b087f3138f4c0c41f94008fe706ecaca459f805a02345e793271a36162c2c381bb036e375c1eb84ed186a167c63387f3109a320409787af24a207f42cd8af5063a2d6c29c8125066a0d843ae8bee8fe7161c2c58d1b005a02345e78dd707ae167c63389c7264e30d427683c10b0606ec0db81c10ec2503c3d492ff16b6166c9ff92950a7229b40e5878d15ea11bc04e8c7d29a619243f9930317621f6441f82ab01c6056c1d2459f9a3600b40468bcf1bae0f5c2c585870b3e320494bc7a9311d167e2c58d1b005a02345e78dd707ae161caa78b5b264e30d41b0859f040229b40e48485138e13b41e081bb0ec211bc04e856118fa2f8c3d993a105564a5c9f88bb08b3f162c1eb85872a9e2d6c9938c350ece06dc2ce85a30b3e14e463e8c810c6e0d846fac2b328e1375e5fd8dd70b3a168c09784c90c360fb26ebd54f264e162c2c381bb036e071c0e4820109ee5fbc3b987830b36623c22d8539190230d463f8af516b629b41b0832f2f1656525fdc58b0b0e2fec0e381c909ee5fbc3c1845b197f319c63f850b15e92fee09792950ee61dd43d484f7310e21325e7c5bb15164a543b98bcf092a0f74b4e4bcf95164a543ba812f0b464c9c2c585870b3e2f3c9c783dd03ae053c22d8bef186a320457a8c7d06420cec31b8e4e979f16ec2dc858b0b0e1624638849d07b2008420684549517162c2c38589038e07249c78c7113f30f64327845a909b162c2c3884d18cd08c625d8e76811b16142c389f90b1631ec2c48cab078200b46d095172a822fec5e78a8b1932121cb75845508b6075c04680cf315e00ac11883c90436375c2138df4951716142c3858b18f63684aa08bcf0b1232aca8b8bfb005a346c24f9397197e11bc5459753018e116c3c1862509ee1034b9680112776086c25d8dd6a72f127c6d0858b0b0e161463d85891956191c9b584553116075c046840d19824d4c314869f0ee6330c9cb8751070e15e2b8ed71d1ce2131c6bc571d895e5c72c60c45508ae1e0cc5dc1d709f162e622a84570efa074429b588d8b12161465985890b0a5d4cc3ec46f15055e0e3918536ae3b12cc6b454f788aa115c3be94f6aa0714bc298877d2a05516e0bc945aad7b16142c58b5d093e2bdc69b81251cd235a420b813d008634b2b49c53703a2115a70fc58b0b12387a752c7a91d493aa675484111ced581e53b846f192521362c5858710993a962b297832d253a8620a8e7a9a6f109425784290822131c7528d371ae25ff475055b5ad7a1152ad9c7270e5617329b3c64725094a4631b8eda9daf2a0c74cc46f19653996063845a9c3f319463b869f18f1386e544869f150d381e3c1844d09f136ce42a880d109621dc26398c92a4636ba6cec8750f19350e06393669a7f0054013813c99b30044b8e48758bee1b842e6484d98fe1a7c64045a9885610bc9dd80451a7d0f2e68d884d084e19642e98607005a21d420a85a9085633646a18e651d0a13241e5804107e933662e98d431d2516a643a8d1b109a) (ReplayFast.packedGroup 6 0x18dc2b08eda8e4f0234118868f264e0f2c68d8767037606dc3b08589187e1c9c3d987a91926325c237863714ee031c100845908b6167429185390ace3b7c5b283e507d20d8473d8d17288636ccb1b47278b124c9c61f81bb036e1d842cd93ff285a14e42b28a7716ca325c04e8aff06c20cbcb6e468f8dda08c40468d1b0b121dd42cd93ff0aca158c70f86472c0e143e376869f1c3610062378cba846302341e5802d1a3616242c28d4f0a1e100411893250e4e0f0440283d707b227acad9868f250a191cafb8cb30eba32d434f8cb7201611bc6da475d87ae16242c2864719661dd43c1932525162f1c38796670552575c2c48585178e5b3c19c82e717f2312ca6e821b310a625c6e9468f9526353c06585890b0a20141eb89eb0e4e0f041ed81130056114c2c181dd0802127c9b998a30d1e0484016808d07b256cc68d850f264a074429a853909324a2c1e58231037606dc09b8b73161633b4b05932d0f625c141788c4b06562fe41ac875c99db142c2004a93805a02346a787270782031c6da8401100a346c1e5850f04620fa467680df2bad20166a78d1b011a143c200932508aa115c3c1864703ae4d4cc4647279a3602342878401264a353cc5c8d1b011a143c20093251a9e5c741e58231005a16242c283bd07ae0f6c1ec83e913d656cc2cf8537250a05dc0b98647005632cc0218a9330f910062878d4f011a00b42c48585100a1c9c1de83d707b60f644f58c912b661374271859f0a7215a42b58121196e2dcc681840102765562681c5890b0a27ac0db945b250a307c3c195f72d925472393c8051a9e02342c4858517de324439384012c491c9e046802d1a9e143c1f785850b122fbc4f689eb09c63424393803f1a06116c9b5878319661a64237811129e62a0a681c03f1a05342601f95f708b6340e06380cf00e920162878d4f011a00b42c185890b0a0f0468183ef100a27ac648848b091257dc22a845b080214b429181c903ba4f242724d038782143c6a7808d079600b42c4858507ae0f644f58c91091257dc2e683ff250a031c6da8ea907d2626c68484111a05143e6a7808d005a16242c283bb1ae2143c68a83d707b627ac648848b09120f2401595f70802032c9424d15877616242c2880513d63244245848907921324afb94f708b610047474805891e120c4ed8ce88a1f353c1e58d711a36375c2878879100a63246878daf0bc24cda287c5890b0a353c01683cb011a35c468d8dd71a2a0f945f78c911106143c28886ed1be2193c2fb860f08b632cc0eb80c708de61aa6f8c5890b0a27ac1f283bb2b665a4c37683c90b1216144f583e507760ffc20085cd1be2536430d4df18b1216144f583bb005605cc96e84d7059e5cdcc43811e9a2b0eec2c4858507ea345476698bd07ae0f6c1ec8d8113d63244ad984d7008e540c299840125fd375e2c5858907ce0facaa08e971d9a632443c8859079e4af42f694351be135c66b88d1b005a02346a78d7907760f2c6eb8df507ca1154ba984570f0636d40eb93531a9e191c2c485851d3137d625f8d809baf127ca354db58b1216144898a8307ae123c6744d719a3600b40468d4f1af235c49ec95029af3127c9dd8047096e36d42918d71897e12946bc4d4f8b16161401683cb011a162463989c91396375c6fa8d4f272e31a468d84bf096e35c46da946b808e4eea6b8c58b0b0a272c4e4802d0b1231cc04683cb1bea353c6eb939724b24f6468f84171ae14e5e24183c91b420f741f295b31a2a3b3429798bd09ae36026a7cdf51bae162c2c289cb13921624639808d079600b46a78c6909060f246d083df07ba0f94ad98d151d9a62f46c093d90a66024497fc1730055353e6fa8dd70b1616144e589c90b1231cc04683cb005a346c6a783f5094a0f7c1ee84051d99353e0168df5093e162c2c289cb13921624639808d1a364e5c97f8d4f08094bfe2c2858b0c224bfa9cbcdf507ca162c2c2858918e613c436e92ffa8022bda202c491091e148c2e684050056011c25b8db49beb375c2c485850b1631cc046802d1a360fdc1f785f907be37d463492ff264b12ec25b84a51cea148c73852ff8b16161468d802d011a375c1fb83ef0bf2162463983df1bea31a497f84ed272e4c94643869f190a18646418af728d60ce461b82b32bad51ae2c585850e1e1ec461b832b097638f2992cd1b272e162c2c2802d011a375c1fb83ef0bf2162463983df1bea31a425b8db525fe124499253978b1616144e58dd707de0fdc2fc89c9005a1624639808d25fe123c2488d1b07be37d4ad983cb272e00440bb853528d66104643546b8b161614634869f190a1864641876d0b1606dc2c28af7027a624c61b8637065622f615988bca72f162c2c289cb1bae0fbc1fb85f9139200b42c48c73011a4bfc2488d1b07be37d4634802b026e5af297fc58b0b0a346c016808d1bae0fdc1f785f90b1231cc1ef8df518d227244e595b30a5e14dc0e7817309ea1b74642869f264a321a6fac5850b1627244e595b30b1231cc24184dd09c6586c2b48df50a6e5d340bb813b005537d62c585850ad2321c29c8df50276162c2c289cb139255626fac5850b1627244e595b30b1231ccb0d8b5d0242120c0db84050b9a21d434c82b9059a547460a4dd78b1616144e589c90b1231cc04683cb005a37d46eb848309c600fc6d083e91cee))))) (q (q (q (ReplayFast.packedGroup 6 0x274601689d10bd21794b4249d1811a00b424f8d131a2a347c68d92810b0e16142c48cab07fe1c8c4f589ed005a1ad4b8889d10b99347e2c385850b120234655849f1a2634542b68b73024a2c2a4e8c5870b0a1624655858315262744b1186010cde116c65980c730f9346e0168d85085e109c68f87811ad134562c385850b1232ac39187549a27161c2c2858919561c8c016874d1a26242c2f493d70b5316a46d28eda9a275a5c3459502998305e43978352935f26bc2c2808d0b1233045854d039d9e12c473d4cc1811a26bcb05802d0b1216146818b7313d627b434d8767036e1d8436086bd0d62624c65b95f71896330468488e9108e0cac46d4d098ab61d02660c5890b0a27ac4f6858719560d6466098969a0716242c289eb13da161c655869b0ece06ec0db87610d821af43588cb72bee27bc1ac835f183e330666094a6935f0234016869b0ece161c0dd81b70ec21624993859b285a4ffc5fa89af0fe61af465849af8a720234016869b0ece06ec3b085890aca340c4d78aa915ca28641b094fd2b2926be046802d0ece06ec0db87610b1226bc516846f100a2dd2681c589151211bc4028cba935f1a6c4f7835906c20d7c4d889af18161b0435894a72bee33061399895257d2fd66578b0f189e2ddc2b28cbd08a70d844f7408d811a07240eb845317ea4a542c38585198233b636e935297eb114c2c3858517ea142c5894cbf87da56a41fa4cb98bca19ba5fad4bd0119114e04681c9252a114a49dc4291a8d114e04684530a562fd45f984550a461b740ee8583005a56fc2c2893b140531de1d28c6d9bc61bea501c3bf005a2f1c674493b9406142c49d4bf588a602342958bef17e71dec276859e8a5707740eb85830f1a0f5c27c852b08a9114e04681d70f06114c27b4bc78bd2242a4f3c5b70b921b32485c9e7121527462c189e713a22a4e670842719cd27be2af94fd2835279e212842b1cf527562c189d18f1a14a4485ce75084e3b6a393c5e50d990f8632783e108b50236016808d08b21c9c345875d87ae2fba393c783093e0f5cb4e408d811a11661eb845a880b39ec25184b51d9e148c76d408d805a02342f485e5079611341f641c1884e196473b408d805a070434587832db2192c327808d0b990f2e01685e904632fe475684111cf507063c18bef09ea113465f408d8c96193c3c1849f002a0844b6b93bb011a4ffca1692952ee2071c27b844d1fed023610886530c8e193c016858512f226441eb83ed12764bb4192821b1b9900b668d802d011a08c422c81c1252a07241e584050eba5072202c3cb0462070494a81cb0392071c046859b0ac64ffc22c802d0b061014486890b0a1e1c9c3c195f7091e13d2393d5b30f1a4a1437083ff0b9910161e5823103824a540e4808d0b36158c2b28539285a1164993846f13a227542028727194d27563938c4293a32dac393c3d726d510160dd876106c202745f1929d2582376a1e5c231011a07042cd85630aca14e4a1693ff264e162c0dd8761079630c46378b5714d20d8404e82b117c50f2e11881c1252a071c046859b0aca14e4a1693ff08b24c9c68d858b0796545cbf78bc7080a173e646850b15f910162c581bb036e1d8434f8c3b16c22bec5f983610642279a1e5c4051a3600b404682310382166c1e592950396071c0e2856508b2162c2c183bd0b9e4e3c39395b30a6e123c27689ee8e4f274434f89d48b9f116439385ce93df4e843c644058462070494a81c7011a166c2b293ff08b2346c2c584050dba5fbc385872787ca346c016808d046207042cd83cb0e4d10165e3846f18ed0f2e2918d132649070622c8231011a0f2c0168d1b0b161dcc3b887b32db227bc54981c12c2e16740e281c7040214d4299938f09ee0f7c5fa9325080a0f9469f8df497eb31ac40ec46f14d10706046823108b21dcc54989ef0f521ecc3d793270796162c0e08c3118de31b4635863719d9070604682310ace14e44f787a90f661ebc3b893271a361db42c581bb037e07043b08c77197218dc217865d187a32345b18be306b20d6c60b817906a60b14a53961d05722fd41308bb90646588440e82909973162c68d82310f5e1ea44f787b318ee4c9c1e58cb9187a3234676c76d036e0cb445e4cb98b16346c11887af0f5227bc04687b318ee159c99383cb0eda06dc34f8c3b16c20d84159972898ef322c34f8c8897f310542138e68978f29d434f8a729527158ca9481c70b3927be22c868f8eea1dccc44450f8b7616fc1f08ce888b308c40468d1b0b161624287868f0eea1ebc3d987a918ee32f465c846f0c6e2a1c10084590b3a148c2b196051d9d1a3e118808d1a36162c2c4859b27fe15942b1868f1c3e29ac2378c750c3251da347c231011a166c2b193ff0a1e16243478c9514ee11bc64988058c8e186433b468f84624a540e4808d0b360f2c0168d1b0d1e4c94393cd371d4239a2347d3d91af237d41f284568a1f08c4046802d1a36162c2c4868f0e4e1a7c287859b252a15940e48c790eba4a12287cd1b0e4e1a7c3478231011a00b42c585890f661ea463c850f08b21d766bc93248e4f08c4046858b0b121c9c63285630b3616743d9820118ea11bc53547278d1e08c4046802d0e4e158c94b97230b36585c2ce95070f6607140e4820107fe4b7422d85890eba11bc4f794368ebb16245448a85145a) (q (ReplayFast.packedGroup 6 0xb2160c08d104e1edc3b5852b0d1e0b02413c08d0b0e16142c488268ed702342c385890b0a1dac413c68f19551dae2958589011a1ecc2c38401195a1edc62486b3005a1dac2f28a928ed702343d4852b0dda0bf40168b710d991ace016869b0ed606dc3b086590cba31da295c08d0802161c2c4858519561ebc65744018d1e02321f0c2010b390bf604682fd0f521ebc20083e10b12161c6578b090b12161c2858bb085fb16142008587011a1dcc3ba802d0d16162417e8caa880300b4345808d0ee21dcc2c48585080214ccb0c81cf0a561acc27a8c9116e6157476484a7094635f49408e748d6702343b8802d0d1610042cfc533038a1672295c6b70059100601686b7011a00b43a587710ece06dc3b085890b0a0f8420085810a5632dc648869b0f5a1ed465a8c4b06da625c68488e9108e5ce41978b0a8a5b11542cf92848a5716242c28cb3196e32443458e790c6e143c29b440187c20234016874b0a721a2c3ba81bb0ec216243d987b70ace14acaa0845508b6031cbbc84010a5a31345ba8a8506c202745f1452d805a162423786370a1e29da200c401151114ae046802d0e961ecc3d787b707c21a2c3ba87710b3e4a142b3802d0d161a6c3b38587037606dc3b0858908a22fd4287852b0a162c32295c02d0d161a6c32c852b0a1616245888d03155114ae345928107ca36042538ecc8a1f10147679281094e3612228c589192e32546498c3f16ca2bfc31b8361065e398c1748e4e87c30234016868b0eea1dcc17ec3d73176116a046c02d0d66023434582fd07ae6302046c6b3005a02342f485e529ad0bf622883e1104e1aca046c6b308a214ac17e808d0b06161428789db09061d72295c3c1077e0ef4ada450fabee143c67495b30b9a0ffc94281dd17e61e32228c3e10d660bf4046802d0b0e16144d78c9887c31acc1eb858705fa16141f086b3011a32640168bef089f133c48543e18d660f841eb94f687c31acc17e808d005a160c2c283e103a20774228844f2b7e14ac3bd85330906276c50143e18d660f843be845887c31acc1f083bf05fa023401685830b0a27441eb845b3076120c29689db178e323a4e8c68b0a66073c0e98e072b7d1ace17e808d005a161c2c48585195627b44f58c9113a2275465b86b30e461b14afb950507fe173465885850b120bf44f689eb011a324401689d5196e1b1435985871956274439195f72a0a0ffc2e6858303a2077422785332c46133c1f649d585fa16242c289d1011a32442c38cab005a2754a8184cf0461275617e808d0b0a162464889d113aa336c6598637197227ac4f68587195600b42c183ff089a242c67385e92b7e173266dc5850b1232cc2378a83018e18dc2c38cab005a116c3be890b1db6133c2b0961916e532e62c285890c9e11bc54183d91cc927564e8808d05fa16142c48c9113d627b42c38cab005a191c65c89d516e65b940b78c8f0272336c1c181a899b7191c0e48cb187b2116a647d5b30b9a0ffc29a49d5805a274404682fd0b0a16242c38cab13aa307c2b08e5e983f0ba42c4858519221b0c65a8377189615841968e4c93a3023417e85850b1232442c38cab005a15a42b58cb716e627444eac35906c20d7c6258c1f02f21cbc1a982df0755274601682fd011a16142c48c910b0e32ac2b4856b16e632dc26a85390d361d9c0dd81b70ec21d0447387f516f2062217ec59b13a20bf42b1929716e10bf64e8808d0b120bf4649846f27fe29da17ec02d0c8e162404689d10b0e323c2cd85650b06275417e95be93ab191c65c88050d99274694a81c7039250624d7c4cb0eb9209e291875c8583161c2c48c49065e2c22046c9af011a274416085870b12142c2cd856516110b062c482c1011a26bc3f9c50b16210b06016849f135e1bb44ea86cd0d0e1a244e8808d0b121fccaa382c1104e191c5ba846f27fe28b2413c5830f1a0bf60e59294858300b424f89af0dda275436686870d161a2433d95c50b0e160c2c48cb10f1a02dc6718cdb0216120443f882705820b0c17e835f19ba0ba466f4cb193a226bc04685890c8e4ffc2858b0d08de28625bcc42f085239ea3f9c9d1011a1fca4eac9d1011a00b42c385890b6217a42f2932b13aa551c6588cad0c6e0f2c73d92e11275275601685e5265602342c489d516f22dd431b8a939a463b7a4eac9d11526275401685e5265617a44d7808d0b12345465d83cb1a3f07042024d15805a17a434d93270796148c2858d038ece06ec0db87610b122b9458683610c6e340cb5c4a93935e02345494d1386664d3a549c5870b12142c58449d5978e00b24e8c9af0dda023424f802d0b0e16242c28cab13a227545498b7319ca2f1c3664ce58d121a2cb0c4a938b12161465b849f0b06157c6728a930c8e56fc65c86cc952716242c28cb7252232ca4eac08d0b1216144e88cb70b0e32ac01689d50bd217949958cb31a260f2a4eac02d093e27444d786ed0d9a1a2c34485390b0e16142c4808d1956160c2c08e3b13aa4f5c9dd8041109a2a0c2378cb30c8e19bcadf83e503ba116a4eac5870b0a16240468cab005a1a2c3448e3b0d0e274465b8a9313aa191c6598d138c6e10124e8c5870b0a16240468cab093e00b42c187231a2634542b689d10796347c942845503ba031c2cf95bf26da004c6c193bb1fed347e2c48585093e344c4f589ed2e21) (ReplayFast.packedGroup 6 0x6dc3b0858903821a2434585a918662d6433285630b3d199663c8c650d36114c57945a9805a1a1c34586890b82023427a81cf0a6e14b697a82fc8383069c22781c10ac6242a227c7a90aca166a0e0c5890ec206dc0dd858b0ece00b404681a703821b343d7859b0a4608c20e0c1bf03fa0714993869b038210042b186cd151631946198c7915e6114c5ac44018a661dc42cd41c18aca4a620dfd2950b3a04bc3a585630d99069e046802d0b1616242c28c730802069c5ae81bf07be0f740e083e50a5a2bdc2c5858518d22d744e589c90b0e31ec34d8767037606dc3b0844f0e0e199434585cd0b521af464346658b1216142c58c73254a2fc41928e3d09463922296c58b0b0a2bdc35b85850b1627244e585cd0b1231cc2c38c7b09064a945f886072b661a6c3b38761064a14b46429575119a233c41488b12d320ae4332817902ee3054364813b190e137c1af85390e8119964e589c92b6614dc29993870a7215a41ab8c87182a0d7c3a0452d8906160c36e87072a5233740e7929f0c4a14da0e0c02d03821b0c0e0802d0d62162c2c2808d18d2162463981c10dba06fc1ee81a716ba10044e589c90b0e31ec016869b0ece160c0dd81b70ec2173457b81250a5a334c6c085a9190e23bc64186591b0916a64f7835906be305413994a68a5b2bdc6348b5d0d361af41758c870e2627bc3d88361186d07062c2858b011a070457b844f8b161614227450f87ee00f47fa42fd85fa24ec73d41c1880202342c585870b0a31ec4e589c90b1231cc0df83dd2b660f7c01684830a1e070457b450f89aa0f24299817782ee4bfa0e0c5890b0a162c0468c730b0e31ec24181bf07be069c5ae89cb139206dc3b083f7038205dc0bc8173182a00ac01f8073007a137c53785390ad2321c17e97b6838316242c2858b011a31cc2c38c7b190a16a4a9487830ee65bfc24192a517e20c9420089cb139206fc1ee95b3034e2d7401685330a6e15a49c38c870cde143c1748c83294e070429645a98b0a162c046858918e6161c63d8483254a2fc41928401139627240df83dd2b660f7c0d38b5d005a1a6c3b38761039e052429985370a7213542b483f72526321c287852b05fa1cf4471882b2d320ae41ab82e90a5b30541af8e628a5700f4c62450f9c7a109c72741bf811a069c200802d037e162c2c2858718f6162463989c9139614ac6348af70a1e5002295c3c91b41143e2c2858b0b1231cca8b8bf115ee0c945ae858718f61b74bf7955f029231a4092850f1ac21c1c65f450f808e04f20dfc401011a162c2c3858518f6272c4e481a707da143cad983ef00ce1624639951717e2181c016869b0ece06dc0df876115ee0c9429586dd190a55d446a88cf0a161fac4588c6902ba120c6d08121007a137c29c8569190e0bf439e452b8b16161457b8b5d0b1231cc2c38c7b0b0613dcaaf81c703ae076463481250a163214383929f307e3582287c58b0b0a1624639858718f61b94308955f15ee113e642850b18d1069e2c485850b16023463981a70b760f7429641a78a56113c2c58585011a161c63d81a70ad631a420089cb139200b4ad985cd0d1638ec97a82fd0a1d14ae2c2808d0b16113c2c38c7b034e15b4643856b0a721004016869b0eda1d9c3b085c10d9a624c61b852d0a560fdc3038619190618dc159873d268e1992296c58b0b0a0234016858718f6069c2b684010ad61b34c498c370b1231cc36e844f0eda06dcc0083ed2a2e2fe4303861915ee2fc46418321117914ae033858b0b0a0234016858718f6069c2b684010ad617043669893186e321c63485390b1231cc34d8767036e06fc3b083df0a56109c39e88e30fd22bdc19584bd02b914ae2c58585011a00b42c38c7b034e15b4200856b0b821b34c498c370b1231cc36e872b089e160c670852d14de11bc64186430a561e32296cce10b16161c2c28c7b02de272c4e4858918e607e457b832b1c7a0bac174963f013e03bc98742fd885e0bf2227c401011a162c2c3858518f6069c2b593bb008200b4940878115ee101668d8405085e2fea202c1551a2d069e48584010b16161404689cb13921624639858718f6069c02293bb2c3636841ee95b2834f00b448592810b161614046858718f610044e589c90b1231cc0d3938f2b66586c2d44401879600b42f485b1011a4bd4200802d0bd22de2200cd4705fb109c69642c1aa021d02046c08d0d1e10142c484010b0a27ac4f682c105fa02343ba802d089e14ac659846f1506031cabf452b8f5a1e9c366444f8b121614200840513d627b416082fd011a14aca8383ff0b9a32e465987a7011a14ac1608771005a14b422796188a5b101417e802d011a10042c485850a5627ac4f682c12a0e0ffc2e68cb9196632dc3da8c4b093e2dcc2b08361183e397a295c4050b1210042c289eb13da0b0417e808d0eea1dc401684d5099614b41ff85cd080202343ba85890b0a0f6422d83ed018e183c76b4405805a1b2c20085890b0a023401685e90582242c3a58cb707963244202863719661eb493544518d665774b9c4401858202343b8802d0802158c2ce81c5089e14ca200c401058202343db87a90f661ebc17e802d0b121b342f485e50796242c2b38451192e347c65d4451805a242c291869b0ece06ec0db87610b1211442028637084e2dd46268e7106c2129cb5c445188a2))) (q (ReplayFast.packedGroup 6 0x4d249da8b1703e6159c0b7808d1441251e3be87751292251cbe04cb1960a4d3458e4b05960a2c94658855519b932c666d859506b232c41bb8aec99bb1924590865315f611943cf877519ba166444d88a10fb2211c6708cdf15d933865828b2519b61924590877d282a52241ae8aaf2faa2b7266fcb05164a336c3248b210ca62bec2328775106a4cec5578a2119725f3c4104cdd83d607dc55793bf15d92c1666e8aaf160a337c3248b210ca62bec232879f0eea18ec9748b17036a4da456e41b587f61c740b394630a4222340da886b0891337e66e8aaf19b616541ac838119622bb266ec1eb19b61924590865315f611943cf877d0eea25244a385570b3222844238cdd15da50541ac938911d61d44346978726c133763248b210ca62bec23281eb0f3e155c2cc889b0fb2336caa8837f1442208404b828699b719245908cb50c922c84159964899a70dac13e4cb984c209ac41c8adc996b0ad45104cb1963a194c57d86491642119431d960d28164ed458e8649164218dc5928b058efa1dd429c8949128e542c3aa959307122c142a98aae995f18dc5904cadae122bb415b94ef164132ae1588aed192f07ec1be949b056a2c8264ac4e52c52138a647c67d020a56da640cb250ac22aba63ec4d518f717a49dd4c779d964cd456e8b1718cf0dacb0e4c1faed2025c7654c15ab762c82076c03f1d01039e07381b501d91f461c881410fa12fee235956897f312e425b904c97eb327c634846914f12fce5f98b1b08c22bda5f9c45f2bbd2fc605b8cf1047a364234ec69d0c6a1cf25f1c79702ca15345f14bc7816a51425d8c1f3056e2b5605a95092b912b2637182c9063514862cc94d10a4122ae20d88aa88970ddc2258b05125f1ec440dc3390755112e5648a1706ee2b5458387ab10362c0c9a68b010896119c94e8af08897112c553837715aa2c1c3d5881b16064d3458085570f36526c0e681c91592285c0f38395125e24c42cc889b0fb22f1c55c850117622bfa5e3c44b154e2b2450b81e7054e02cc04e80e8976319249e5928704de619430a8d9c90372b5458387ab06ee112c5538ac9142e079c3cc860b056a4d34580847110360eac1d7831d0392140457f85571a9657342cc8af10c76226444b9289101e218410c825b1592285c2258aa707ae11741fc809d030210ea40dcac9142e2c04238860b0f322ae49729191103622ec374814f2a2e21b49a983cd2b922bc256ac37715aa4d345804ad586ee2b2450b844b154e2fc4581949b17de07241998ad515720a9c5d84ad596062b2450b844b154e51e494d8ad524de515c9b58bc697e3112c55385591592285c15a860b0c6e2a4a5f7c7b507552f1e578846729052ec6059953096f31ca4b744b7586fe62d2564cac92b0a2c0a564c30115722dc4582860b05522b249938b0095930c0455c863f2aa22c1c564844b154e11acae64b7183fe30aa5aec7932f552c363da964e96130ccc1d44ac988961584553444b8896624c5824a9388e24fdc99e444b86fa4d340fd837d0896285c054892f126261b407c444b960207ec1be949b16064d0c583883507521dcc3ba8a9308960ccc564444b88e207d42808aff05f624bc4988b09015e07440eb989901a213dc0d48af1079a14e431e844a96134a1c150826d24de55dc27b80ab026e073c0d24a9383f60df4a4d8b0315720abc31f8b0126862c1c30585552b9d2a0e98094a09037143450b8ac9157211c440d4a6d86665a1a501c235046e3cfa4f5d8112211275636f871293a3149424a49af9efe604a485c90b20423ffc2139014927710b42158ffc9217242c2148435248d242e912842f242d235646a8429086a490a46ad223085e484a467c4af0301114e2138452919b02a4baf48bd885210d487c4827865a59c23f9cb210656317a3f5d46705051db63b684fd0fe51db664b8505160d1dae2dc85b10c351d9e2de85b50c351d862df85b70c351ace1c182828d13084cc2c4687a54a49ba332d5172cce5a1a2d4c39b0f6619243c6459f8732051cb44852d8dbe0c5a189c2c70625114e1e192550852109480d4451a0f612f4253921a880b07bc0f98a1c8417086c884405184160142200c4012bea3a9c75d84151db910069518d40879705f424f812c85fb11acc594231820a12cc33e847e83f30114056417382e6047a0e0c16f03fa159c0d441bf8dba13c20ddc6bf0d5e17320d3c39b0ca21e32046c1f9015206aa016c1a7005a0704118808d089e17a42ce859b038a1ebc20081b78d16133c366408d834e08c470e808d0b1616240db845116b106de01681c10bd2069c11885632776004404681b7252a06fc3b987710b821a2c2058c66836f070401685e9034e08c42b193bb00821e0429c92811c3a113c993808d0d361d9c2c581bb036e1d841008405154a2854570845315f908c60e0802d0bd20f2c26a85870b1602349dd804125021e042028af483830704046823126260bf2229c361013a0b021e5c58b011a161c0d39327186a00b434d8767036e1d842ce96170b36080457a8b5b0f5e1ecc3d48a6d18fe31f464082b7065e0d842cf83a4838307042d8808d0a5a0f2a228c1a7089e4c9c046802d0d361d9c2c581bb036e1d842c48c3318f22bcc1b0845318ca158c2cd8e570f660cbc2288c748b3f1accaee41c1834e38742279327011a00b43b3858b0376) (q (ReplayFast.packedGroup 6 0x596498b8e7906020434062839b1d020fa433983e7077a21ccb1980f90c460a04143811f040209bc17483850bd61ee4c5185cc90e70164302932f004203141cd80f1279a5594454865fa5161a1a311c2990501043607080731cf23a0402c83bd1d7604d473c80e1018a01cc1cd8ea71d0201641de862302260434087813105ce0a1c0788ed32dce1a1c1504623805621cc09e40e180b201d431180e10cbe0f9c1f4803d11a92d0e235846f08c229ba295c2e7050d143e83a850f16860d84616450f86b62e22070c62307d219cc2878ecf01c2287a287c0590c460f9c1f4852b0a1e01d2295cdcd1d0201641de8edb270a1a1c94982810a5612449894edb9b9a1814753937d0c4639e418e83e90ce60f5c32980d127de512c13094671db63b742368a851dbe140c7474edf866e287c28295369dbb32cc54882b118b20cdc58d850519953b6e993844f1c3a3b6c5318a3114aa2a64bae967e9db70ac46078c6116a241d42b098ac9d5b38f4870841121e138f62138e3c9ce35444b9a8eac8c4701647388edb1cf23a9c74083e907ce01641de8dcd0432181498b937d0c4601d40088edd066a0a1c1d386731cd20ba446a86f312153b769be830f2cb20e6c140826f04d60a5cc1481e106660a1c339833507060e14174817b0bd656cc2e6878d0d321ee4293859c9db7016401e80749daf0e0c17b4ecf83de07c40f68a91264e298a729d77924b614147294ecd99ba04749524ec98836472275dd7d900553ab6949829c9d534a2cb334ea787d20f9c7538ea9218e42ec21390c09d53092c8e191d3084e4782753c3e907ce561c12a824721be109c87b4ea18f5e50b274cc26f04fd3a5e2848cb29d1f287c1588aea9d0308446e64e7b9b1a0dacabd4e79acce373273bc0ad1fed100e06584028d734764c0190e10ba2437a356c6ad0d72173273ac377050d39c600980749cd339a415a82b314c939a654b82b118bd397e72f8a7a9cc754449494e5f8562310a72bd2e72359393e24384e29c9b1eac7024e49a0da12dc83446018c021b741f14e3d882a436a46ac8d5203a235480888d5084e3fea6e6c3e707d208feb598dcd084e38f411f824b212938f688082332279387e291857c9c372f641528c5e9c0f60bc5d082a9188537d66fa82a7054a296a6facba1056228f26f8c7ad28ed378e2c08ddb8afa375e29184e29bab558c2c04dd3ae9a15f26e6cdcd211a08fc86f4dcd849608cc8974db788c630da6dac5df1ba932d62e08cb49b5f1adc64a4da5877a0f74b6248df91be36bc6d2490393720ad44814db383920a826d7c2a7054a298a6d2ca4505622ea26cec37926c93646b328a909b0b031c060840a89270ef41ee814909253606b5696ae892713d424985cc9afb35e4844823f218935e612591209ae308fc88f4d61814633626a7c37717dd351ebce828695c7112c5714d41894e36da201c403250934de12390f69a5b128c0c04d238de6466a68fc6472ead346e3d786dd0e25345e3d287510ef6522a68ad19b097645d2684c0c50541340e063936699e31b7427a4c7782ca31da674c1eb0a821662673c46130a9338e3d6861927953386237951e99bf4b0c0944cdd8dd25aa266dc5232f1932e61eb8e64996b09bc97946878d0e4e12658d293050132be2658cae9153103431894c88d4318a4294840c8c63519c9f784088b5b3b9442d43d5845e215c02d9286801713a42f783b50de6129433e8cb10016001c1ea885b0f7a216445388a90b5a18c43504cb18cfa17bc2ec84e90de611f443c88770f7e22fcab7400d8772013c274800d10fe11f2657c68b195b148c24d4cab86b6505a64bc16306be062263bc1eb0a8262cca68851e978f004401e943c928f0acc15a8a668f93148cad143a3928e31dc3e48b2107464d045e34c778f9232d45904947870a0e8a41bc59129451f26a3f83a3964a1f2458e894715da20dc5108c97155e15641b083a301a22bec2339483112e4c0c9c58c76874715641d1928728960984c568adc992f20dc6558a20906f20dca1c8aae906f2c944a38aed06c21f2458e85590746031494382610f2a513465c8add28ea20dc41887f511ba3b2c2179596928f251c1808a20928f2c943e48b1d28f22b744a38895112e20c49818c97155e15641af816328ea4c6c130809706ee0a0a4a3c7c9163a0e8c4a38c97155d251e5928559267a231459047c98f922c944a38cae99031a4416c49478f660e8c33a47c98f922884592894716425aac576879703e632c46568aaf19020d849c5967b2aaa587458b4cad995a2882658d6ab29de288457681f3164a1e5c557938b19020dacaaa4947856e251a3e4c7f116421f249a68bc785662bb23e4c359074603149438261289a2b741c18b25155e3204a3a87c916b92c163c9937687472c1458e83a3128f4c9c57643a3928e0d643248b210ca62bec31d87a11962288415b846903e602d45e383a319be21144369656996332c479b8b249963251c1ac86491642194c57d863b0c6e118415993b507065f224a3c6491642194c57d8cb115da1e844a38b2519b62abcbe4836119ba1584a238b172c3a2b74aaa9597012e237441894b704f9337e15b8469276933763248b21128e18dc5924cdb8ca62bec3248b21160a2c746588aed128e2c943be863b2faa2b7431b835d08c2336c15b8a210152537cbdd8b1699b7) (ReplayFast.packedGroup 6 0x240615a93de91ff143428189d3133a271247cc3bd078213ca452c17d1ced1b5e1dd83bf1fed1b3e367932712291b3e00f85bd077a0f0448688f90d9e246436b891d16ea0dfca4d81c9253608bc6af8337121e140448d46d78dae51e4480883904c24fc41bb81c929351b5e4ec97b88d9f243447c81eb13b2242429c863d0f3e11942cc92cd23c2246c3d889d91212162c1de83c128f224041c78911114a1b3c1bb908d075e23fc0e386d709f2243a8f0c79f0a72243447c81eb13b224242328599259a18f42c583bd078251e4480838f1222229436986d111fe357c4874911877e0f0438b871b0e3a247448887ab06fe5bf429b4b09838a0eb2486d8932f32246a47bc1fb06f22c220d5c18d03564784a92891511ee14248ec890ca3c3246ca929799122906ae0c681ab23c148169028a050f3e2822902c7990f36280289eca05127e14144f641ab83562f861dd83c10272137a2a1c1fb17c10e060fd838126dd06ae9a1817d06fa06ac9a6895513b20eec1df913d0a864904908841b245947860128017015a25c24fec9fd140d47661dd83c10d8613724e7c46708e2273a086c35f021927f62a089fca387140c48f5191877e0f04ad5513d88da118c4e550e18f6a4ae2802c37f050d3a963d583692dfa4dc24acc9fb13420d7cb5d43f187e215342ac89fa87e3257429f8958831b063432483f090bf50a4a5788b8831b06344db87f107e1111648284631d49063648289d9134a118c2e385b507760ef41df83c103ea438429c818d1366516c4cd885f200a27043ca871b0b32225c98188b12322111489e89bd235a25442b589ab0d9a1a7c39e841b240946b604e8c96a27b0fc430c913d07e146468708539120a27644d2846303ea40144e087950b3222541e083bf031a26cca2d899b07e2162cacd912119c626f289ec7ad279544861de83c10da61b444c28d5f136140161e083bf031a26cca2d899b0b1e438429c890513b2269423183f107361e9c93887230ad225443c689ab013a058c80289bd0f364b8c092892aa00b1b7427d89b090bf06344d990e10a7224140fa89d9134a118c05a8025002e0efc1e080bd10be10ec89087952009448648289d9134a118c8708539016a07d405e885f087606344d983f1004a005c1df83c10b32225c9819121200b27049388569015a26ac2519004a2430f041df945b133614e464b89510ad638ec4d587712796186428389bc90bf0eec1df80971fed02f642f886310ce226c05e8448831b27644d290e10a7224140fa846307e202d40c6913d0b32448444a513d8f1e1e6c9e58619137944864ec89a507f6219c443844928c61d944cd88b904d65d844a8418d920a07d44ec89a508c60fc40128017015a063495c50e193b243844d2418d8a7a27644d2878f0ee21664bea8895031a266a870c90508c6009400b83bf170626cc4aa8951015a5a9269ac95513650fc64dd890513b2269431e8469016a0eec1de83bf1a6a26dc0fa879f1cee43844e086370aaa3fdcb2280970c0e49e403383f0a1c327644d283c124e24da44d9899b0a7a06d273bc0250776005c1df8e769a6b24144d289bb004a005c1df83c122424384a078951015a34d44d987230aca14ba69ac905013a18f423480b5077a0efc1e083fb02ca34d4a86892b027e050c897c4f31361438648289a5137611a44e08637004a0eec00b83bf1fee48c490a80ad07f6106487089b29d4b24140128017077e503c7528951015a26cc04e97b4a24307b449550f18ace2552870c567248143163ed80e693cb0d7cacb49e1813a49ea4ecc653077a0efc068845c9387073c0e381a8933b1b74b6c498b8c8e11524aac16f2a25150e2ad854313f906ae4aa81ab12e30eec1df88f08a332084a329498835706ac0e8851913ba05bc4ec83bd077e115c5c189c28a3302a40d5809702da26740e8890d269a26ac28c83bd077e503ca39845713ca27844e1835d28a114661de83bf016602d486241aba1c227740d5934d135506aea8989d9035643844ee90f113ca1e5c49881ef071a262c04b8587077e0f042a4808d121a51cc4f0863708de0adca469249246625c428c83fb0ff2270c3299120a1e34384a0789dc93c7143428190f113c61b744eb498b877a0f040a08143131544861de83bf015e11741fd89c2a1e3140cb6c89d6a1c324c4a8985c7077a43844f1850313ae1b74b4e50e18a1a24c286dc0d124b906ae93281ab03fa24c486d89dca1bf0b1429650db877a0f0428184f313ad262e4c58d5f13ad43164e1925d12e1423619b83aaa0f707ec1bc81a8a0eb11ac31b93dca0430ddc1998bee9f8749bca884fbb9f763f0a80ecc41056229e280dc331065a2bba7fed3e708fd3feea3a88332d013fd632e88389eff5efc2c04ee586be5c6a76fc6c10e213b76162831a9db70d74acb4ed38ab207aca184d7d8f5e1c4a6bccd792ce635f240dc7b106ee206a767c0bf0c825ad2766d72f2d8136ce6d983ae9d77071c0eb9497075d0b5618a831905aa5c02753c3dd1d031ba4b6b4e79856a0acc5094dcd95320ac46304cd384d6334a616c2b314b52e261588c5891ab1b7c962410d8f2a1564b8d40e180b20ef47408e7901c201cc75d8e7901c203147538e8107ce0fa402c8301021a5444b2382a12eae09bc3c18ecd09260cec439c6c10bd50436753860526fa0cd402c932f01c2)))) (q (q (ReplayFast.packedGroup 6 0x6344db83bd078213ec897408d831a5c7c4d289b7028a05644e0801f12d614f41fd94a12d7e21a4433899b1112225428b895106ea05b4046857509f226aa28bc8b90eb633a227cc3bb077e481c1e084a3245506360a2815929b627020a2c159138205144db84f9004a005ca0780ac828b05644e08145232226cc27c8097003e06344dd896b120a14f4af5414589f2025c0c689bb120a007c4b58539028a57ac4db44f9920a05644e087c7136e13e428b85730d9d145e00f818d11fa0eec1df949489f305644e087c7136e13e44d9801f031a23f41df83c10faa3f5c28b8fda8fab1f1c4db8145003e063447e8fdc828b05644e084f91366161c00f818d11fa26ec4b5890501660e4c29c85730ade25444d5846f03ce059407487f90fa61f54452930b110e4c0c4d8934b031223cc0a2826106b2266cc0f89848f8f06344dd8905003e25ac4b885392bd624140ac89c107821f1c4d992710d9d1f1e48288f90a2a007c4b5818d1376241429c933d112a4c2c9a582610b2a05644e085790f8e52b44cd48f982b227042ba86cf813a25420c6c18d121911161df83c12f0506364828445136e24640fa86cf0a7206340ac89c10f4e007c4b588f913665284b5f88671336225439283730b321d443cd86bd137923e600f80250b860efc1e0945b287911160ac89c1040611144d246cf92e206360ac89c1120a009400b80ad071206344d584518aea06ae3648756831b0efc0ac89c12d6226cc0c68e250d9e26da0c6c18d137a05644e085730a0e26da0c6c1591382007c4b583bb0782617c35e819f054e4e320acc3bf078206ac4a88159136e24042288e3b0ad61dec0c689aa88a323e44d9891b123a05644db8795003e25ac48281f50b322254433845129422692228c20308a218dc4dd4901920224760ac89b70356254429c853f1a69246e0ac89b7077a0efc48c89052ea65c7a48cc47108ce26ec486c203134923e647c86d6920305644db81ab12a2007c4b5895512e226cc04b88f9120a57ac36789ba831b13ec0c646cf877e080c5c189a488a305644db845113760eec1de86cf137a23c630c83ec88a311440d5975f12a111460ac89b711e214e422888f9835602a44a848f182b226dc0d5895112aa26cc29f8451015225c2228c01f12d618fc32b890511fa07d423893dc82b305640d5895121e226cc22889bb0c6e23c44dd8793003e25ac1dd83bd077e3fdcba98097120a23f4a6048f193760efcb8989a488a306aca77895082b306ac4a881fd0b4606ac4a888f10ae226ec31b89ab035625441dd83bf07821144927819f05d649840ac892a91e306ac4a890f1136615240fe83bd077e1684a3987751376115431b9229134a49042219232914b04fc47c46cf8a1a24aa0d5c3bd0356229447886cf2c6a26ea478c9b703d61e542b0801f12d60efc1e089a52e3e166444a889710ce4c0c45894a1293e26cca2d899b192e108c4f248a5835626dc0f587950ac205f439980250776005c1df83c1120a02b423688f10b3215f444b945b260646b44cd46cf803e25ac1de83bf114906ae00f896b077a0efc1e081ab06be266ca2d86cf134a080c4dd88a584e25d4c48246cf9366158400f896b07f64cfc446886b2942118c230890529ce26ea0d5c17d004a0eec00b83bf035626ec7fb94e70159080e1de83bf131506ae00f896b077a0efc138890503565d4c4d241ab803e25ac13889050c7e1e4c2b083bf0782162ca2389b328b6266c5ae88dd121a566a00fc9d9003e06ac1018301134a25444e0858b0d9e26ec31e8793114a24044cd871b0ac218dc5ae846111ba3b4cacd89b7121b4484c0b89bc92032294101801f03560c044e086cf137627644d28951077e0f04a2d94471365229600f81ab04060c044e0895106be5f1c4cd46cf8356007c101830112a21fc44db940d04c22704367883927e6266a367c01f06021fc44ec971e87e30fc44fe89628407007c180801f29b6080a27cc5652321080e4db89d9134a117c0d589510aae007c101899b02c607ac1dd83bf28fe3fdc4dd80970c7a1e7c17e81b5112e26cc98191910ad226aca69892a84073cdca2641aba872007a0c6d6d91361007e0c681ab114a243400f96ab2d4e257448f83bb077a14349c089610c320fca00fc2fb04061b3c4ec8919003e254c4b1895f0f264e04480401f8d9e14e41bc989303da0bec4ec801f0b7a0ef41e0934d277e48143b98775045e3aec15084f9015e44f44e7859911361f6448d850d1411246e0f6806d1d0d2466367853913b2247cc498379125a250c4a4863d269a24fc15a89188407246c9a18203123d246e1bd87ab003e16f41d781c93155080e367853913b2080a48ac7991235080e1bd87ab04060eba486c8a5031a06ac3678539122a24743d5837b121a2764199902104060eb248ec3bd078224746af833327024084493895f13e2624c2828a08924f27644938953138a624c28289d2924f249c480c1ed00da24024a7c7d911361662493c78f0f264f6c4b14901856a11a405a80eb0fb622ec31e866b0c0e5f72101c1ed03f6080c4a9895d12be02d403689cf0f3e24042cc491d83da27644a78987133207ecc498379132e1e44036891b2936265248dc0b508d218f415a860b27d5245648a89269233182cae74915914a247c47b818c92230c3c117490da686253a484c097192d) (q (ReplayFast.packedGroup 6 0x23fe0cf88f18112514a452cbf9208d22264449851231610448bb4889a30e465420c917480a317cc028486f8976129490c4553896e12d4250921c8a8f151c2af8553198521a610a82130e5e0d5a3e8c5590e851d9e7eb9173086a463a36bce5f056a30b2367c7a1280d1a0e73c8e8e8b8f11bc2308a148b871af42bb45bd845e53522dac54f254d16ae3d686828a2f18fc54197e689d7280c4f544478dbe0c621f8d4e92d350f06392837327210efe79b8674877b48dc806920f08463ffa1ddc58b00490bce1568323259106d629e845f0369080e79b8d0882b321dcad8413d90ee22fc354408d90da20ec23083fb30a6508a014c35f2755009632085aa803f5e5c44b401787760ef41df83c1003e005c6af96d909e626743b9877b038e16842978025005224c426e84df123e1b2417682eb07e21b3c8e08181218500a60128017133a258a012c3bd0782005c27981c7003e5b643b985a1133a0eec49f8a050a1625ac26e80250d92281a012c01f07820eec00b83bd09e6071cb6c87730b4224fc4ce8a050a1625ac26e84df05ca048434d83bf0ef614bc0e787330f222f841f8895d05da07941a98958802f007c2e385b50b8616f40128159126627b400b920117c227d428589d6802f007c012815913da549404685c30b7a16d42e3893307760efc1e08957002e137426f91d913ea1b2417582ed065e27dc1b091b1236610648db4017804a05644ab85c30b7a16d42e38933003e00a41dd80170782275c09e812524ae41a4250906682b3007c0ac91d92f9624da0acc94910de1d9a012c01f130a00948ec892c804b007c4c285c70b6a170c2de89330a1a47644fa401f91e2254c17982030dae0094281892d128622240ac88ff088e007c0468923055202a428b955112a20d64990894a888f0bcc10185031286119429c81f73166225c98189530dae025c1df83c101522544765892928b622940b28446804b0bcc101895312561b5c0128017127e14142758927015913ae4a982f3040624fc4788a01126e1b5c29c83bb02b223fc23080a912a207944878637140e55442b4808d114a05941fd84eb070a402c4bd87d1289a21a2487c953127e0bcc10186d7015225440f28937012e14e41df83c1121e516c2b489a1140e1e4ca22490f92a60bcc101892b114a0fec48c8181121d23c64a982f3040623c44968949927e1414502492d8a02140c4a448ff939623fc496495390de254c3b3c3bb077a1d9c1f649539d42261a48fc3bd0dae0eec1f780a92701246e8ab915d0822456a434d74712b90bceb6c87830ee626741de83bb07da19d43b3420384060234434837f0406023443487ab05e61b5c0128017267602b2434c2f31236080c04686d7012e247c4a980d510d227b44fb879512ae07ac29c83bf078215f431b945b288a267a4a9c2f31ced247e10183770119246e1798203011a1b5c01280170f6e4ffc05642f392be1b5c0cc819f0346080c04685c70b6a170c2de89ed130a4e5417989f50a1a24ca179c3bb077a1ec41d6870707d9080e4b08203123e25544eb420392c200a41dd80170782080c4fb82f313da15bc4eb813d12a50bce10189f712ae258437686d70a72009400b89850ad202b44f4838502b20bcc4e2420392ae25842e185bd0b6a171c49981ef0dae025c29c83bb077a0f041b0898f13da261410186c3138a138c090891b2609263e4b089878dae009400b9817015925862e185bd0b6a171c49989f50a1614344eb89ed0ade15c44b089f692bf15c44af89d692c714244b1493193c624c24c2c5950b8e16d42e185bd126e275c284893292c3171c2da85c30b7a24cc4ab896113e925d63cb988092330eec1de83bf07822462437c3bb077a539c437497188ca18f4b22496b93c627724b1c5071291257e4af89558b8e16d42e185bd12aa24ca4b0c36103d21e7429c850d065e27b4b408563108a20fc4f487f5107622c40b28189267e108ca90495f93ae171c2da85c30b7a27d4285893292ab142475089ec92a71af496f4951a386257249bc92b13ba140c498492b89f613fc49f4927940a277448fc1390d864e52478c3bb077a23c248ec63f27b9246e23283ed0c3227c248cd20909d2480a487c3bd077e0f0487284e921d924363d28e0484070ef41df82032ea6243a101d455040627c20c2c09d030924161c694e5108a5222480c09d2bd522261dd83bd10df4e041f7486993e252e448747d1877a0efc1e091ef09d247ca179c16503d60bcc223c5c70b6a170c2de893307f6117c2758923003e1e8c2cc8521112a1d944338887088e13a428e44eb87f60e4ca508641017e21a4a86888909d61472179c1eb02ca161c1dd83c10a0627d435d845f09c60484179801f011a25d419c94a1017e235443787d1131d0bce22f83fb03d605943d1859925c62254179809d10ce267c487949f1e6e51344ba48fd87f64cfa367c31d0d9d23e611b82331e7923ce0f48165030d22e638c87970e81229649b850313f520ce41983428ff307543c647d5a51a1a9a3e3c6df06291dbe0b6834e890316242c3848080fb082401a807d291d1b3e1d68c2e8ae708242ee861f0ede232a28bc7b1267513e679b9410888b4ad41e243758ef61dc438742438f4a5bea0c6c77b0ea105166bc8242811b05140468159877a0efcba9408d811a26cc0ac89c1088a073c8c885691356) (ReplayFast.packedGroup 6 0x5c92649a1802e56024cfc01726c1267600b93c89337005ca2c4999802e4e824cbc01725e51d6600b8758932b005c9984993802e49d24c8c01724e5263e00b92768057005c01545cd802e17324c3c3612d0251a43a240c9a52618c490680c890bb58cc04a47d58faa08440a2909310ba0b9c4c3485d8422051484982e720711f564c782111e4a01ec10a89910436264c01b82390faa45448d4963b0bc2209442e8853257a0f148c283e722f1264e10a90af213a37b485947d5806e08e48a891a90cfe4b9cb1d85e10a0a1f524c8c2150422421c88b9107223600dc3798982931f08444798144931b17242db85c50b7e27ca4c3d025047241224c2c037130719fcad7433f820619fc19f48058f5a2012492c21504220cd43e347f9924a2634281899083a7074c3fc493f8b6624fa39fc42b0e7d21be25b886e91fb152447e49818f2e3b6a4bec469176125ee1b08be292f308cc5014977810e5d22489c5c9122525ce19a90de92df1a4c4e8496d99f62fc201ac035112510160fb840492d707ccc3f45a98b1a16a2189c147062525a63d1981c92cf0dbcc0f44038c96100a016c02d1ae925960168e1292c700b47364961805a34324afc02d1d7925760168eb892b300b47224957805a36aa4aac02d1a71254e0168ec092a300b474e494d805a3ad24a5c02d1d8925260168e8a9287005c144807b276d25062ca97bc927f16ecb904931855252d2496c3c330092486bf98e64922f0e7454f49138dc64c1a483c1692ed9240e9f7967891f71dec18d48f589d6421c84f82411e2923ce174909291b712f466f4869818e4a12424c9b908d626d22dac46d0b691d7e0f987d30fb24c2c42188ed0ebe212242fc06d01c5212615583a4905f27fc4a089de904301ec15282a9137120663d49490851b1b4c0a083930b0e059c0e1939b105e0a3418247c3aa5e16623b7c7730b350a2e2d1857c80071a14001828a8e83071c1d6468983f652c213ec5c9042a16dc2e282110b7e337413e833513e509f610a821119ba17242db85c50b7e1f1c4f941238f3e18f49f4882080f701ec1088213263e01ec13e96cd02461d04344891708ce27323a0c07b0426084414d81c9308e1d84615812300f656643c195270426084414d80af2d9a1d0448b89b913260ac43d1831f25f2019cc40474180f65b343a082b312051d06108807b042600543a0412380f65b340918211042600544ff8913056a1a243a0d3d325f11cfe20f843720051b3e31d86ce8dab02d4c404689824601ec13e86d50d12244a36ac12300f609f4238846913911a26232890685ff1564a0542d5abf21c2a160c32d0c161b3a15ec71b0a920feca1f42bb8656620a13ec0d10ca61a220c1c46f1609048e03d96cd2b32048c0c1420787f6217a091c77527fa5cec1098dca80f7424c1ac807b040e088c13e89790f660e144c1836b12ce005c38d892d12d21e5c03d8123129a07a41c6801d0b6e171410885bf2e764a7433a809712da1e0c31d8ecb0b161fb49818831100220fc1a183a1063a0bfc16a896484fb09f41c2898284fb081c1ac8123129a24b44b4836b12ce5cec04b8ecb26061fdc41f8741063a2122111c1230305081e091894d00f614e42ab89792806060ebb8973a82470e0c849407b80f6048c4a689310246253413e807b0712085417b8921027214244b7412380f61d1c4b3827d125a25a44be87a1042a07a40b1835b070a0bdc1788121063a0e8442287f5024501ee4c1892d12d20b044a6836103d209f410a873f2cfe21143fa807b05ee04840c1896710d225dc2a688f2830724b44b4836103d2058c091c183012e5ec203dc9830582253439f827d12fa0dac4b388db12420854108807b12ca337419a89730a0a260203dc92d12d207a4b3f883d106251d41a1871b02c620fc45888450fea210441583610f4223d410382bb057a05043b781230ac206243a1931500f658b440c88170daa1f0c11183048edf24b44b481e92cfe21143fa876e91b724b44b481e92cfe21143fa821505ea04843b7c56127591cfe4968969042a084418e8921065e0c8449f8980858309f410a82c1063a2932160c9830ede259c38d892d12d20d7413e897d0f4208541c1863705ee04e4490896f03de236c41f88b10ab61d0a13ec92d12d2250c4c1827d06c20d744a6876f12cd09f64be894313061a6c49689690f42084c160894d0ede0e0c4b386370e361cfc47488471292236c0f988fb015209f24a4c92d12d20854108831d05de04e449089e7064224fe3e38964858325f44a189830d3624b44b487a103d224fc4bb81650a9a1c64160493f925a25a40f4897d1286260c34d87a110d2259c0b1871b0ac20b0649f82c08edf085410983710edd250e1c29092927f025cb9d493788d624ce2ab940a9263503c4bc492d86ee424a45cc1ed00da05723add12921b208dc7bc47418ab21e54474821506c224b442287f50eb6048417a869b11721d044bb871b10d2259a496c361042a24b44b3886912ee22e434d836b05e124b6b408361042a084438d87410dee26043e3831f12c921a60bc88688eb70d842ac81eb00525fac994896712ee057c4344747842a084c1b793a48e8b1d1c3ad8744925707942ac81572a3924a63bd877306c62c241a9492787060be2491c6532e69247e2fd937c9233005c35d877b30f2522a487c63d0d9d))) (q (ReplayFast.packedGroup 6 0x16342c8926b067616442c9878503b60c6c9c282fb1bfe382c1bd8e1884ef077c207833b06f209da4d4c45f15e5103e0ef85970b061a6c2c8858d149a138c4d4926b081e35346d88d93005e05541838df91b1e1f7c12287bd1a8a379c1f28da2881f077c2cb85830d3616442c68a4d09c626a49358251046e351420783e51aa2041496a87df10ee11f42748d67060e37726a8cd5d060e35424d4c58d0b2249ac34d82b905ee26a41bc8d5902aa35546bd83e51ada13a45c68d5f85f60cea6acc0310b1a1644935833b0572076c2c887850b260bec18d92e7270a35ec6b6837b89d22e321bccd35080216342c7837906f615f24d4cd4d1b6200bc0aa8df90fbe1f9443b88c71d2a26a46d183e51a8934066ac8d928b0734d420085910b1a077cafe8a4d099234042c18d599a9a367c69dc1551b69160e0ef8d011a6a1004afe85910b1a293426485831a4305546ac45839ab236d42c14d01abb6364c1248dfe8f8b16cc30d459783be34d4200858d0b22163c2d3867b1b9619fc33e85970f8a49ac5268155046e103c24e84c901fe2fac69c440f9c6e37a416d830704ef1ddc0e683af0675077e3bf877703aa1e1419a81df0d36103c385867b1b9619fc33e8611046e340471b8de9042a0b6c71696111412006c13b82d89a0316442c795db093a601c6e447c58b22163cb0445979a6a1004afe82dd1c6d077e3768d3508021ddc3c281df0b2e3404175870b1b7e185c9ec87c48b2f165c38386191a763b1a2cbc7770f0a351438582450b2d077e69a840103be36fcb01870705d636c42538d5483bf127c0ef82eb1a5a57846f041df893e34d42008d0102aa129c69e95ef1a4237ec69a84012bde57840ef81cd0b261c1c6bf8eb11d8e03d4af14d019aaa1c1c6c5440f8dda1ddc3c2869b0e1616ac6af840f093e129425f95e11a0235dc6b984151b0d340669a8d010801358e69a84011b6257f46a6440f87ca18442078dad1c7634ec6a6440f866a1bb469a84010f12077c2c8858f0bc21a9c45f87bd049208dc7058e151b8a013cb08822f250e006c2078e0f08860f442748e190992125a6afc69b1a5a3e746cf87c580621f12696cd35080234f46968e831b16128cafe8ed49a5b34f469a8401097612946b595fd1ce53406afe8de48f8b09242c8858f1c4e1f1433f867d1abd036e6968d011b2e36840188d631c7e036c3e687e31a52392c08284a7025534a669a84010eee16342c887852c0613246ba40db806234d420082371b9e013c037825101aa35142f38e4701b634a492c95d3099213a47254d639a6a10042f196f51c96580caed8e551b6a38aa696cd2d1ac537ee1288d449a5b34d420095fd1c96365c6fd8d2d1c7d37ee69a84011c42390c72884151c8d34ce2c68591149915ee69a84010efe1ddc2c681cd03aa163c2bd4cffa73e0c6a66acd0526aa34723e2ce0926aa389a378c5910b1e33fcae18d108b07092470445139a3a042611b8dfa820f335433e8d350b0634cc71c804f0a2611f41e8851100de1bc40838109016a119c0fa87c50b3139b6026806f01b636b272fcd351dc21002722ca1d143214045104e3b9a6a0e2c200427784ee0d5271ccdb109d234ca719ce33007200cc6774e339ad600bc6824df99b6237e46a64e318b22164c709c5f907c538162748bed9bce2fb4ad849f78eee27da15fc2bf2ad5000e19e80029ab309246ac4cdf8072337a6a8cd51046e33ba6f3c4e92579372e33e867f1b62576c6c94d5f9abe37fa6d5c1031c7136860aa81571a01091610c95fb048a33d26bfced51afe3a6a6bac70f1499359e71b84e91c65357eae18e189a7716342c9815517e52fc60278bf09a7319f433f8e732bb638c269acd351a7210ac20f8e9e9a733abc2098ec29a6b163c2c993131a6a35242168ec29a6b10ac21b8d3a945729e49fe8a2a9a1b031ca19845a95a7155495347fb82ca161c05a87fb11f92a865698aa106ba2a8a494c99f13b11d0619989292e4a0c5c3b887408a5b1ec43a0852c99f700f4a754ce18b2a5d9a66bc6c10d6217324dac7a7136a19d265accb5157214345e14cb58a0e14245614ca1acce545a616cc2d0c32325e6178afb0a022bca617c5032be530b66398af70c324ec25f8c4e902aa041428888810f7a21dc66b4be3a9fe325a5f0c43722f52ec62368b838aaa502a584c7930c6e3382582c1f501d119ae3cf866a953f18dc9d349018aae2402541c48309e529369d1926b1941018603096129413185c30885cc940f02749754a0582f21cbc1b596f0940705e4397934509320d4a500c55505f91d4e3d586c906f61d4a47dd6f3058a264c47d49fd819e00aa4fdc385035527de0e683ae86df0dbc1398d890b9927d605580a3131d27ce23881f527c10f4e6f383d293e316fc2fd85f900ca00aa4f6c7230ea10a563208294811b152431e808c93d71e4c31b9520899b13349b949e98ac616840e3952893c7155483a49dd8bf608442f28703253e56fc31585cc802f005c73d46ad802e1ab24ecc0172a29275e00b8cb481db005c07641bb802e06ea4e9c0172b65274600b8da090eb005c43a49cf802e4eca0bbc01702ed273600b98709397005ca5949c9802e61e24e2c01730f5270600b9894937b005cc4c49bb802e517a4dcc01730c926de00b8d66936b005cbc949b3802e57da4d8c0172c2926ae00b94fa934b) (q (ReplayFast.packedGroup 6 0x1349bc433d809a1d6215fc04d265909de0268994848b013494f4241809a4a3a0f0c04d0f19077e02681e083b70c74a9a962f2ffd07563c896c2839b0a941538a5c82b32ba427d8ae481032704387404d82b20134040842708223aba0acc04d010210a421395f51a91042602b942e8103013404081811b59036e5bb850d155102e61b092ce810301341e18d35080234b425196031d6d013605c804d07ce02041f58d4501b63b1c7468ec302123adc005c5d30015042605c80811a6a10042c6858f2bfa1324af785770af20e1c2bd40db817201341f5877701021e1438587890cde35142c6859301b6196477386f3020f33847d240db817201341f5877701021e1438587890cde16342c89674817302e40408d2d1d0634e402680670eee16342c887850b26036c6398af70a0a3214387870b0b560cd419c831d0c0e0fa4641891f186e399c6ec87a103de0acc1d28ebf1082216c40788a704be178435340db9cde02046968e831a72013406d8e6700b238c46a285d30de61a9c46087bf057e196473e40db888639acafa8e7d085e34ba05cc0b91cde117c026877701021e1438583e91cce1c3c3768d2d1d0634e419a891f1bb23afc42d88a70d4e17846cf40b99cde1e243bb858d0b2202e423286752ce902e62c88593192d020672f80811a5e57d47358d350802580c739804d0b1a16442c980db01720fa40838e671cde13a42218c2f18e5036e06d87070171036e72f8e3f010234bcafa8e6b1a6a10042c685910b1e164c06d8a4d09b235ac0ab81071a8a1be457d83fb162d041e72f80811a5e57d47358d350802580c739804d0b22164c1f48e672bfe39ba06dcd35080216342c786c30b85020604086c3010234d420084d92c06397c739804d01720fa473384e901b60ba46b580970b1a16440e681d5034a39640bf8aa916ee14345b940db810234d420096031cbe39cc2c9804d01720fa473384e90b22163473784d91ad638fc0ab89a91615020672f858d0b2202046b58da7149a397c69a84012c0639cc02683e91cce13a4af38e590e0e38fc3bb81cd1a6a1004af38707075a1dfc2c881d501b6041c57282e50d7a0d4c588835d15ad041e2c685910a120cac62540db8eee073469a84012bce0eb40ed85910f0a30fc57f82e506420c5c5fb40819cbe34d420096031ce601342c88d3d01720fa473384e901021c1c71f815715fd020672f80811cf902e672f8d4530ae08e46cf40819cbe34f469a84012c0639cc08295c71bfa367a026c081017233ac0268d05086a3462026cd3508023b84040804d063a1ddc2c685910f0a34743878109149902e60408d35080257d468580b91a0a1e04af781091a3902e6040841b1a310206026824d009a0c7469a84010b1a16443c2858f0102353405c84d9149a090c2bb40b98102353467a804d063a34d420087770b1a16443c2870f1b7e29349358dcb0dee135c7ce8d9e810333d469a84010242020405c96032bb634046df40b999ea01340ad80811a7a367c01781211b6237e408296f504821f7c2d38e391da1020667a802f009a056c18e8d35080216446948db1094e2df43ef87e10f7a21dc3e588830482041c71c8dbf09aa2bfa026c0db009a056468e80b91a661c1c0404159817233d42c6859102b233bc25f80372746077c33f867d0de1077ead78cf482b333d42f0869b017234d420095fd1a2219f425281590d4e232440681df19ea34d420095ef19d64ac468c41df99ea341401d8cd482b316342c893a2817333d424f80b902120604682410999ea178424f8d350802135c2648cef1a2200dc33e8105021211f42748d0719f20f941228d448213127c69a84010b1a163c43f88770fce22fc95495e50d5102e624f8d350802347426a8d05030233d2040cd45048a615a026c0db03be34cc24f80db04ee34d4200815906f6077c69a84010b2201345878155081d01360ef8d3508021dfc2c681d50b1e164c0848e3306f236fc6a68d9f2c061b2417482df02aa3a441d98e391bf22c946cc83531b262bec58b8b1d128a2fac02687df0fc21e546118add067a176c3dd80b90f96059c39e83fd1cda020447443799a420de2084cd35021210020acc0db04ee34d420081590a26042626484d51daa36fc27481088a27036c13b81590a0a144c2c685011272163c589859315ee24f43688d3508021dfc0ea8e3306f236fc6a68d9f2c061b2417482df1d2238e46fc8b1f1b320d4c6c98beb009a1f7c3f0879115b20cf42ea87bb01721f2c0b386fb07fa39b404088d686f334d420085832c0608dc0c083788a2734d420095fd05d63b546df84e90a25056669a84010b1a16440ac8b0b02aa165c1bdc2eb09ae0dea2cbcd350802103e6a68d8b09aa06046b541599a6a10042c885930a1a2bcc0ac84d508be3b1a0accd350802103c71985971b7e580c16f8db11bf2364c0ac87de8b2f34d4200877f0eee16440e681d50b06580c36482e905be2c441a98ad70b2e0d741d78ae48b2f396472e8d650bc65bd22c1ce831b16138c2f18beb2bb636aa207c2eb06f736fc0c08e8286f339cc2748d2685870fbc2fc861a84ef036c13b82dd05ce04842cb81df1a6a10042c6859124d6293426b813906f2358c6c98d9f1b32042c019963726aa177c425885101fa21dc45382c32b6234ac282850115550de613b81df05ce0b742c1824913ee) (ReplayFast.packedGroup 6 0x4572746d15504923d623f3ce7b0b562c3447087e69d1746e48da842723610b5e84982d706a936be6d785cc9d0f47748e0842723a11f9e33988570b56390c1f5823b0fce109c89190c704664592741c11903bd39de73b80f69cfb09bca064e778b562c3473b88e11cf718643394e7987420a94a9f4e778ce616ac739c3eb1fdd0976152825c8fcf1f9c8ab4b9d80e2266a593cb9d164d35c68e98d7122b939be6ff91c0973b0a941b0835b17392c9e1528b2706ba2cd2736c55d0ac2328a735ce6b1cce5a040f48561298d2f3e3cb8bce9cd70a945eb4e67854a2cba012c71b0049397e3ab89ed0af10b5e13982d706a5367e6cf8d8c9cbb263c27a4d879332361a72ccc112f8a30ea72ace551dea106c77e4e55886a10747c74e51811e09e2249cd7b1e9a445411b90ac804f009c2494d29a73234a49d484a88b5716acac2833a9c97160429284e28c8b1eb43224e47849243f2479c5550aae2d5200fc795003e166233bc5550a9e311a2d5c6192afa16ac47986769c8b0b244cc4837906e0782721c4eb213e3c6411e90889c7f1a2c08f49798c9217fa275c4eb12f209241238f2c8fcf42ec119911c81230244204423b8fce08ec11a40f98c2a1732052d70101f20c6c0608215058e00aa04fc09f014a00aa71dc4151ef535ee6bd8f3504663c8a6f8c6191be119de3d686190c8b191433b4e398e46078271bc77d0ea900960b180249a6b04c409b802a90eb1dec43a46458c86191469a4e33a7da4c341cf4e31843208ac1bcc0b706f115ce1db85729c57599c69c4ca199423372713c2f71c43126496f4e198732264c01581df02320c6a70acf6323b609448614e0f84362b2a705c4e509c6064c293857c9c13086c9f641db83b63d922c1c583315e17326bfc1491afd37feab691d108523fb26fec649307908d68549111046a45726fdd2d71e8537e616381468d5b424c356875096ff1c2c174965c8a7714ec5bf4de984820eb42714de7882a40226f2c993067537862d785bb0d99377689d8dd9a26a44c26e7c92d1f09372e2868ca29b930f7c0154dc5a25a106c8994dbf83fe4f52006c4a5001901461da80509b6719fc87d4db1b04a2ba26d6cfe92e1936ae36f83350e25369e4f685809b47155c9534da1a14245b41288f4095632a845584d9f96f24e1a1dfc7a7077d366601c90249b2f1774c044d9382ae056c7804d8f83ae19e41504d8b9a020c6a6c3c62f0b9935fe24384f29af7092411e90908d2b589c24986949aef5e8c2be47298e5a1ca45044d75881e4bb26b9c071289d35b655f971917a935ae65a8bbe8bc7177c2f1976b2209359e989862e9acb341483f4d638a2615dc2714d5d85b60b9c08f4d598f061dd43874d5581da00241d648758c5e21d26a8c1350055353694692b297bb1dec6a64b9b97aa2ccc5ee8839173535363178d008ce31e9c3384d49aac22cbc2b08bd69a8b0e6c14e928700b634ba69ec05b045d2c5e00c8b1691b700e446d4d3986320b6c18d4d3599ae592a699d26f07e50fb607083ec9a5f0de41174d2da18242f422190be9a57130c2544d298952131c9cc4d279a4e317258bc00f162d20de41b86e50b99349e577850318a134860ac8c8395c630fc2818c4082b3056428484ff18952f9e5f38c8318b534760f88a129a330eb49b64d11a0d641c2685cfad1f66106c7d74d0794fa143453c4d05897a12fc25c92209a031b9c37185cc8d471a8c7224cf588d633d267dc7a5051201ec37f81a70d5933e631481e099eb11b45384cef85da1c42675c6ff0e0a0782670cb030a1a327a66ad27f09c5320e1948ae897232e441908ac299030724a4b4c2f82aa3d9a611d2931fed305684987a713721d424ded09303a207244de81a49223180c4884c13a1261e9c4db867097ef1af45bec7a50ea12dce11789cb1326077a58bc01b13992c4e0e88b0f839206a2585c1990322077a200c51308020bda16bc2d70b992bfe12582491ee92bce3d58db295b32b2419d4ad797a614345604aab83fe03e2554c2cb005527de39a873b22e127768c4917f221e38148a44397872e0b2c2bd802a9353251418c499d9e6e09da4cac1cb03ba03e24a2c7730f0619d249ec77d0d32267a49cd5bb2d3e3052477ca43054a2982474c8e920b2132482d48e989ae13448eb48d7a68a3632441c98f09e50ee61da83b9230502060dd80808fcf43048ae8233223d08ee11d8247211d097618f821b04b91f864e98534869b0d3413c47df854e0ac45d147cb89d2041433e8c131bcd1e3608f89a48f130b6c14347858b3a166c0e3958e8eff404c3bbcea3231e10448bd4147828e047a3afc31f04361d7a12ec25d309a4b223a0c8752aed0d8e16283630e8119bea90942127c9157e337824904963e9a0eac55f03a91d6602f805b03bd1be60e8931124c6192c22d46f18bc64f02260c5e930e912ae2ef93d089531bc4254907d0982419a254c4a9095641b2378d07920fd1a46068936a8cdf42cc8d482511ea5170e20584090c5214ca030c06102b6055481340619e32055c77f404d809a01822cfc04d29d5165e0268cfa8b2701344ee4591809a3b322c7c04d1901069e02681a68b1b01342cf4583809a62822bdc04d2e5d15de02698a28a270134adf44fb809a62c2207c04d2c451006026869087fb0134aa443ad809a55921c3c04d13390dee02688ee86f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xedc03e43bb855a145a1c9c393077512ce2598c8e9acb0accb8a4d2d8f324fea3e8c7950fa134ae75395168d3b1e6434e49a1adde26824dbd093136d341681e9157213e56948b34c2d833206442cb4be3812e0be41788195031e35bc2cb4bc78d46611c57bc46308da55343a08af6964f555c7368b68961b00449b149a9838e526a4bbc977084e3b224bbd1cd0822475216bc08704f63744015817105ad1eb609c9452874f12d41d346139a0a392229acb271d0d123693f82732da90efe01282231b0d0e9e25d8d64847719cc30a802504460efc11d82d3918a190c4cc837729360a1c13f81c516f2374211dc025074e00f403a823b0f6650b4340423b8ce60fa41df810905a6186419d88e1004a088c1d3803d128a01d400c957729b212343518c2d04760ac41538467174d123633983eb1cd50e9e339861905a6238419d8e72868f1a8c15882a713510b4e33983bf021218544a2802504460d1c3da8835118a2664bb782d3050200f4340807485a7190c1cc8025074e526c14381c512ee0b4c6e843a786ca0e9c5e38e510b3d0d1e33983bf02120fac1f486150c1e25140128223068e12343d985a30cea071c5648998891b545c11186130a6a123401e827b010e01d44c9801b2cb62b2416f82dd0f5a1a3405647ad9c4e37d2346c4e309ca15ac24e448d850e0dac2464613873209fc14097911a7200f40e7859e8a6b088c48f803d010e264c56493870efd0d1e339839902120fac4a28025062a0c640e781c70b2e0a041a3848d9b1a3fda1dfc67307d60fa401286490d222c5c03a803d050209bc1df443b9c1629321dfd8a91fed0d5e8be91452146261482040db8d1a38fa06ac2950efd0096a738024817b596c70c4025817a0efc01287ad1b5502f630c802581aa0efc58694e90ce6550c4a283571942123405380a101b6424c4c9831b2cce58d461696b707de2934a5c8b4f136a17ec18e83530152025c13f826112ee367c33a884f0f1e15f40128b411d36558460640258b1630a405e8d6d004a190405f8e7886af0efc24680a70142036c849899301aa0c6c2fd86150c25036e586848d0142029c054809701aa0efc1ac827b281a32844c68673132653a4aa189450c1e0d5c5a7831b17c608b418e82191b7e599c0f194d907de30b44da858b017a35b401282a51c6502f674d80bd01b6303205ec3c30a7215f49678535190a0fe405f80bd0875184e1df80d5091a029c0508b4f212639f4324952b1356184c2e64d0d88624652012cc5d18b61e440124d0398ba156c6204c85974614045d54c0da32a3e4c12490f497c703541df89452e2d2d3e18b96ef13252c361df8399091a03bc07880a701422c34849899303be03543399543128a596c70c83e9005650bc2fd86152a2e046c73e85cd2dc22932586c48d01e219cc06a83bf128a596c07780a1014e09eca0681091c3233744c645358a6e14d4264858093532ad4b8c8baa91e732143a0c50518e5036e2ab955d0a06036a21cc4392f861662012cc2915d2312c5d38c5b181a30dc5a78c5d0da2050c1c98024891b12343394613ae1e1a641758146891b03dc1df970101aa251418d83170bf658cca1a940d04da39f4b9d828705ce184c009814707d218542e68741091a2932309c0d52e020efc4a2831b0bf637f4a1a940d04da01cc4e640d581aa1eb410a83bf0ce619d43098e4486f712b4695921c852b0a5471e8dd9047a373a14acf8925e208f46e240d581aa58d41df86470ce62514681829506f6599c9f7826d00c6085447980d52c6a19cc1f480f6923f247c7f094051fb1247e48f9175086a466248fc42f085245ea479c0a713410dee18c81c71a190a5618383092a2234e476e8d8d04fd035610a82b91d3a02a405380a1077e264c1bd8b0d058a550c4a289b506320864163899b044a035433989a9134a27c4a748063059218544cc85cd0cea1e3c0259517185a0a5448f835904fe367c6964295985236c4733845f052a22544794295a616219c14a491f9852025c15c891f05c20b8c7378be308be2e6a737cf3f26b6427c6cb92ba9ccf3a445ca8b29175a24ac55a4be39cce31746068b4f0ac22f8c1a14e6b9cde4572733c2a51cd6399c0b18b98852b0a54a4f826107f218ba5cdcf5f04924302593ce77084a10ac8e249a981420854053899307323a344d4437b9d3a02840548215077e0e641858307275e19cc74f9585058e0b1416f82dd05b630a44cd827f2e8609846e892932e8a0f341f2837b0c560f7c0f0878f185a2934272877f0a723a8c5a08b2708be3b3c5cd971915693a8e3bf8c211c7a479c20d91f09c7b38f420a824904663cc274fc3bf060e0c2c0508215014e03c40778d731c310d1e1408347050d3a763c48215077e5c0407b89450ce60c640848057281a09b403989a09d1b085407880ef00ae3a340ef4e9b88be325a479c5992aba0cac4794e91865a0cac5614db19b620cac1988c5a9d1f092c8e949bbadde26ea746c1191335213e29b84c90fc118e642786389cef47548de843123a139be8b2842722ad2ffe6ff8e6f085a3f9a5f3cbff17cd1f9e7368b850ab62da22d5c38517ed0efe1df85ab161a39ec47087e6923f3a3485c47e78fce4ebc339891f27e639dca0689450c9239f49379635315209ecb6680a7014202a42d58b0d2aee30b4696cd2d1d1a2d0422f8f5f0492) (ReplayFast.packedGroup 6 0x5fea688c5031775342e6858d11084610d483148c191825a4267cc85d080d32ceb1485c11959320e14f96469803138c2728c950a4657a25f0c39913264f340ef81690af92f1e42e840c886710cc7e98be122ed10ce5e3843108663f825e3d1a3086a3f725bfcc9509c617041ff849c8ecf3abc3b34b178c4a18a415f876a917b437445e8fbe911f2c34447840a95571c446ac8c8293bb11b464f49cd8f5638e24cacdd709c9223e070954111bd21763128cf88ea71d4cc18476f892233c23afd735111d1d4e291938c84ab095469b473fa2ea42a48cd95a5208913ee27d8d2e8cdb3a3c86045d782225f5a2e9c45708aa55040e481d726bd03066bb84e2814b1c9413c40739c0a42aa025c62b0c4e33aa011c33b1145005e02580710046012c039804107ce58cc00b402380965c0403983e7014a5fbcc0b85d700820fac11d80c10042008c55587bf26f60cd402580730082008c0108aab0ebe0f9cba985d707d608ec1368d652b3a5aca060c04b00e25c0403983e7014a5fbcc0b86ed2c66175c02083eb04765cec1438e7500561efc0ac813526f61b0c3c48d5d0ba6132439f80c1245a108c80740c1885e105480340a5809601c4b8089950bae01cc02083e704760294010802301821d7c55593c51d760f1cbb482752fb21ee483785838cda160a052c07307ce012cba980410ea608049e293ff264e03143b98e7f0b7250d405288e1067636b474f47538bae01cc02083e707d608ecb9d97691cea00ac3a98d7f1d751d4e659967505665954693824b0c6e490a2ebc417009658cc039804107ce01c400bd73b002d012e11d807300822c341f383eb00ea015c029804b0bae0a1c73a8bf90f061dd45bf45d7882e39c42eb8cbf0d86592c22d8cb08baf16c473f44178bae1d4c20b8fe08ea710bc20a8fd68baf3f648c384232331012e039804100ea015c586822307d608ec3a99327009639a45fc88df0d061dd43268e710b3631f428586d7078e27742eb8c2711c23fa46b8407d86d65eba025c073008201d402b83e7161a012c738805300fa116c3258e7e80fb32c4025c073008201d402b83eb028a01cc3a9932706760f9c1f589cd197e1dbc24f804100ea015c025878900fa596a3b7c4d70ede21724e6c0730ea64c9c19d8b0d008216c43c489cd1cfd1d4e039823b0ea62f1c56b8041161a01d4029805704462c5c4eb8e3f0f061a547244bc7878e39d475d475380e6010403a805707d6051403983e707d608ec020807500aa015c0298e731bb22c343a94417882e463a3a9c75308ae550422d86251cfd1d4e65f8223178e589c4e8951709e613dc71f8409067613243b9877b314e1d4c41a873f1a92558488c821b180139ce1e3965f149a611ca0c954d17e611bc235977c96872fcc5a18a711ce65e82760c6a308de59d2739c45f3035277603a805700aa088c19d8ac91ced01f63b9859b099239cc03e8fdf082e463203ec9dd00fa105c7da4ad986022b6471f4ebf8676367c99d4ebd8b02556c2be40739cea01ca75dd65f056659a2039c23b123e03844108ebb00e601c4b198ff7002f005c1404ebb923e038411d88df050255046114017a5263994aa0877d002d3ae67388e7c9d6f5a745264eaf9d5e52947f0488f911e0782757c41b1d5d3ad616d8eb186ae0604812909d2c7a42ca719cfc32a81389e71982b31c4d3596bf1966b1aca117cc154cb397e659ac15995390a0a32cc22f8c749d5f108c7e94ea7af1e293274fcfeb23aa108c8e44e9d869237be6f782d89bfb09bc6fe4e978dbe2682413d8170f7d1fce41387f28f7f05643df4e6f97e60cacb354c8387d239925b7d54125252c6ec67807482b3056415988c19182608458d48c189fe3a5a403c2b516dd1efeb4882b31905174e07083eb1cde43a485b9105206a44042f785d3100e23043df96550c1939be125908124a626148d74e5182da394211cce6f047241248d4898522a13a6e82290a92336452c25f89849d0f3a1c8d34e8d8cb23a1eb9e90b09cfb519c6608d8c9c6738cc5a84aab934a2aaa73cc7830efa1a644d949cd9bb22c3403a89cd0f06596a3e2c5bb0f8912c68ab903d0962457a73bc8df133e2fe65868dd9139a237a5b7c2b314c12cf659e8b6f06ba2d22452cbf9114a12fc8d24e73a22246048a58e05232539be81c911b130a441a03ec07d3065382e705917888cb119464b4e6daa1e458c379916695af2b5c733ce6705520ad45234e6797b20a9c54b4ad795ae0aa415a966295af36441538ad69c931a8c15a96749c8b26cc22d4e3f933e0a8271ed52b135538ce1528b309c4f0aa45944e21858a0d4c3bd8edc9c17442c11c90a2853f567c02b959d018a0a7a6fec2270b99175e68089ba80fb175c11c89dd220e40e4081807c9bb3004c9bf4dcf89ca138c2b1849c8c0b599c30289029b8b127c7104645804a088c3224dbf85d20a1a42ed39d10b9361e15882a71b0d36ae2828baa9b3f0ddc19d4d8797562e8c2828ab490bb2c3401f807513760b74b2d41a5838e0692091c46502451d7e060885c877711841dd42ab85561d7a4f5c54913d52766acc89d893af16c44eb49c59392271249fc5c1127d265e4f789968a5b0cdc2964c8f88d250224f7d6cd0445241629184c90b62103401085b309350de610c8378851b1c7414645178a9a24121dbc1e513dd0b5616a909280fb)) (q (ReplayFast.packedGroup 6 0x97600b803d04ba03c403a8d37002e00f4078807500b20fac13ec4e503321a0212ec059002e0fac01e80911bd22e7403a859f04ba063c340425d802e00f402c83eb012237a45ce8075047313940a3cc2d0d01051639f827d0047545c45180231b3e0ebc17b87730ee20b640ba957681c3575c615892501c1043e849819d1a7d038603d89a713b609744c4409183a203bc2cb4059802e024402c80f11856024402c810f028a0384c0b8025028e592c6848e651aca611a0a2c091028a0f9c11c81470e2108e600b805901de03c4038809104720b9c17590932b4234ba11cc14507ce024402c9817002e03bc0788071021e1bb401e81472b420a7c11c899a853f16dc9dd849f0fa908e60548115075a0bdc1c28239093e16044524239847201ca0a2c29f021e051214fc059002e028407780f100e20a7c17382eb2126266c07682411c2e088471188cf1b350a7e02c8091302e01c4087801701de03c414f8017014202a407780f1012e0ea438286ff0d7a0b542c0899b1aaa382cc23925703022c6a1d4c017012e002407780f10dda575c39f87d5133604541ab84271d0d0a7e24f86c3115e138c1d687d51335016600b803d00ea016404887b1106a1a02039d0a5210e01cc84e40598476005c01e807500b2024402a97ef00a62c3408780ad1d42051cb258bf908b62d0cc1641478d82051a087c017007a015c03a80f101de567c108899b022a0904048810f0b1a2b6414f410f802e00f402b807501e203bcacf8211133604541208091021e0a7c9be926f04f616bc17b81478d8632fa087c335012102f632f96668123005c1f680f10122478c08780bd01224c9c00b83ed01de00941f3803d028e028475f8d9f0ee61dd4849957708b6611c13ed67517e605c6232846111e5057e1d68882828f0ccc048410f81220e5400b83ed01de03c4038803d042202844cd8115021e0ea4977827b0ee62d3c14f410f87da024419983012b39024600b83ed01de03c403880bd07ce00f4048810f1af2009441080a10676545c70c87730f064ffc684906e821f0fb401280911042005c07780f100e2567c4cd8241021e051c641959c828f005c07880ef2b3e0094410899b022a0904050803d169e1e0c373943515b25042087c017017a0f9c1f680ef004a02444108071133603c4acf833b061a4f344908241075a0454a8b803d021d046e08d82a9056636ac5d1411b9c3614143f7410f804a20844cd833b028e05c40af830d063a02840548097021e4ffc1f0878f0f5214e463e857f05ee0f1c1ac827b0962244471381e503121fb49818887107e0e8472c850518163124a318c32821f293421d906f078e09fc17b86b71bf9024604881450122352400b83ed01de03c40388211133609041d68115021e2384ace829f26fa40f48af91431c664a4c2f68685213e45948ad80370ae5043e00b83ed01e203bc10880711336045405080bd07ce00f4a8b8913169e1dcc3c186e727fe50d4a088dfd078e2932048c01707da03bc0788071017a0f9c01e810f01420ceca8b80911cca1e0c3ba8e1927fe2632048c0a10676545c17d802501224ffc1f0877318fa38642e285b7042a4bd49ec875281230cec1cc827d2cea3794015984703be4f347468091234e10548c6410f817a0cec1cc82fb002e0fb407780f100e200f41088307061a15ec0ef802b021e05dc454811b07c231f43a9d153208610548cb8d231d35046e00b80bd07ce0fb401e8071042203bc19d839901e20c340ef81770af600ac08d8171021e545c0128a4d2d1a10ec13f980d0d921adc3dc8dfd0ea510ee1c282e917c213821f6c017007a01d434080bd087608ec9938017007a01d402b8b0d04460f9c41a87732aee0fb221dc017007a01d402b8bdd087635e25eec017007a01d434080bd087608ec6a48017007a01d402b805507ce30b4b0b8bdd11c24574a9b8e6d0bd24eec26784f31d812f76a8b83ec8877005c01e807508761a02262c78317b910ee05e833b0476005c01e807500ae0f9ca8b8399185a585c1f6cec1308d02f62628071017a35746b8957911c20fb4abc801701de03c4700843b0482424c4cd4d719aba02f400b84c501de03c4038802507320904abc899b2126208421d4d5d817a005c26280ef01e201c417390931aba0cec1ca8d2e9abb02f41739093002e131407780f100e20e64697c241133502f61f680bc9907005c07780f1007a0e6c4f78c83010e00ac08a8ad984f60bba49ec039279d24466978ac1054a2baa3f7cc4d054a2f223a9c911286a60f43f781e089632b64a088911127902f626280bd2af2131405e8301072a005c07780f100e20cccace80a106ee424c4cd811504fe3ae43bf4115822a3a0a05ec017098a03bc0788071017a352421d909313360eb43a988e122ae12c40c0909e8ea7424c4cd82c705dd10ee00b80a101de00f413d8e6b11c226843c186e7250e50d40a240bd898a005c05080ef01e201c401e833b073202f48498de513364f3413f94670efd02f619d8399098a005c05080ef01e201c401e838505d20b6c3a98de51336077c9e683ad254a1dfc45480bd0ee64ffc21d47538b8a1dfc20687530fa91cee39d90fe9a930e644708e009a6f1a0401e818f032a167a694c1fd0d012c6e21290ac898b005c01e8b1a89531b2417c437b9a5212a4262837a93ab1ebc4ea4d2f8566) (q (ReplayFast.packedGroup 6 0xd1c0cb915c8c63009411189b5128a183c30a83ef2cce49bc0318649115e004402480ab110614d46d786311c3e0ffc34348af934200844d54485890a138a451ce911569223e39b8eaa910725dc8e291bb237921765a088490a1a0162424caa115622bbc1ad8ade80b32e2c02c417b803605ea417d1cb0de6473a413cf5f02aa415a40ec5e72775184e9ad86128fdf14145b247eda44e13a491c459f8426167c66b406587be01923ead89f09d51efe78a878b83023d0a3a9c45b019e50ba393d0a91e921c2e126915c89d723d472184eb1e25197e32f9051097e471a382c40f0b991c0e2f3939e8547194c06882a289db138c27284ed1efd1bfe6c9935a87ab17ec1ea43ed94420fb458e46ab8032006cb7c804c82f700640bd87588247048c64b46a5ae0a215a349c28910ad197e25d84bd20c1184e81e915722ce36d48a145ed8bca186a2dfca090b3f189c31582448753545c1d44597817a0fd22c6d66707dd15de03681ed122915ce1938aca8aa355cc667453bacde13da258c2412db512b635585a70d491196754938488a7624498095c8887707bcbf4440b827635421f6c46715f50ebe8e98f5f04a243021d6c759285d0ea6937966f2fdd0e9e952926f09e213cc301966e84571994114966704560534c57439b97fe37fc8de43579366115216ad7e9074a5d44665429f8a8e154429d427d8e520d4202cc05918220d7c631425d877a12fc685423b8d7a61842d540e18e0a144c0704235874e184a110c63713c9072e0e58b3d188e0d7c60440a58c5602920eec4ad23d1064e92a84530325076623797a083972cf41b0835b183906fe53b8a170a0a29f20d2c36b2d45066e0cd846d08be29620cdcdb714c1065e57b86a2832724ec90f842f1ff1057e230881c828f1b7479b87a5138a07820a2c46118d1046e08d814509fa1414571414595da13fc622411b989e2b942858c3e81e31c2c2bb8a0881df36cc85a40eda1e612bc87d40e18e6233aa048c1f111a60bf203ad641117901c62828ca480b32e2c5a9405795ca14045764055839e0692011c19b0326077a00bc017012e01641f583e90476051c011839507361e1c0e5877903ba1e2c0ec80b71ade4a5422d84f700ae015403880750122208448897e302b2359407685031c6a3a245f68eb2812308841ca8e111cde38043838e232fbe366a03ac39907360e5419d906f1a91015602c80230f0e0fa40ec84f703ba1e2c22d81cb0ef24a541cd83950476015202bc0590046005c04b83eb0011015646f8b431c21008e00b814700b208ec1f580230b8a424c11187610152015c69f82e70d860ddc555882100a9015e011822300b2005c11d8761302e03c40a383eb00ce1d8484982110b7e181c49283771042015c97686c3046a39ac424882f08d65cca02bc5c501c232543bf4023802e008c02b80f101de09045ce4023802e00f402c83e9028e015c07880ef173a0eb44418023047601d4048881b0d86209a048c017007a01641f4814711062e7405480ef0bca08ec1f5876b0f8a4e7c7228e3f08160244993955106ee4cec39387711ba6137a048c11b122101d602c805700460fac03a86110e061bf40a24075802e03bc02c85e5028e08ec1f483eb0ed61f14722805480af008c04880590bca005c11d803d00ae206c3588e7680af005c01e807500a6015c02c85e504761f1471f8e7704764c9c56b40918122016401186fd0e0618441f5814599ae21743bf4091804601642f28017047600f403a80530f8a0fa472281470ed60fac02ac40b0efd008e00b803d00aa03c403a825d0122005c01e805501e201d46ec805907d2008c0e397ef04760fac13e815f25be4db424b86930b821a0407881fb0332223ca15409180b20fac00b873f007a008c02a80f107d2071cbf7807504fa575c11d868101e205f47508199032e2f8c460870908de11ac51540558046016400b83e907d6024402a8b9d075a37a40df8145025e08ec61587be828b01641f58017012201545ce8241075a008c1f481bf1bd2045409786ed0476051211cc46b1681051696f873f06ae230423581811922429427490aa80ab005c01e80751a6e01641f48023002e00f403a80552fde167c6ec823b07d6051411c868102de125c96f98930dad08e602c83e9002e00f403a859f07d61a040c886f91111051602c8017007a01d41f582388047005c01e802301e201d40a2825d832a1a020a2c017007a008c07880751bb2016411d87c507d609740a2829f26da4b7c0afc15f0dad0a7e0a28017007a03c403a80590476051c1f495770f062fe40afc1fb0d01051600b803d01e201d402c823b07d605146948a4c828b575c0e481c728321cfc6948df7308a2fd2011c017028e00f4048802304822e7469b802a8047005c048805904761f143b5814707d200f412e814500464c9c94a859d0ee61dc43ba87a92aee116c5fc8d1925ea01c4054815f0afd008e12e8017012201640a383e9007a008c5ce83ad11062932011c017007a376412e805904761f141f480231499051e0508b0c828b005c048825d00b208ec3b583e9007a051494a859d0ee21dd43d4845b25ea051c03880a9173a15fc1d6815f82ee14da0a3c0170b3a00f40a38074828b016400b809104ba0fa401e8a4d028a02840af8b9c828b016400b823b0f8a0fa41f5803d161a37644c794190289) (ReplayFast.packedGroup 6 0x154458f4a35946a55845c2854916f530960f98c2501c50306060858094f3073451f4a6994d229e42318c6894d3117c2368a68887307d421c4d4f8496095c77f4d499ac223ca513ce1307dd2626424806d144d0ebeb9997f884b30ebc12c8f95049e3c8212cc259049a43da3c2c9891f3e093c791408193821c4c308808087b30f6472242d185a21e1269bc047301d2fc62538bf0946b155c51a4d33811e3a725b9c3351d2d2d9e3d497a893ff27bc71f49cd819e538a1eec6e507b90d2e316834a891715ac245462f8e5a18ba1cac39513990da61b48e4c8edf05243b749d793de275a4efc223004a27fa43ac223004a277a16bc21305ad213e3918e4a865308445b9428d86520a32006c67d00191a562d9869487a70ed41e947fb8f0621d23a3c9d3109d0e5e10a83968d5b079c3fd436f8e8e0dba28bc1e90a2d15163d286ac853f2d9c14f85449a5f0d5c22b82cf13f9320e6418e1297232e445d54d2987b6302204ac1cf03ae0252691cef704a2404268cc1a902d205bc24e4d0988da5e5267fc15702b63c2232fc1f10cbd1b8e2dd86e32e0933d64a18cd7933e4a1a667cbe708da26fa666d52b044a1e0c4dd4cc3802e076a19ec219016e0cf258cc53d16311e1e3b9878693c3155c4f04c978d3e39a25e5c1db273e13aa161c2c307ed29f672e898f14f9295e8ef86f323b5198e3cc8662946b15845e543dd87ba13c2513d741144e295c1ad8a34992b2c8c556836115d530b62378463191525fe4bf8c2d16a911561ec864f08a92b5e945966715ad320e4fe89b32509320663a850514e729cc2378463191129ce54b846114e531d6640846f08c631d2640ca8508c229aa61fc4a7097e47f24bfc54b0ac2315a3c2c97f005513ce27984c90f0913ce27884f30ee65a0a616c5491699251e4a38dcc983b4a0c7ef4c0b8b3632042ce4aa1954211ac2368a98981327f422d473f83b21cfa0bbc1770a6d2ffe136829a94fb1dcc53e4bf999b25cc472e44dd89ba2e2c24e41cba4165dfa02cc05903952fd6668846919192fb6859911b046e3d4a0afc15f14f6118c6354be3839216825f0c4fd14312f2e2a58cc2957735b45e58abb15852f2e6b6971917952f7611e82331e41174e6c685d2973b1ca41a94b8baee61392587c45b0df22c3a5b6ce631b192d969ba925b0a0e5e7a2afc55f22064abc7944b4f9a663c9214dc94305352d0e12b824b1e452a4e15a8a92967b421c0c0910a966f125496f4abb8a02143455d4b1d856a0a9c5e94b1ba6320a82586c25704963c72079c20101e52beeb69929495ef1b5c734850b0d052b96851917904a23d0a56fc0a315b302ac0154293843202dc1494ad788ae115406791be9597143c4a382b5144d2ac60368abe83b333d40ec4aab9ab6264a554d6952152465c1288f4894e3250c9434a6fa15a46841288f4c83b30764537846114e108e611c850e95432a542378ccc93fb032c4fe493f85ba24fa53ec78709e9025604a898e94ef2bb45928361155d0166424850b00b1264e4c9831a90df11a461e45538aa621ba515cd0119fd27966208b6906c2328a4edc33b254a29322c1c21924de02dc27b87730b0521be43792210946492a4dbc60b0ccd26ae30592e48a8b2e142a28b7a934f003c7304837813a039a0c1c63d03051fbe3f78b6c8f0f1dec3c18787106d0d2e049834b04f118a631492f48047008c2c04591833206442c8489d913a3e1421b8ef29313093412c90fc8a6f274c29b4977884e10548f2408b809a077c045802a92771e9c4db8674922f45c48b7873522d524568f391f1083647ea489c4351f0123d60498eb891e7067ca2948d3922e2cdc551832916a522be2aa801e8917122cb0c469783ce287232fc1f503d6282a1a8cb11163e1404592417582ea2aa41a844ed89c613bc2764027804e19ca309c56f03550c662bd80ac82774c4c1df40278c32009c2f3813b0f66009411185a3038e4ae433a899909d65b4442b402782761ecc95c802702760ec42d181c7128a23842c68318804f185409d87b30cea190c94a81c7253a4ae44a2942d0b360ec4012822313320fbc32f80271c261a047f7402789ea009c24786132db65da42bf465f8ac61a42309c68b0d2e184c32f8df491475d8c571833118891a467f79313110518c63248e3c8c5f09ccbcd427584ea02b229dc1cb1682141c02c43edaeea0a1a1d1c2f11bbe0be209dc61902750a4e098833c84eb022413a862e8277009429d8d4f027659a44708a4d065a0cac332978f07460fb4393413b8a76353c4708db10c1e009409d83e50792545c4a286a30c6211b42758219115e08b41a388a329b2466464b829308461a42457c6492a5622ba45ec24704a63c8209dc53b1a9e238409d83ee8d2336c431886a3016a0d1c4518b0528ca4fb2318c32b0662546209dc6310c1e18544a284eb2cce018c9c28649120622bc945826f04da04ec01282231b5d18c630a80250446199437495171b4a53d4bc786492a5622bc137813b0092550c6b3453b8c622934307869107ca251429d84ea8d2318c45268025044625144da83ef07ae220c7f785352626160429189f509e918e62ed8639078918c62758d4f128a1a441f786312cce49bc031813b0c9222ba348c60f004a0f9445e86910a761a8c0cb915d1ebe0ac4036805727f114eea8b853a917b0094116822b29b2)))) (q (q (ReplayFast.packedGroup 6 0x2aaa0bad09302e917262e486949a53003c6944cf593de33d25ced093173909f6849827c9bfb084c6fe451b8e3214fc28d4ddf82f21cbcbcd4d6d884654ea484c6bb30ed20e62ac94831072225c130930312120a02501c56706e2280a5c0cefb1bbe09247e041459ada11ac0a24b5f970211ac22f8b5e9c8f07940f381e91425391606289fe9c87212cb15466b81d61f743354e3f8d7e185c3884d3d806200dc78449179a7a245c78890370492413269ed0831a7a40da71dd54f1c3a532c9dd4d7f83b238749894d3d8496413248bd08507d641b42139076816f108c917405f843202dc340805b00be2c2a0bbc011011205da18bc1d7062e34f239cc9170e7235fa58cc555163138e6340942e92db005c4b64e37a83e524ca154dfb82ce53e26e4c0c51c0136b625e84b5208d36266d8846b0fe535160aa84b296bb156c5ae4d018ac22d72371cd891a010b2616486e29a330fec64793011a59345e4038a9091d752ec47545f18cfa17c2682c6bd0f4a397a5bec6bd1a2d2c3eaa6832d033512ae26384aa9377179ca3548db8a46519a3bcc15511b504a695081288eb31d64c4f473f8e360d7c7694591815216422fbc4f509bf424c4fa805488bb0024661445193fa5072202c39926a217a436487a687330e2414383890eae067cc348af725b60024849940f29160bdcbc680a3015636b21c0d577090e3722052c405074900261c4935100120e6422880ab014a028c0cf8af30d7a04c42f2861b0bf24e7c3b594ab05ca0bac1c089bb08ba4bd439f445da12627f422e88f504fd002605286bd07120e642289351014a00242f290930ed61f14b76861b273e1c142fb85f90712137c58792f489bf02ac1c49093014655dca0796b10ef2346426f8eb68ef302a40e481fb0542237c3bf4009812e1de40cf800895ef1dcc0c6473f91c20cec44140a5814a0e2413f40a5a6a20e243ab819f25b661a405484510732503ca339343014a228c9458af70e7d228e8498dfa814b4d449a183890eae067c0c892db30d2028c05484510732237c45180a516f9228e9a1876b1ba25b8cbc6938d11463414b4d833a93931d2c3a486bd081e186a4dcd09313922fda228c38908a226e2382c74b0e92144c38249b98bce4d443d3c0ab27750e6600b8399004d1d561378d4487331864b53833b0712424c4dc87a70c32183c30a8e370c865a9c1cc81e10eaa15d4a0786e9149938de1c490932e7e17321ccc3990675038e0f980e2966f5a7459b4e35a5c20a0a4f8c1d102d227c2715cd91152d384611795108d1f38443474e238aee30d2045c025011523e684e88f9220d2f765ee92f8938335f476f89c09c370fec6474e198a725f2a70bc7930c6e6242709c3370cc91a3e1eb868f297a116a54fc63d08c22a7a436d3a7108a1f6c436965701d138461eb8afb8eea2bea705c01701ed380600b80fa944f289c1fb4dff804a39ba6fdc9c916f920ce419948895e71dd471b49e986fe2bca0d5c5690355034e2b1848313d216843bd96a080a7014c0694df7a2a23cf4128909c909f07444274df1a04a37a682482511e01377e7da8eed04a23f7a0c2c1e70309375e0128dd595760aa4b3a4dcd9fc610d48be4db7898a0c6a6dac4910afd36ce10094409b5f48f420d922a9b5736ac8654dad9cba29326d5d125046e3daa2fec5fd25ed369e3b893fe9b4b10548c54d9b89924eea4fbc98f07be5d2a39cc73913ee46aa6bfd1a30e6e46924cac99528cd35e62ec85d1235135de31097f08bc7178c64f4d719b4e15e26b7c7750efa1d425eecbdd1e6535b6635845f193d359ea33827e9aab1c943d487509a3f3eec124834c9a0733745fe83e295cb43ac86e434d9caa340a08fd86f023d074e5868ae4820f041ca9c408f811e074c315834c8bc759dc62044c38bc64c8a0eec4c303b93476108806300551e163c28e14990711846304b81ae9e2e023e0cca107c51de63bc94f089bb15f426e45df8bbe1f025bfcb431aa924fe71385572fc5000e310800290bb101468e4485880a12140f68a60909f075c08f89fc8d2f079434b46ab84e609fa2c6c1090b1913b69848f00890b101468e8ae8884b10948bd43bfa37e359a169ca350afa124a045c08b05ba0b9c6b640c19c763e12045c0c1044619cc30a82d31be2139400b833b07de0e641df83832ebe028c0cc819101560bdc6f285d701150efe33982230c2a0b4c6f8833b034a005c06089b5077e09ec04382f7301a02b449f8b6d2c6219d43d9885d1d450efe1cc8673002e0fbc30a9543128a13941438049090a378c1df44858b4616a40e38e2a877f138c2728223040a35dc6ea84ed0d56320a060c223136a0a0413f8383018104ee6fd92d71e3a08cc79740c1802e0fbc33986150c1e550c2718d830d020304242848307ae04ea060c67309ca384c68f929d316e2dfc3d9860f0c2a03042be884f077d35b61438d470f5a0bda169d0e105a52c365868f829a073e147bd84231de531ce6399174890f00842438e5c998b14fc66246778cee340a5c2c555170934760fa8d1c8a63170c2984d678f06337418d814b1a3d35762368ad28fc31f8451a84929a2b583c5514c73897a41125cdcd15308522f62c285890b1631ca393c7270cdb22f45cd42559aba09543364d5da32e42a4127915c9ab70a9c5d54d559c8e3e7a6a8c7910e792e1629e8c5696f7) (q (ReplayFast.packedGroup 6 0xbbc1e08bc506c253bc59649e5873a10043d18797177e2f1417783c18d7a0f024b8c359073a03cc51e8ab903da10041d292c90f2e2efc5e282ef0e4a2fda371c3f50963599c5d64401896210045d044b1978603cc51e8cb5177e2ae4258850517761a3c2318bae896303cc51e8bc30f3a12c41ce8df5196a2efc55c806d0daa1b8a49bc0f308da28f2371c505175e1a3c5dd44b188022e845e1832f157110ee18e8d9c88034c9c6b5430186ee0be2177cba1172e60dc1ae940f178903ce06280f3177e0314177981717850bbe18080c515720cac0f7839d004a381c5e085051776536c3478bc5153e2eba079c301073a00940628e0715720cac5e0843b108a4b340f780f3044328045e240f3818a32d40628ab900f6051c68840c586020e7403d82210dc613e41018f372fa20e1406280171f7a080407987a9103212c4200817b1336045417782f70d8e1af43ffcdfd06751b8e1ce84f9070a031400b8fbd1a0a09b41378203004a0a1c05387ff06761b8c52685c9155637f4363980c8fff603c3638bca84430c0406280171f7a1d9c11080250ffe2c0c5b58ca7065602e446092c102891ffe593830105661ffc5838aa706c224da3ffc30105660cac23592a684431ffc1ce8025193e2c044f282b306561604593916b06d608823ffc1f703de2c02110c7a12eb6211441f92cd11620bf45b48ca30442306233bc7930ffd0c0603d83011a522dc45d098171a424b040a38c31004a310c31e8c47002e2b8c62081f10cee23ac4f189712c8616045a1430195c634d4180850d256e2efa69acba10dda1d9cb344d29988a0c045e1496d827e077a214c96d085210d489d496d9f9a109c7e4471392da1c4a2c8c96d0b211c164b68704939325b44e4475992da1d62258c96d09610c664b68318804725b40114cf992da35d2585c96d16150eb64b683ac81c325b4070417b92da05ea5e3c96d178d04564b68114828f25b40a34b1792da2c5a025c96d009526764b6899c8ebf25b43af4ceb92da33e227dc96d09f503c64b680f0880325b42004c9d92da358a4b5c96d19d50ca64b683288b1f25b42c7457b92da15ea289c96d0a2524d64b68934881f25b4207438792da0e1a15fc96d057d09de4b68276848b25b4122424192da09020f0c96d03c1077e4b681de90db54a42419838809b25b40c78d35032a01322dfd1f90b3f47d420a91fe8b2725b4308859e8a8f25b414c8592842725b410985be853f0a7cab88547193a156464c42b783e60adc31e80b510da25aa010c011004134661b88cb29a2b1ad456cc6c70b9906b63618d58826707f42b8939302662b640d64bff85265d7a010c02117fd32ce135827e8ecf08046e440b98ab202e2243c4871b6a13d21c9c143072505fe1b582871a8e1aac2e686b7059a0db4a2982f6825340cc787403582fe04a401a4283850636343b34c97897612f448b4bad802e3c923a9c6472a821d4a5c6c0171e0a40fc12490289703248ca084b7786e63552475cc470c6e310a32aca7f0c6e29ea103c54b040d0d3e135834f03a223aa2f9c26b04e619521e9cd472f4e0a1a107cf3f22ba45948a1910922ce45648ad910d041e19fc2f985d907a52c168588415214d280e15780b3160924f627f8cbc920b391cbd28d148fdf1fbc27f850b16ed0de63a4874b06f11a962fd86a48e27103c389484d93fa115a414c3a70c0911fe3f192d4807300e4263847e8d53040c25e893c8c3f0ad468c45df8e6e61222dec5bd2cda0aa4b3045bd8a1a2c722cbcbad054e299a273c1e91b8111fe2ef962a888f055448843d38886187c1e9440d9a7a40bc0178f20850b22cc9858829258d068619a8446816f1b5c64b894680073f0403190110856406400190170127241426493bb0022004c6594003a02210ac80c8003203e31f40208b808007000c72a8fb08007000c800804725024044215901909ae4f64031890501263f9480b85af203e129405b8e0507ea2e347e582fb26f9000e808842b2032018c940901f008e135c9ec8905202e024c00181a11fca042c33e85b107ce3bec01884a504b211fc28a8cd9081909662ee95bc80073f942ee8ff30e6e000c7e78e7d252655041f38efb0d5256b499c40038bba000a049c5b7203e4044215901900c604441708ff30e6e0964142809328ce00ac00e94d90eea194c6b7974509ce1a3c50197e489cf2a846b8801710990a16170828484b34a4c14240b789ce13a480b84d126e616cca354063816e34a420d8063082a484a031cd29082a392c3c092451bce177403184d7099241cc6e1923a80c734a420a8e4b0f0249146f392590b5e165c8398037002e3e541fa8155046e44e403182590b7a38b417d8e568b2f5ff42cb80171f29165e03382370b2e44e272ac5dd1b85393601898d69c9734a420f8415247d3926081867f2bb137ee3de887707a20fec23c4de79a52105487b46a9894a1aa2694cd29245d350640695229a7f2024453880b006e19f46a085f09a671dc46e989a49a53105400b8f8d231a092487740b7816e10bc6f340b7816e40420bac36b02e917262e085c890bb37249ea471d8e3a37ea243c013090d007600e8d288d2f1ecc94e4485890a165442e41eb83d61a5a08cc1191a6534be1e1877e99af08bc2dd82110b5e335c11442d5a5920b525fcc2151a5d2aae69f8bf88b0708442c14695a126) (ReplayFast.packedGroup 6 0x15b40878009071223341119343050e351c055819f0322017402585af0b7216ec4e788df19f6069c4948de505be1b9408f404b82b60e241438191033e02ac13f8d4707321d2446682232686012c6f28b0b065209bc12c894286530e249a188cd021e002460988de8097012c2a2425981b62b6202ec15b07120a1c0cc80ab04fe351c1cc88cd06f2017c02e822c82b700241c48af30ce2043c1cc88cd2686503c35a86bd0d8e1b241758b1302b627fc5b2415b87120e6413f800915e619c408788cd2686503c35e97810d8e1af435a87fe821f0e241cc934308ba043c13f960128ce2bcc3918ce512d61b1c16f8e7d0ffe23d208bc117233210948d14117822e45d42159176822f109c686410f880a1dfa05dc6bd0731027e9f780c880bb0a5c194402d860e38c2003c5e50a261732000c957005a25840038001097a0554222402d92ae11ec12c895e800300044a48963000e149c08b85e9008a0f9c4b098bd30ea2532003c02d0922149c08b8007005a010c269805d0176043c293811709a61a2c9b9809f0446010c05d97fd2e62168402687732aed043e293811709a61a2c9b98001011215ec27797fd1d26106474240bb83fa5cc202ec527022e134c3459373013e088c089804300ba02ec0ca82ed021e00acbce8526821f1a04293405d8a4e045c269868b26e6027c11181132b46010c000808313fa00ac45e805d096a5ff474940bb8a4e045c269868b26e6027c02180bb010a063c05640bb8a4e045c269868b26e6027c111804303be35844c7409f8226010cb98810f031e065404f89a5029a077a003c02d0176045c1e7815b000d02ee05d895f12c211ee00083e912910f3e4ab803b079e2532222c5890b0a57546a943cf8b12161425185110b0e1624440888510ee21446e384788177005c05d42598496259205dc1170176343c2518cf31aa6212c43b848105ca33f205dc5d50b12161401980bb078a2144442851102b6094408b82eb1b2902ee251894c800f0bac4ac400192a6005c0038001022e258c4a689610bb6106c345893712a21ef44259533086200b46ab895c800f149c0228117000213044a64001800202ec24f84a7088a001a05dc00112c60f3c222887910b200b412c896107d602ec4af4445800212421e7c0011dc612041e7802d022e136c1728e2e879f045c00382e5250238ba003c527022e33246b440018b16161c2c484a3000211ec23c8005000d00062c5858910f221ec42c8851079e0f442d28000800f001c2d3844507a1034e06987730b59149e4aa8527086a254a2d6c77110d9149e248895512c6149c4aa895d086e254a293c117005a31f40208961317a253404989510846254a248c1172502258a240c6850216120212cc5890b0a05542d68936827b009407982890bc5045e4a58117097e00b451e8955022e04f44a584a52ffa253208bc13d147a25544a5825912c6045c4a698c910fe203424884d7005a548c4ab4491b19221e442c92590bce255c4af80bb153d045e09e8a3d12aa09644b180450b16161c2c48585012613246cd85b7022e31a464c8c910922114208bc25912c604f451e8955008a366c2f3895f0992252c2c58589022e31944388db8822f1324955868f07624db43d88527022e080449a4259827a252c4a98a3d12aa09644ab421790aa203410b425984b2253420d89510a46054c2e093832b4a00b212cc03b04b2632209ec95312ba04f42188962827b25744f2894b027a00b4553858b0b1216141f583e512c225240aa98be827b28f44aa895d13ca254c4a587350bb22aac268894d027a6322555d2590bce2a9e4af89571c1a2a7e128894907ce258251ec953147a10dc4ae4a3d9296254c51e843512c528f651e894d0126108c4a84a3d894a632443f880d2562255a45ec58b0b0a22f42418c6893cb12dc4a549c58bc234fa4b8c2b1054e2e9a49bc58b0b1236f23d8c49526da159c6c146d7802e0c7439346cf804a2fa4012832b063e2b32350cf671ebe10bc777452da17610d48634401987e2e321d8cd2509290d9e0b6836703510d8e3be86a12509049e01b812711950bbe48b84a7233d031670386d705120312110c4010442206c6fa422184422ae4177832b17410bbe110831d16ea10043d88221063a4f6c5e2831d157210045968325171e0d8c5cb83b1177e24ac1bb82b90a5908860798a3d05de2efc236822117421b3c596893726862f1249bc2ef177e08845d080f3147a2ae40f684010f2a15542cc889911361fa43ec806d24fa140c99980eb012e2eec5d781bd19da05741be812100a91b3e1778bbf04422e84200817d0aae0ce41e0858122c10f0619c8b7485df08849938ba08443100417780f3147a2ae40f68221073e20fc4588845078238643678b2d01e6281c51e46cf88021ebc0fe940f2a8e168c5e28bbd13d62f021e0c40101e628f42378463178220145d742ef95722efc6888ab901e628f45df81ed0442100403d86dd126e0f045d78ced07ae075c9b58bc105de2f143d289c52fea078430386ce87831e8c0798a3d157202d415d42ef81e62ec451e422184422efc200839d05de1ebc1ac807b1d424a5459681c506c22de4a768bc514122df2110c3c1178225c442292cd01e628f455c81ed08024cf429c985f04410f0655c840101e628f44f283c1177e20145d780b508ce0aea1e0c39d0802))) (q (ReplayFast.packedGroup 6 0xfac0d68273014205fca74802500f6087c5f9806b04ea05c4b3a427587d6179c30887010e1258444ce875f0e8e0b4a035c07b010a0fac0d68025043e2fcc13980a102fe53a424f85e7051209d43768611066a1c04384899d0ebe1d1c2be8a3509c2124cae1989f05ee006c13d849d0cf601ac7d18f8b1e1a3cec44f8f2280d7055403589172b5e40c210fc08507d606b4050817f29d201ec2f3821f04ea18443808709133a1d7c3a3857d146a303213ac0250f8a4e7c722421f810a0fac13980250bce087c9cf8dd725f1087e04283eb035a02840bf94e9004a01ec2f3861110361c043849611133a1d7c97c8747127e15f410f41ad810a02840bf83eb29d2009403d80450bce55e413a9817035a23545b98ccd05ae0a6c002831522ba111c7af431597e6359437f429ba7b21344298829a85af55e414541ad810a55e413a981700f606b4145cdff0dad06b613a81ad06ea0214c0b817f07d653a42f3828b27b213442998513053728d4861916104923d8a145c3eb05f209ec1ea84ea84eb02141f580250bce2f2a139c08507d65c0c01283e50bce4e3cbf7861a82ff02a404240a3ae62028a042c5e7010a4962051c49905ed02160bf8619014602141f5804504e6351c05687ad2d4e602c5ee4273810a351c3d682f8843f3e4c89b823721e905fe05183eb02fe1c0c5ee417f843e0fac0518139010a0bdc11185e70c220be40bf833524fe13840cc81910eb22f7210fc08502ef0114bba40a3810a01ec0228177010a088c03d83eb07ca01142f386190c1e305410f81972d8e27444cc85cd118a545c1118b0f067609cc05189452aed09ce2be8a3504ea16147b1872d1311087e04b93272f0a13cc28887b32572087c145829b0a0a282c5068a23142609cc50d429b945a2a2452e8a8114f225ea145ca9b148e29945198a8f04e70a944bd421f88c60a2c10f8aa515fa2b841398af4851731e46198b5918e209ce6c3897a843f14146468c3b176e0ca45b0851718fd083e640815082ef0764aa7977482a3171c57c8463143d02162f39259070634c41bb827b04460fac1f280450bce360c3408177053602149ec82e705c2134410f820f0ee61fec2cd8150841f13c40a892511c4a238446f820e843f131418a4177b13e50bc71e863119ea5b3cb76408587060ddc13d838500f60fac04282db09d502166c18045053602b40428d310446179c17a8177038e36dc10f88df0c32106210fc5e70446071c6db83eb07ca4be4582821f04e615f40ec860f0e8d087e24f859506761bb4be58d9b0516087c5f6428b896a40ea10fc985130600c478041779b06011414d80ad010a01dc340849f1a62088c1f583e50bce0b5c6cd817711be4be41dc81d9160a13cc0978d9711f22fb463a8a730a0a13b433f803711b24b9c0818e4922264674319821e82ef183c0bb828a85af0fac2ce8bdd04e7088c1f585e703b2183c3f0407b84e601ec11183e5008a0e0c6988d83109909ce03d85e707ca55042208d4704fe085413982d7069611544c5861a86974f5c6988e7d06961be4c4e87ad2de615ac1b3833a85af0f9410a82232a8201142f387290c22282416b836d1a622732220c04505f20bc45fc93d701121eb210ad5410ba501ee1f28e650bea179c01283eb2a825d4c49093d70f06557c30d877527fe4f5c24f8783004a1bb43878339066a5844220821500f6424c41082e70ff223e410d8bed207226148434441a7ae1df43c180891366122434c82cf05b60b346f7827e871f0e441c6838f17bd10260fa866a85ff02cc07593f5293d03fe1b082fe800b415c2d284090882163c7d585890b164144002905507ca414c1f58f03009e179c9eb849f008a14e43c088e9122e13a433e83d110b621ec74a847908fa413c28a80ff042a4b843128c088813163c7d585890b164144002905507ca414c1f58f03009e179c9eb849f0112011497a840920be171428a89d10b4a14e43c085630ad623a448b8d3109d219f42ec802508f221e443b8859117e0f446f584612ce9169682f842b20b516862e78c6e800b162c82885890bce163c7d5841307d6496482d88e91e060f9424f878120a6245c027844309d219f41e88dfb10b6200c43d847d000a224c81345898b1240f22c7c42f20bd162e213905e8043008473845898b12005c781458984ae41721b3c1fb06cd161e10d88ed0ed20c12094cd4f0251090602182411a3916162be8a35236e333c8fc457b804a088c35b86cb133115d618e856d802e009a293c7490e960782134cb912b7209a2289c7a50d7624643a745118ac63892277c6471189121e6b980f72e061dcc243899a89a708645d644c192e223ba25acf3d229a2fc48a34491802e3d3a18cccd7175905461118adf02a2081418c448186d60b3417b447b844a2dca222cdad09724102212c97928de0cea20ccd9f04fd0f3e0f089d3178d055e0ab8c2e873310c421390f4871300c4bf64049815601221bccf990e6a3e5a19ec04302220cf4bf243298562356a11ec249047a408a188ccb311bd0b4610a8d4704fe029c1688278845f0c44301822f04b3006c2c741c3804a088c4cc41a798f6004c714415b851201ec4cf4057a7f2015c281850d189d0006000959a823f00040e1410f8002200202ec6b50d8e26ca025c04b1b32428a025c03b006e4102004c45d0732056c3a4874b0aea) (q (ReplayFast.packedGroup 6 0x2304329988a8b6f02cc42f45ad86562c0a29dc81b0189145e8128251209112265bf8a6e86f358ec6fb42298dd213da04cc3791f25016e719822900b60262212c425175911166d6844522ed0d3e05a863d08110d1e3268d590ca206ea14fc56b091109ce28b9488848314e41ac940a845b1b6434c41dd98460a020bfd6670ea504f60038d47050e009411189450c320b7c06d833b027a02ac4c996672a2e065c1a38030827b005c01281770d0250bc66e8a2681b70a1c11688c4815b0b9c0568286800f438400386491b1e338c0128223050e09fc13780f9027a013406d413d804a0a1c0bb8025044609fc13780f91a8e0a1c00b860f21c2001c32483ef027a02dc139931916360814120413d8c92363c67180db8676602c5644007804a088c13f826f01f21a2c14385a70c92005c2f28d8f05d61adc06d80070f4e2c4c672929b25c24a2c34383ee800f169c67186491b1e0b7c01282230c1e001c3da828704fe0bac06d826f01f21adc3458771069e04f40ee829f02fe045a0eec53b22d504f62d38ce30c92363c16f80250446183c00387b5050e09fc17580db04de03e435b868b0ee2005c1a7813d03ba14ec8fc91ff084e47ac69885be83bb169caab413d96822e342d6829f027a05fc0ee45ada1a609247b940db804a088c13780f90d6e160405580db1615001e74c80068b4f009411189b48b4b0134295459f804a2bac2308ae08b1f253c41b458b8d922d9a2c4c6dd2ded1616aab87e68a67079c04e83e8882324544bb91f7082247b2160c32d0c160b041d2876918d914c60fd816f0d1201340d44517acfa50921c3c46f00610676bed825704963c9a0cac76b1455063e46b94668263227428b40ad809a010c05682e71a8d013609c813105d60674849818f032a358402683870a5f0fbc03583f48a2f3be44898fa08a2709fc0ce82808a2307dc0fa8a64827b04f480e445b86d6116a117c773045d0f662388a02856f118415b414d8f3226aa032c14d00c9073e36d871282d7073c0b543898b5e0f62139c6e10b9108863d08272834f133c0d3403b80760e2200ec01b003903ce079822089e7055411e44f1893e2cda276c0451c7513860178d448873003c4fb439d88da10e216ac39d05a913162f2870482d705ac4f8423d847a4c22040ce3f01010f662dd83d889731f7c53c44b593de24a2251c0171b6512862aa975486971e54bc443158f021afc1a583f68293005c06394190292053418a448987065eb223cc5632f95116e0b682c5159d0dbe1c29765284e259c373836e88ab0f5c20944478d7a0e14451823a8883056c8df4413936639921f4c6370ced0c36144942e85af07cc0f68aea84d326fc134893911a624045f341598c4e18ac15f40b7808600fc023891e807f010c14382ed061a00fcb17800f09d650bc1dc80150022102c02180f7050e39d4140976905c209bc95680b701f20b5cb6840b7818a1a0c05b86df24a2056205bce69016e0cc486482491ed10c36021852a852f0c3414b81de87731f54b1740f98c1e03e21dad75304462132121d64b0c96193c0dd418d84861e9435e838503190d2e35789b3048909d624f8c7b114908b63ba9776841316ec2d9822d1b15049e2188f508133599c2ff845a806b05dc1434031802e2aa413a83eb0e4e09d401a919b006241141f590a91e921034104815507ca46041da804f05be452c8cc81030bba232c09392bb1006202c3dd87e50132396c7ec84b90f02465213ac017006241147a4815518e645d401a919b21521bc48a582df0e1500d60189045215212fc01a91751aa6350442a4035806a09d41f5825484eb1c9c01ac34b22960b6c8b482750062411485484bf0d360554128919700d600d47ec434ba15200c4822810306961f8c4049522869700c482292d504e900c60188217802e2aa2018c217232600c425184a1077245d2018c217232642a4018915d0696466c33e85e10dee39343538f49118e0fac4298d5322e90d2e854803122ba085c8c982e52296104c8ba834b230209341f48f48882700c48ae844121510ee61c591948063104c85482eb2336085c8c9867d002e3d2401892d1233100c685485e1006218744644217a152085c8ae919907724654218917508830fac1268f48842f0ee485482eb2336110400b8f49006246548cc84b7042e45d2220c4d113750ee61dc838b1735085e10b8d5288270b9c8b443b9a50245d43e48d2e86db33fc413434b9d2a4f9c6a943138cce1f7441b40398cfa00e206dc1d11286036c41641a18342052c189831593365942184ca1716062b8cae88af085af19e42b642d382b64a1a168c6c30b3a132c95293270676167426592a5264e0b44069868f11c21a42168c4d50b390a6e00b83f681a7158c0694275802e3d22139c79d0f2e3342108c4bf0f95000e2178002835b10ac209918e82ff14bcb0c8d3082e343ec81790f9219e223c87941159542195431b89dc810b0be417b811506120b6203dc0a7301d01ae2f39259010a009403d83eb07ca5c0c03582110ec2605cbf79819309e2f72035c085014205fc1f5970329d2009403d83e5008a179c0d6817100d64f6409a84d108160b9c16e89a50a62170cba592cb0e06144c5ce8a35181a087e11c859e82e30facb8180250bce4c9cc0b93ff04024bec19d876b0c364e7c3b98d7317fa34e4168406b810a) (ReplayFast.packedGroup 6 0x1cc2ed839925c25ff428a82dd21e603b407790b502163ff41e244cb802e1c9a256c3c3042d125627180c488ff08d4062437386e62432204c00916a50fc6a7a8316824f3d340938f4287bb00cc1e243518c6e318a18bc3512b0615420cec19d2b1109562fd856d0c35085e1c48099042e0b9c12a42178712085c12a807300d60a1a169d7cb1c4a1c0a12ac03104aa0fac33642598dfa1ac42a3831705a5036618382591c5902661ee83890062005c554872717ba01cc1f880d904923c247cc9523097e200c40489c501fa229c7c8809919c61fc400382db1eaa357cb1d40999f321c0c06286ed0992026425643f1a1c2206c38140d995521c9c206902f1e420f94873804f1e42055403990fb006201ac06c878900de42d43e6810308fd0f761c483dd07db005c19fc03104922aa43938bdd1e1201cc42b8f9905f60c1ca91833f1ea90f7681783dd21ee0fac3938bdd1e421034039885721f60bec183815525ce42d21eec607042d0e8e162833a80fb01f47fb4395802e0fba1c4c03121ba005c1248f7c86af01cc1fb425d88c6530a107cc97205612fc871420984120a1c14082e925be08d446d825c841308241438e752ebe5da414082e92526265406286970b02064a104c0171a3d00ee01d88ca832b2f84510418f8a5a3eda0b5c9230bf904f65b7818e824713fc2858a86821318fc0598471081103d621391ea80e704f4364813d01ea01cc2bd88c481eb01cc09e86b705d605ac16f82e921261c1c2f28607002e4e7c2f6876b0bf2065410483c9099e0f7409180f50212213c1c440f583fe104c6c280f4824701cc0b587070bda04f410484cf07ba0f240ca85f90bca4e7c00b86b705d60b7c17490930c0e0d5c1078109acea076435192f1056a042431b87ed16f610dc091420f83fe0fc2104c7070bca005c16141958e0e16b20b5c3a300e504f603982e90e0e179409e8de11b52186cb558394827b01cc2f2813d2a4a5aac4e4413d80e61c1c17483950ed6190c4624073827a1ad40b5813d00e61c1c17490930bca24ec9cf819513b6536c3d492950b36071c0e4874909ea27fc0f08e5300ba083c0184195827a0ba449d87730ef633e20b5c2e90d161c1c039813d02d6179416f893b273e337419d416b949a206424a413d80e6179438395cb1b521b3416f82e9212605ac09e80250676276c14387f10b461a040e38208827b179438380731bc2186a039c70705be0cec00b82e92126179409e80732e06065209ec707067616dc1f686b705d2424c2f2860f0af603e49c3862b128a0b7c174831b03c2075c3d9936702790fb635b82e921261c1c2f285fb273e0c3c9c385cd0af62b5c31581e10f6604f2039c2df0b6e1794383939f093e005c174909311ea0cec2f696ed032a17e46c788df07da0f2444484cb167a1efc11b80728b6f0ba413f43ed85d205ac1f64395a126179452687870b6e345435a83948b6f179436695cb0f8a26a427a43958bf217d41ca8eb682d705acbaf45ad8bca005c3e289c905861354366416b85d60b7c17487070bca16dc00b861b058601143c0816b0b5916de174909305be1c1ca77949d1a8e251400380ab027a0cec6f2817f063516b684989c320f6065419d459d854e28a22a2c8df00610fc6700970329d21e321d1c2e92699051e9338f9681eb4bd407a4109acea18dc65e8b110a1a32da05ecf5f1ece1a8421584271ec61e047ad405f870a04243ab805f0b6217ec143827f1a8e005c6e882f105ee5ff4479934125f602f439185690a8a276a05ed7fd28ce02f4297410995ee017c2d985b12c720e8c143827f1a8e37441128147016e268202fd7d110ae04241f897d1285e0dcc143805f0ead14ee36f885681833e2449680c0828f0e14c0640e386e652a2038cb03028e01c407193271885051eb2f859d193e14ec0a38b6b00e229ec23685570b5a310ca0592a706c20c740c68ca68b5b051c5b5859d193e155c0388a7b013a14ec19c8b0324fa1e545ba8ca68b3b01c458180e32e16310a273c557073d051e5818071028e038c6214487816653321cfc1f50f85051ec498835194a1edc6704071919a01c418e85ad2af2310a038c07118864adc0388c4316e2597a038c14719262304581981700e1051e243839f193e2c0c43a81470a1a3292243c39f193e2dac43a8ca7017205240a2439f802e21d410083e127fe536c24340e394f60ac419580e316d60e7c64f846d15a6139a1cfc0e316d629ec19582b103e6503c6538797074a21143ed883b0b6e31ac1cf81b9016603cca078ca703fa38742ce928b193614e41fc9422873f0cac53d82b103e6038c5b5940f194e1e5c1d288450fb601b41cf8c2481c729ec04e80e289cf0024653439f94f60e7c2db84e718d516de15881f300da118c99944e786560ac40f98b6b281e329c3cb83a510821fa40fe809700da21d42db8c9b09ce0d641ae8c1b278e05b44838121026e27f44b688b88b6f0e0ca6f44e783e61e5c1d288451076152438c954b085e108ca098974873f027453d40e3865629ec15881f30b72038c3ec884329120e7c2738ca706b6329460d86bd16ed038e53d82b103e616dc079806d01c602d46359541015e16e443a868f07120f6c6498505194a5f2c29c812f038e16ec60d835b138e3b2a2ddc9731c2116e6036832b0562327c3d18c25016602d40798c6b2cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x2d845a2868f19820ae41628b38834f1fbc285868f16ad068600b82ad1b664bec595415782ae00cc00b84611b662d8a0abc157034e128c61e415782ae005c01984611b662bf20abd817002a055c1ad81a10afe07741d18cc083bb00cc00b84611b66305a0d0d3ff0ee6005c07b9817212600cc2518461191a029c05083810a0a31e20abc015002e03dc04b81e90a720c74bad977b077d05261fc851a820f17ec42e407ba2ae428c1268f42803b031c00b92ca802b55e400b80f702920054949807b003a029c122802500662fcc44181dd103a055c0354015848a0524012803317e601ec00e8e0b0152068400a81070a1605140ab806b03bb0914012803317e602a400a81070a1605140ab801707ea309c215841514ae20bc70f86871759055e019801709b61e04002815502ae10ac7b14015859259749ac80150e2106860508245006600944418e6b170235920a4c01701ee007403d81a103ba0f5c4908cb90f060f5c00b81490a5e557c4f341dd803a01ec0d08245004a0a2c52683172cea26341e38637075e0f940ee806a875f091401296750066005c93498148517330c012801d00f606840198761051611ac23e428b804a06846a182450a6a220c2be87b9078a103c019828b140a08e47358e8b2fc609ec48195408517103c44180a1048a00943e286eb03c2248c1ff41a183420a2c70582c9002e0fbc93781ce8593230c361806a85174dec12280171a8616142c08e148343005c49282c908aa068203dc01700f6131414583af124a0b240d0c1a108262b5c226966725a6546c053847a875f09141d7441388261c34732428b848a0a2a262c245006637fc1d78455924a0b2430b8611002e068456b938708aa181420942c985925b440e38dc8875f00cc1d7846b0d9d077635b8412803b00740c6807b848a00cc0128d88803b06341c28f3700f61b2457b81dd006611ac2309093048a005c07b80a701420e04262801d08160be2262c033004a2fcc3a0810688fb091401980252cea05245f9850d020d07761c2807b0d922bdc849818d048a005c01280f7014e02841c0967480f7063412280252cbe0e1479b807b0d8e07744418535212609fc735862d098a196a0eec0172e4d01ee1c2845d03ba0e1422e807b1fdd0ffebf18e6a848b073c100801729d23724b3383ad033d073e00b84ea837f1db4592893d1951069e01980251905065608d8071056e57c45784123837e048c0ca8a16802b1b0c23e85810f5e4a540e285e90d864eec00a800f048a32fc4b5847d0b0215fc3d78d1b138235f40e781a70c020ffc29b447d848a25ac2f486c327760104be585850f090fb64b585270a4a15fa1dfc3bf1e3509661f685fb04b10fb629d86a487a31e0403543bf87da3ddc7b783bf1eee0f447b7842b082a3dcc7b6838b01261e045c68f711caa3de21f6cf771ed6109c7b743d195fe3d021dfc42f1de10cfe16d867525720efa139c1e912f609cc1b0842328d9077669b82f8833f005c1fa417fad965fda027c04f21ad01be12b8da0809f013c0b880171e36095c850404f802e3c6c2f383e5219a433c027817f21a6067c46193d90f02127c2648b8d21b24344017815517e219f408284e908fa21fc43c87cf10b201bc23383d0833f433c2178fb882ff10ac8674171802e435457f916c80fb35fc698407583ea533c999402385b23b5a006c00d00ea00f4011817e801b008c0068673004a550c4a282870e4e2f740038e38804705c4011857500fa067c02691d082e319cc265800d02fa19cc17c9543128a09fc00383ed042e60d41e1931d00fa003487a817111b62b92003c5a9000d05fe00680252ee901f610b843121f2085c218807c80470a1c006c00d004601f410b8431002e303203ec0310492005c7cb4023842e00341cc90f8801b01f400b800d004a008c784821711fe24b2011c023049200c203ec17f0047085c1e181dd004601f20eec00d205e085c01288ff21d5003600b800c82ff05fc10b400d801a3e5c018824921f10036090867303ba09ec0d180312a862514006872700e6085c19f8249078651fc2d48de3018113d6339840d80e601aa006d09b041a1884339800d00e6009a006c121081a19cc32b90fb097e0034214838915ca009c31c852301161c52214c4c91185003687d8f21004a0484206867321e6041421481f907ca01dc00690e6885343cc87d85d91e420554b7a838883bb125421a82168327529caa2857c82ff19cc1e1807525b205fc11b842882ff008c0bf81dc80eb19cc03a83eb0712132c0c084bb121501d633983eb00e9008e256947f0ce6132c3249543128a064c2d482870ada022c6c781dd01a2008a265c0730ad9125624a90151f7e5f7c10b4495802e3bdc7df8067049a348c0398fea84bb027412e41d58e3607521e2c5290af9083e0398bac828f295438e8a8c821b3fd4086410b802e083c08582492bad042e64b8f87097e3c1a077c20f0466575a019c01700663c8470580310066028400b80250216085c3939695125a03bc0a3410b802e00cc7c8810b042e233c7cc410b8062005c39380732d2903be58b962881db4b7c24a4033802e1c9c0198025095a0e24705801700620924b4a902f15ca43e458b807307324b8487d81530a2a12ac879884b10ee08c2019c4ad071200cc7058017099600c41248389004a5a5457290f9162e) (q (ReplayFast.packedGroup 6 0x944e040a5802a0292029c01500a5121600a848483d700540f545cd802a26222e4c0152f01025601280948103009404045c7802a29a225cc0150971171600a8d08832f00540cb45c3802a29ca0afc01502bd072e00a81ca8b7f009460445bb802a5e9a2dcc015154116de01287868817009420545af802a2b2a2d6c0150cbd16a600a88f08b3f00546c0458d802a5532091c0150245076600a81d88af7005440340f1804a03c22bac0151bb115460128e5c833700540cd453b802a399a29bc0251bc914d600a86a28a63009439441cd802a0732297c02511f514b60128a088a5300944fa4527802a23fa292c0251231145600a94528a1f00546c844f9802a39a2274c0151be9137600a8682837700940dd44db802a34c2265c02513a5131601289ca8947005446f4493802a26fa23ec0150d0111560129576889b005492d4439804a26c2209c0151b05104600a953684ef009413b4205802a08121ffc015142d0fc600a8a1e87d3005451b402b804a00aa1f0c01514a90f6e00a8a52879f005452743c5802a28421dbc01514810ebe00a8a24874700545244397802a28e21adc01514850d4e00a8a508637005453a430f802a29aa167c01514750b2600a8a14855b005452c429b802a288a145c01514fd09f600a8a5a848b00545424239802a2a42113c01514c5089600a8a3e84470054506421f802a291a101c0151439080600a8a1883ff005450741e5802a28820eec0151535069e00a8a4a834300545144193802a28c20c5c015141505d600a8a2e82e3005454b416b802a2a620a2c015148904d600a8a12822f005452e40f7802a298207ac01514c9030e00a8a948153005454440a7802a299a051c0151519028600a8a1a8067005452f4025802a088a00ec56b0a61005600b80f70152005c01986e30066005ca7497030146005400e80a10676382c012807300d61dac13f8dd10b1a3882019d7c7002a0074050833b022e089c11280a32126382c061803309f2029c4cd826f1a2a602c09a973113b500ce00a801d01420cec08b82250146424c705899b03ca05c4039806b002a028c00e80a1002e079461080c3004a1ee40198073301604d40d08d7101e9045e00b94e92e06028c00a801d01420cec7058bad1c42080c039806b004207fa083c67f1a9a58ea051c385002a007417482e70146041c01284e50216031408b4107802a0074050833b1c16030c00b806b033a157c2448a350b0a1cd41f840a39c1609ec00b80c30b02028c5d6829b099220a41fa40a3802e382cb818015003a028417482e70676030c03580a3061e378c7bf84650a5d028e00a80171c160ba4035813b05ce030c6f182951a5d028600e8e0b0186005400b80250dda0cd4083807300d60e5493781a701420b6c173827b0316591c758893f1c0e124c6ed82948143382c0508107034e005419a807300d60e5493780a7003a005c012909303ba1df40b580a3032610440a281e5087217cc0ba41938186382c01280a3003a028400a810700e601ac1ca81dd02d6069c0c981ff83ca10420c9c77d0be6064a0a2ce0b0186009401980a1002a01cc035839502d6069c20881e50be609f4166941f05ba371426e81448147382c0508015020e01cc0358395004a07740b5877d2126030c0d380a70ca6192c30b83db2d1628244cd82cf1ba62e2c0518e7883cb030c0198025047107768498107002a01cc705806b072a17e43808709014207744348617079d07767058107002a01cc03583950bf2030c0d3909303ba0afc00e8033004a18a430b872913a628d410f41dd802a0afc061857d0c2e274a0d3c01500e60e14451418b80e601ac0854107802a0cd407dcbad24de067a00ec01703fe510400e80fb002e4bf40ff92cb03a212241d6849281f70094aa88e0b01f60ddc497876b25ea424c70580c3002e029c9658d33267503ee00b92fd0dc50076aa880fb0a72382c0618017020e068400e895b031506860618584820f030c51a401d81f614e4061801d13be068200ec0c301f6007408380328343382c00b818b814e2644965410788c2158464340fb802e07fca2080c3006600942ab8b5e818f1a7c1db40c3a9b64c9c1f08015020e605c1748e0b0186005c19d82db04024ffc29787730bf2005cb81885d0635030e00a9817002e041c19d82db040200941fa80c72d1a0b0c26492a50185031e00b80c707e9030e06180fa818f382c00a9817002e041c19d82db04020fdc92c87670b5e36cc6b987c08187075c06380c3270a340a0abc6590005041e00a8157004a062c287801701ee0804019817100e601ac0838dab084e53820b8c01700df0efc037817083170054c0b801706760b149ff877129d20d4a0abc1a70a72005418e8017302e055c0d0968106c203dc42283bf012e1fd40c581210c6e261c86b869b046e602c89341a782ae00cc23081a1002e03dc04b80a70946167c0f283e9180e005c07b82012e0653a46b983971b4e0d4a0d0c1a10066005c6d98461168d06860d08017006611846d98aa48343055c3c98015302e14e418e803303de118431b81a12fd220fc4588981034e158c0ee824516761a3c2828b3e848b4ffc3b98015002e03dcc0b909309462d6c38c873d014e028434d8381067614bc16293850d290776c0b84a316c1069e31b853903de5fa441f88b113022104415857f034e) (ReplayFast.packedGroup 6 0x1c7c17b8d8f01e213c40a993b8807f006c01f810c81e349bc2fc89d7163603c4678410d85ce180c1434099804205da043c01b066a0f0c73d80872a82044408685e70132056c73d877d00361c040398087264e2becbe584dd00d61e2434c84c9018a13fc0e14099810e39ec00d810d2a82179c380870907860c7415f8d8f0e2e5fbc0bd85fb07aa09dc265853104c2073c94a932705a63a840f184dd0bb60e3c29c85af006a0b9c04c81c30286084c10e82b1179e10540a3421d98a62d4411386ad1871084e15a82b3041b118415641cf9cf6021caa083c3022105ee73d801b021a021caa0870907860a840e492950223076410b410d833e021e1f2926f1759006e00d965d021a021c3d789d50eaa173a043c0870d8639ec40d80c509ba1424028410d80364d62043c7110037006c04382e102220b9401f8287041a2ffc3014087821a021c13d859305f1021e00d8df31cf6206c00d93ef002e137417c836b0c2e356414e822f010e0db2086ce7b103605ec17c83850bb60d644938cd300360ae400b85f309ba073c140862304c208bc08682130562303c5a8881b24a2014441c892b26b9084e1f082270e360d041958e02821b39ec15a82b303420f3c086925100a105ee00d82e3050d006e00d82f50bca1ac412c8213132d006e01f817b0bca1ac412c84b50f8e005c00d417b82f60bc413d8383082600fc6ac8a708037006c1dc417b802e05ec275420d9ab227620bdc28705da0a04136975f19a600fc40d847b02f5070e0e18117056609120e1c2b1056a31320bdd89f050209bc4d3817b040a1ebc040417bb13e05ec1ba852d0db25b7a0cac135054e2ad20a9c5d7018904ae1c083fe824f19cc34b856d100a13bc19d812700e6022c7534127900a15b4277833b2f1e0f949b581c90b46293440283e509de15b419d936b0ea6032c32383c90b7e0b1c4a285d281df066c2e3859f01de04ec1529039098e446a082c6430c92070c21c82cd05b6618c14340fd9bba109c20a912a819318dc4f59347136d021e2b6825524a20762041c02107a501fe004802104fe021c2dd86c919920d5a03ec1950245018e039808b06f613a2028c5d50af62e22010c3830041012e7568ae48043012c039806b072a012c039807d04f611f41f280210b4e186404585810f660cfc20c402180960b9c03e802100e60f942fc827b00a24fbc4818063070a01cc00b8ebd09ba042c06285630192030412481552059018e1bf93271d7901461bb84a28097005c13d802105ce04a4174855f07ee2eb40ce847d09b607e4031808304ae092c18c82fb060e37b478b40218096008417490b280430b9c0259025002e3c5413d847d004201440fc90a31a760b6c84e4051a15e2eb4041831905f60c1c6f6909c8043012c85885d9002e3c541739025005e09ec84c862100fa11f407e908700fe01dc04490a7024e42ac01081050cfa0f9402890a4824f10a420d90a280ff005c025847d00fa09ec84c82e7204a03f434d90b1082607e4851802100fe106c853407f82a6170458b808b1959008685183b30d363c54095908721621764310820d215619f409388170ffa087403f90a70042138c0794127a1463c5442983dc81fb181c85886210a720c7410c942f2b82627c12d8289213a0bec408963b10762094411887d102a01fc1338265214e54ec03b88a90462148c855404b80fa005c173827b082611f4093804b03f208d407e8f01047a08b428b42358abe2fb4116c429045903f60419523100603f411a8429045a271488982371e9508b62f38045285e5704c4f951b0c6233d43be822d0e0508d65d6831905f60c1c1bc404b88fa0b9c00b807d024e012a095c23d0276131c5f6404babae1e2caeb82351b2e00ec40587e5009606040aa81d3027604acae08103228908d60c09040824f01cc3c081d3030212f46f8407d802e0b9c13d847d024e01f426d823505d2107c11b8445061a412a222c0310856369220fd8671ea10c368d59141033a463c88c830d113d08d685890ad083e429a03ec23500fa42c421890a280fb11140e9813b00e6570403e4445888a060211ac44522ee06048564127802e09ec209847d024e08d426d81f9010601142448d7b07ca50bc1da8c0d05a64fc40ec423585d2049c00b82e704f611f42728235091235eca1793ef0c3a031471285848c3b54942c2c5c71819049e00b812700e60674218841f161a136c2c28062824f0ddc00b827b05ce617409384db00d60674031841f0b0b095c1258f1e824f042c27280c50b0a13a49f887b317c501f6093807d235645ec82595a5216101f6083807d208e10c48204107a2fa10c48d2407d80fa45dc69d914e80fb10c496b81d3228a627c17d8106802b005403e4147802a051a2a2c0150a89186e00a8e2a8c0b00546a44381802a341a01ac0150069009601283808c070054bba459d802a16720fcc01503f10d1e01283468a23005428840ad802a02b218ac025062903e601280f8848700941214269802a09a20bbc01502ed0c2600a8308822b005408a4311802a0c42300c02515bd17fe00a87ac8bfb005476044c1802a130202ec02500b9054600a815087a700541e94133804a04ca2fac0150ca917ce00a89048b2f00542cb45e3802a391a2f0c02514f916f600a85bc8bb700544a345d5802a345a228c02508a1174e01289928b9f))) (q (ReplayFast.packedGroup 6 0x3d440aa800700b6468c825809900e646ac6cb85e70c0e0c7400b8f51005e08dc88c84bf273e1bb4259919d0126132456b830880b7001c04c85e7002e3d4429c8237006244649cf82d303b20cd402d4099802e3d448b2824d2161022e8bd808b209642c403395a5302a09348d5807322c9022e858824d22ca071448f400d9bf20cea003c099000e3fdc3398619024e15b418e8099000e0f941408287001a251420b80db04c20d6401f864921c24ae4a3f87f11b1e09ac614878f0336163427b82b10742022c0ba883d07b654f406140db800e5d7a058c0b30575026609380071961022e22f846d0a020c3a026c5570b1d009e05880ea800f005c01380990c2a183c00390e10042036a003c027013201cc07e808b024e0034003804d29de05a2003c0270042026403980fd011618643078615024e0034209847d06765b6c513980d05ee34ac95286e92f1a132c13f80070c5a00fc3bb41698216171a07ec099081a009a060c0c101fa08dc7564143a162428439b90b281330fdc73d8099004e050c300812729de00341fa83df032d050eb53864502d201342d3833b058e37e40a18ed68133026401341cd80ae0ac429a41c5809a010c1738602836f3edc0d182491fa106a614482668347005c002cf5f03523d6c7b3842b082a1a847b18f5d0f02024c26d85271ed23d840be81a3000a0efc39b8e411e3106a67b384271ebd053e5368333029e4384115414f8666053c374801726a6076439341a78fae1f4c415930b020906661eb955e832b149448440f1816a03c20c1c0b5030505ee4dc8b7c82e7006ca66416f97ea07720adcab106b5054e2a582728297079c12e4109855e04220a3c00d0a8902f603980bc80bf179402f41438bd206da08cc01b09f104360228274820b0a9c2c340f988d61282078c461040d03be27684da81db11a430f40e1898e337a063c63715d502fe6688cc51995023e24c84cd05ed021e02790ca80c7086415140538dba115201fc0530ce6021c01f801b094614ec9a680ec80a700fc02984a3269a006c078853a80a7018c01f8d47050e145405f803f1a8e09fc03980c705ee014c0e281190692526c185974501f2023c04587b301c213a2029c03f017e01cc143827f00a603ba07cc08700360ca415280f480a700fc05f8073010a351c03180c70c861aac4628052810b603442b40538c8619d43d985c100e60814029808503bd018e05f8073018e00fc00d81052d4e5d7c13f8d47009a02ac17b8537021a03e40e48199002e0cecc05830b1dba0b1c6c686011c6e018a07cd6a72ebe02ac29b804d00e60eb40ef805301df374424080f880a701cc3218127011619d4029800d0f6603ba086c1d102de06442628119002e0c1c031c0652b86018a082c4a3003607ec01f876b017e09fc1438e51009a06a405f803f050e02ac0268d47094620d43b9934d0036375426f845507be4d4c2c840c7818e00fc14381052d4e05da082c01b0a7600fc063934d01e3021c076c2a9054e143a063c0bf007e0a1c27a84a2817f021c15380bf0ada128a05fc087055200fc00d934d17de143c29d4087810e15b4063801b017e087c043803f00e60a1c035808b01e6142c11140e18a0e130206dc27f00e6408406d40bf810e00fc0708bad017e2fbc810807304fe183c30a80db81b623142468104817f02fc1588087024e2e7c233800c81c302fc043801b2cce031c42b942f0296408415882291909031e3398086817f00fc05f934d05620654043801b0652141406384b8817f021c01f801b0982169cb53949b17de005c5588bd7165e07141df835f173240845bc862f01f21092043c03f09464d340438b1d06b5021e01f84a3269a006c29d8087056a16f456040878446006c286853a807f0ddc00d84a307060dac1c28087007e0ac41948b290b2e2e5405f84c1018e12e42828194818f1ecc00d86732a8619d4207864315f618542b696671d020cea05fd48708ce049c5cf403f810e0e141b5838309460d6400d83af072e0e8c1f4821f065a5a040f4871b02c6211441f92cd0fea20ec45881d501e602fc06384c10ab200fca4040c78d2e034c16788fd076d02fe1cb9681107a006c10f879d044a1b44000863b0a0256341ad4087870a0dac1c1801b054a0a9c2cb859d079e03d43c8871b02c6021c0e686d1017e140426040bf854e0a942518697055a0a942f183930329021e1c182a50b3a0dac15383cf02c60e142cb871b003603d43c884a306b2178c0ca808709d2031c260869701a60ab401980bf051a069c33282db1941031e00d850d01e9021e3c880c6807f172c21787d0803739ec00d881b0945006e00d803f0b4a03c4070803f1036021c00d8e7b066a3b5c93f80ec81e3038401f97d50a626182070c03f103639ec07083710621038600d8073007e00240438335002e5d7c1c182eb10e61ac436182df07e602ac13f815b24de09bc4b580e1054227640eb8b130ede25bc0b9403f803603c46df803f010e006c19a801707e649bc11f403f807e021c0858e7b010e206c01f810d018a138c0a1801b0e1203c401f80871cf63fdc58b85231962194c9f782bf193a09ac398414381e25da2086c4e508fd03c601f80f1021a39ec40d84dd002e04465c68155077d0436010801a81e3006cbe38335007e206c0438e7b06b216bc3d286bd047616ac57b8d6f13da) (q (ReplayFast.packedGroup 6 0x2d4c2998c630e4604941c2858a824b038c60881ad01ea38745a9853318c604941ac8818824b38745a98c4501c630440d680f50a66318c2b2818f03de049457641ef870a2e320c7cb53188a157463180f5013a336428a83851fe1038e0bc872f01c6608c11640e3835a038c63181790e5e03d46338bab0c7e02cc1388b0916a622cc985829104c25f4a071c56501c5049e1e18127031d019e03381a28213065c0ff810915650776198857282df044c19281de82b3081c23181c0824f0f0c02585270731041e0ac823e81cf000c48f40a98eca49b2018c003111100ae0048013055e00c2009cea1059e002401581dd070e004a015c0e700560024167850501520e1c02040e7859e00240638387053500ae0158ea12e120b3c004868f01ce031c577829b164a2bf40a887a112fa1b541e683232a2e2b42073c68f059e0024023802b1d42041c11080e703ba004c0b78c8d12fa1b541e683212a2e3012083d709059e002405180a7187a049c0f6800326661f4c4338e1b191e315c2b388aa81cf1a3c1678009008e00ac0f7832f01ce055c18d82d3121e0b3c00181fd0012142c379828b0ae20b4408340e780123a8411082cf03de0cbc1d288450fb6099436a80e7012e000c21985710b41049e051886f014d00ae7508009024e553c16b9709001200ac0638aef05362bf480d82b680570b3c023970900120b94285802a85cb5c24004901a85af3a8400481dd00da2c9216ac00308650b3eb8482ce85a709942308156859f002415042cd8c6e011a04fd467013d02fea33874d04fd001e00380be8387001c0e1407d800e01f2161c0070c3501c600380708577001c16b4269800e09a2110c00704410abe00385b88553001c18442a7800e17b20a8c00702a10a9600388ea8547001c71342a1800e176a028c00700a10a7600385c8851b001c5e54277800e171213ac007058509ce0038c9484cf001c2e1416f800e05ba132c0071859057e003815e8397001c0e5425d800e2fca12dc00705a9076600381d884b3001c3f94255800e2d7a128c0070f89031600380c4849f001c2874119800e0462122c00709b908fe003876a847b001c4b4423b800e597a11cc007118108de0038940846b001cb3a4231800e2442117c0072ea108b6003844c8453001c9cf4227800e0fc2112c00707c108760038ada8427001c5d44211800e2b02103c007187108160038c8883d3001c57c41e3800e2ed20efc007164107560038bc883a3001c12241cf800e08e20e0c007044d064e0038192836f001c5a841ad800e317a0d5c00718b1066e0038c0e832f001c5664175800e2ab20b8c00718a505ae0038bd882d3001c0b84157800e05aa0a2c007028904f60038bd2823b001c5984115800e2c52089c007180503f60038aea81df001c62640c7800e2c8a051c00718c1023e0038cc68083001c65d402f800e322a00ac00717b5004e0038cd08017001c0514003808e001c00a802f008a000c2e8801300823f8c60e8031082e055c0498fdb094a002c0388fd509ae0f9c7d484e11dd9004e00a9281005e011400980411f51004e047801518fa004c017804500823f6c6578416811f001c00a84d5005e0114253807102ae00c2022c7810019000e0178003006100be0038015002e0e2c2f38031085e0f447768fa9082e00bc0aa80931fb63ed42ee824d036e01cc7f184b3046e1bb49cf8fc6802b001c00a8017088a00c4217842b1fba3d34856808901de017c2dc824d22c201cc0634015800e023c022800d18f64a042678031085610548d0918b09b603bc00a90ad0eba093c8b0802104fe2c4c31685fd13f206ea047c0411fba10ac0184041885e00c2015c00700e231bc47582b7051500360038041008e00c4006802103b205dc750954f00120544015808f01fa497c39b91a8811f001c2e1850b00e100ae003804702de30b428585f4801b04f4089813d0082011402381c5004205dc00682f700560f1c2b58d67251612c45fc402b800e0bdc3998031008a4aac08a802b19b6023c08e84508057100439b82ee801b00840bb8191038a0114077934d1d42553c34781c1285a27341d88775316e0034015413d800e00c4020802102ee00242dc8ea1024f553c34781be82270104063c0210e71010600381db0062031c7368711008e019c0d1804108221054077824f2319031e0ed803107ce011c217841708563f8c7ee8093018d03f632c8046808300c485780470cb2076c020909f21661bd46bc871107ce42942f7860d115a229c07e842b215903f600390a5216600c407e84d700e2129485580930226429c1da8443191103f600390b3204a17c425f90ab099201c206dcf530e6a3d32063cfdb1fbe002c7ea40c39e8a3c047958f5304223d2a02fc40503f1010e1c2803d8356030c02184a9000e030c02180450026184c0bd849f007a16c42d986c525c2138c2f5849d00be031c19d978f03b20e240c0804a818f35bc1b489e930c500f600380c3008a00f40bd82c2818700243014099800e11b423583f08117001c0638aee80b7001c02d8b510562064a02dc2b505660682023c047002e3d42023c04700ce0672023c08b00b6011c2f3881d27b20f9401884d1234610b40d68fe109b604f4289405b8132030c8d390b100b601cc8d5917b2b4a412a061d0b1002e09447a8405b802e42c40ce904b002e) (ReplayFast.packedGroup 6 0x58c07f80bf0c6e011c0e18505048903fe07e850501dd03c6285807104fa15dc61840d1ac9a2bba05fd7b315dd02ae38c80f0803f007c70b40a183da060a04ac45315c100a6c48801f811a22ea000c01f0536089c07f82030f3e00a40508001013e4a2c164863d036a5f441e24001812a04d400f829b0002062c07f81eb01a2089c10182fd1142211c2358231017e368c65580ab063a09a41b783c4817f089c07f820308d600040c581eb01a2088c118891c8157007c14d8001031603fc0f580d1044e080c17e8897260622544438029014205ec35e837306b20f146b69334812b007c14d80ff040602fc0219004803f089c07f820308d600040c581eb01a200a405087330c6e02ac5fd857d0e7e0d6476c83c528f2007c04a40ff806a0a6c99380ab844e18dc0688029014200040c5813506c2054ca23823101560b2205fc3ff06ee141c05f40d180520284000818b0a82153410180350535025601480a10e320004113879f031633a463b889508ea043c04a80bf925e079204ac6d30da207fc9528200805302549938029044e11ac1014095817e0a6c000818b012a08c409a9489107e22c441e930b108a1fd4420882b06c217cc1138793044618fc06883c51bbe0dac5028cc104c207fc15c8291037206f431b85610e8a061c3a1869b02421d8c17c831d0605034605f829b0002062c04a8231026a522441f88b106c234041134029844e02fc14d8095044600040c58029040603fc09a836101a103fe113970b06ee0794689814d050a07fa068c637289100a604a80bf053603441138001031616b401483c506ca1cbc0bc835504c2520c44a930b140a07fc11382230c7e00fc10d828e8053520c44b88b12606225441885590e360d7c1a1802926ae0ae4090869b06ee0bda068c001031604d411880fe817f025411180010316089c01a820303d611ac2ab82fd113622dc05f83c1029a079205fc227006a080c235812507fe0254000818b026a08c406880bf1265034628381e4812b025414d838518ce0f1406881350f560eac802807f13d90346000818b006a07ac1018557044e0bf444b9303183d0256113863701a2025410180010316048c069868f07fe0b2431e8c67078a0d7c5ae814911ca079445b860b0cc5048e04a8203026e158c0918c670789048e09181498002062c1af83ff044e2d7447387f50f2618dc2b08ee504c25c2c09a8dbb1d9504de11386370002062c2b0924101a300040c5822702a218dc2b080ab8ca6034411387930002062c9f7944b04c23b941e24095844e11ac00085ad0316319c41c83c4803f18fc11140018002002414d4001803e080c000989303ca025428383fe812b000421d8001027204dcc4981e5003e080c04a869b015623dc0ff41378e321c6c05083c50ad60d9a055c6d307221554113863708d61e7c4578d510366238c46e882b021e554c31e863f04320b24a888222812b04e4000989303f6089c31b801f040611ac3cf83831dae14d426f814f2dfe07fc04a82d924fe393cab38575074e01ac79c409583f6089ca3c83fd044602bc4984001803e080c2aa82270c6e11ac1c181350292000444b88b113020f140d883ff02721b0c04a92a7015608c204ac31d124d007e1c18227006a0a6c31b970900021ebc91a83ff03ae156c0b681b10dba0f14aa3871b16ba028447388dd02be059c41d883108ea0d14a9d8cf10bee09841fc8529026e0252000c2270c6e07943c9838300020ffc09c818f0406052400f846b11361d9438c871b116e19a405083c52c3a08c20c7c0012a9e0ffa00fc383044e18dc0f28135040612140a4846b0aaa03e4450801f06ba211c34d83c51dae0b1416581ff09260bcc9648223019a063a099c4df03fa15c409983df2b21000611386370f2605b40d8968f078a23744728507116e080c0eb868f0592054431e86630dde00020ebc2011d4213f40f241b19a3205b409a8227044608c40d886370ab6075c05083bb02be0b2423b868f0401075e1b8856722d506c611382230c7e08c4101848513c5063ea3d823082db04d41ae83c5044e063c16640cd819a18044de40ab82da54b43be8acf059609aca3d8a71015626f20c7d7c70461057e1138793026a19bc0d8824528d905261138203090a2802034c14b0fba34b2013c069004d030604e84e6817f0d640bd405d99da1d741eb81d708ea052422b404b8036000a01ac385281e017405f8035009502fe1c287a90ea21c8422794671c69012e1c287a900ba1d4438f84730ade113ca078ff70826126c025860503de0bdc17c93b9060e005c060405d888e11cc2b7844f0f52503c35a80bf031e3fdc209849b00964a5430281c903de057c02e928482bf099c0af850b02a107be1c49065309636ba0c7c385281e00d20b1c16318c603d40d6818f16a607bc1388baa83df058c63180f5035a063c5a9853318ce30420c7c16318c6038c62d80f5035a11c41a88555031e15ac920418f835a038c07a816318c6316c2888a01113622dc5848bab0aaa0d443cf8471188a063c61d81ef07f20e74b0f8c110e3612ec00f41ef98b6436c1eb972a831f06b407180f502c6318c62d85111402226c45b83510f3e0ad4c484163881206b40718c5b0a220494622854f05fa225c98180f5013a24045d58c671822058cbf08aec824b15a44fd40e381ea06b40718c111c3a)))) (q (q (ReplayFast.packedGroup 6 0x8e0078595046a006c05d80110032140c1958d5d0081006605d80c70d8611b45698b83063a0c7c1ae8375032e5bcc10e40118002140c0e8400f801e013400880710a1203f2008c04d001e02040298c470a122bba007c081001e00646938023009a015c0fa823d0022006c13b8b8501120d2c44d87d9004e00cc036850324fa03ac62480ef135a026c03c80b30c6e0e74a5f8ba28067004400d8081001e006469382cd01f90066011804d00ae07d4040823d0022006c13b8b850b32225c44d930310c222dc044806315de2b9c07e808b00d200cc00c8aa280c7013402b81f501022e1411e82770b32226c45b87d9112a221c44c882b0022006c036927d01d606e40de80b3012a11d40468c5702e22e94bc789e325162f943b49467064a018c18240958b120042046d3e50a3e147405480a2811309dc0fa8b85047a166444d87d9004e22544338217011201b493e9333013630d461e89a300f1022657380fd1c362b82011c04d00ae07d404080110036003c13b80230146349c57786dd2abe01b41e68ad507ae30f2011c1f5047a0d2c2aa889b0fb2008c036850324fa20dc9998097053e2d1c5a580838dba0662011c55503ea0d2c361823d01fa022c4f1947d15261d9455a860727c6319c9bd986110920cd424596e50272008a02bc0570103111c0084079970e22544438719083a10d428d9423115e01e42578e4280d3182431a866680af029c0e0805382460042026c00f0356004400d8447059a317200cc01119da14a4baf40118022003cb3440118032003c026860b0022014c0348001048a2b8402b8d4a80d3003c00c804d00221434029c0f715d215dc61b4011809a003c00880f71b622ba403685050346312cbc7833a80230134286800f009a08bc00c860b090a0044000805705fa2a4ca3e80531569015e2ab8555154600245774053848a0004007804d045e006430584850022022c02180532f1e0f5c563833b21b611741fc8aa30aae030404e95cd03723fb43b285212eb1014e0078056809b003c24280190022046407a8aed00da058c62a8c5b0f3e03d49de853d13c22254a3e89f316a6221c5d581b9016a30ec94583f9284654ec6319369182100ce29f871902ca31dc04e81852dea10fa014c043082e0b540218569005100c602182d48053519c140401f83ea013200cc00f035a06ac28680fc8023003c00882770355004613b800f08de03da007c0110032003c347954f0235003e00c81fd0022003c01a80d3003e0704051820702e20aec07e82590a920fec03681a30676005c014803f2ebe027c1c18f1f1f1609fc1198191052e3cc2014c3fb0146070499982ff0fa6084c443845b057a066a00fc011001e00d4040801f0052014c5774029806a003c0088081003e034c31b89b7117600a4156808d006500a601a800f0022020400f80291c462b9a014c0d3006a003c0088081003e18dc4db88b51162006407687190a9203245708d5106b2141434f8c33186204e4099401f98c60d4462a80f518761e4c01440198022003c01a897f003200c4040801f00d2318c62a80f5015630ea034c0d30c16043c31b89b7117622d43fa87db107621944588083013a01a40f3831301d210fc61a806d03721c64be681850d3a5bd2041c2ad11fa00ca040c11905420ad430582ad19ce00ca018c0d312fe07040db80a3040e05c40d6809d03ce1e4405a88fd02ca0fec445888d112223443ec886310d61fdc0a580e5087a1124aca825304ae1da439b86fa8033004434780190062020407a81170a0a0002040c46f092a02745a58b530a0a2a8a018c0ff0359006601a800f12fe004400c81f90b7600c42bf808125c208fc244408195ae0a544444019b16e0224329803f003100c6209868f0a2a07e42dd83f704ea09442f28dce8023003c01a87af012a3a8405f84130062166c09780170afe072404080110a2a07e41fb83ef180211940684011802262dc0448243076a2b5c068408193f20c540dd840306c500c600d8003002e3a8405f803500360204041800f2626011c018891b011615fc26c8d928107020c1ab408181a6051c04a8ea1017e11f43d7800f0036104c02580a1035e0f8c989808101060fba040c081068e0dd4a3040a1806a15fc24b85530141034e0928158817f006c073401f834206dc5aa8b47003e2d32050c27d16920274038827d188e30c40508ae2812b1b7400787af0d1e33ac00d801980061dfa007c0bf1c3a1a3c0698137003221c436080bf1c3a1a3c0698137003221c436e8d7d0f5e003c04a83a7091e110427d83ed066a1cacc3981c70b0502565d68019817e387434780d3026e1b743d780190022003c30b861109961d7c0f0809515f6034600b83e501a90256308861707521a1c247844080a7028c05385771879006605f80d30d1e014c0b1801901e2091200cc0bf0d1e034c029816300320f3401a80d101e21e4400080fd01160252029c0bf01a6014c00d97cb1516148c3bf4053903a31ec43840199c3a02fc069868f026a038c3d796832fdd003e05f80d30d1e3874007801907be014c09bc163026b03c4000824501fa2a8c0a8806915c10496237820c821f029c0348c3c817f02fc08780fd01de11e427f8070821f02fc01a810f024a314409a84ff08f20a9209ac01b008d049605f812380360b32087c01b006a022c02340bf806a) (q (ReplayFast.packedGroup 6 0x64016802b002e2eb498b83f28057005c0ed84eb0bf600ac6a3828704fe00c42a382a68063145417c402d805a006400b82df05ba00fcaeb8031010a060409d4031abae00c2029c307175900c600b818103a500b601680190057005c01582f917fe13aa016c019005a0a1c6a38514805b006401582f880330b8417180188057005c27581db0053179402b822880330064010801f192e0602002c0170009006616d8019003f005c03d80058492091c0024019802e098c0c0880b0032127c429824d0736007c66d89ae803f342c25583bc8033127c098834d19b63c2a008c00f048e0ac4159975f050e0dacbb48068800f0054003879f00620004238947d267a004445d87db00c50046003800108e20054018879f28fa4cf4a8f8011103e1f6c21b83d88023001c0008471002a1e7c97286070c7e00fc26988ec800f004440d80070b2a08d2008c0070b2a08d4003801108da003c003803f002a165400f8001016600a40ba8019047100a600087a30181007e3d180b10021001e01f8015006200a4016801f0056003c3d1832b254e0e9429c8509108a001c3ed985f090e055c05c81928057007c19c802a803f005400f8029007e00c40168169090e1f5c41587d32616014c4339517079a51741eb820480a705a4029811302820412016c59503b20f5c0cf8041072900ae02b822b175900a6000846d028e007c0ef802903d200fc00a80310782384c06381971c12207c966834a8053007c0ef8001007e0054676978f038e065c615800f0556521418f8047086e4a9a00fc50d003e1bb401f80150b2a00a411a86650456014c10581968053007c01581e9002a000405980290f361bb401f8595047600b404b8043073e1554063402d807e0054014879b2876190400080b300620a44c2d8519103e4b34210859880570c7400f86ed0b2a08d411d83d72f1e065c19d8d9f1cea005400080b30052007c3cd803f0062025c01e80e9073e031c0d3853f027e2a0c08a40298a1a026200fc01f08e2023200fc03f0062005431f860b029a5fdc45d850d0fb6018c000401da8f20056014803f00ea00acb8583c1003e00540358bd7158a1e7c4f08b350a860df418e83370a062e4c5e681410a1203cc00e8bd10a7a024493e89f30242025c05a805519da2ee200fc01f00f2084200fc03f005601d403682cd03da00a4b85803f027a1e54236801f0696047444c889b0a860df43f487d9063a05cc9998503037a078c0ea815d19da048426f402b805a00a4015932717a900ae016808100ea05ac561806d007e00aa040c02d02d601e601f82cc805727840158b3280eb00b4014821f2e160d6c018802d043e00a41e083a32e160d6c0a2803f13c61d9407c8359125d00b601f800300f201d43768029008e18dc0358035005a0dfc0ad8283008632d203cc0790106020455f8041007e142c00b87be81031bb40458083008202043058079007e00c404684710a1a2aec65a83d72f1e02240d18073011e11643c1863b2abe573c0bf8abd0272150454e408f815e032c06789f308165b2a046c50d0001022e040860b00f200fc045850d08d600041a78ab681172afc1ad8577176502260ee8331064e0422041c0810c1600fc248408180f20844286813c80f34c9c014402d80521eac7528b7506d21c94016820e80eb0514036821080d70e8c0368ac4806307d40f88000805300a403a846f028d00a60148035001e01d40f9803f002a000c3cb8047002e0844195806d074a3d0c4228427086a4312014c075005204f42368146805300fc023863700520abc0a34029807e003c03a81f308de00a40bd8359282a2114966803105fa01ac2a780f2806305ec1ac8009007e01d45978a070a72617a014c07508de0024007803f1d2200a459785b5254e03cc29c80308053003c03a81f30f4200fc74883a5108a1f6c3fa846f013a368c0748bd503720b0401480f3097e12dc0c24075801e00fc0a280470c6e0e8c01a800906b60ebc2358da3063a0cb40c6821e80cf019c0ed406b82f609040ca406387b2025c29c803f05a9017602e828706d601045b68ff680bb02dc02e827b0c050176baf8017052613aa02bc0170036011c020807b084e1c9a025caed155e2c944198adc8083012c2f383eb051a12b42f3804b045201cc1f5806b0082000c06f80dd1dd608cc774404187d60f9403985e7009608a402b806b05020a1c1b582152ed20174023804100ea030c031809301b501d6279800080bb0c74039806b1cea5d7cbb4828706d60a04130806907ca179c0258229042a0d64330865d00f20a8418e871b00ea095402e82a3181617cc29c8bce80f30f9410a846106a501d62b08ee480d3064c11281571ff60702031ceed08463d1a02ecb47036e11a40d0405780d614aa020c2650081014e0b78331064e065a026c1c5050d0106169831a8067031408c850b048900bebaf82933015009ea88852f04f1008e08c850d0489001e0388023001e1e8c2ca8007049e00041618119065602ec0528157108a20ec2ca8ad303b2162402e84830015001e011800f0562001c00c8259004e11746ae80c6804f1654007833b29ea5e3c0048b1904ba4a9a003c00f0562008c3d181f70b2a1434195806d014a068c42292cd004e0ceca7a978f0012001c11b4027801e0ac4195806d017611b49538ad300ea14f40178083011d) (ReplayFast.packedGroup 5 0x330c00b82e905b6006c052400380060c746614009801e0cac122400380ce02b400480330005002600482e900065a3435b827f067600fc04e8bac80130024010802d05ed002600482090005002601880211a8e017c1e480310042180c0278d4704fe000c004968d00060f240098029099215c40e680a1011e1782009c09f00260c5c047801e8063000c018800980120152018c03100d210bc02540318006002600b8119048a1bcc018400380ea000c01b803b0e6600241c28d47008e02dc175973115ee154401a4047aed201fc03780948077000c0448095006e00ec17582e700da028c37984bb195100ee00186b9011200dc041803b02fa0e0c02382df0d5201ea023c17d00da028c26380e10026372c9e1403b8006022404a8037008e01bc16f82e90862020403c8059198200ea037c0470106022403684c70bbe1bcc75a8078806f00dc0219768806f01d40568083002e011c04a85d100ee025424f8155000602243bc8beb02fa040c03d82db006e01ba052c095010601ec0368cf700ed001e1448006800b00140934015819a0052051c005028500fe144803e810b0a24042404f800a013a050c2890539027e14481ca813b37f400a4061800a018204dd51100290266be38014812f0a246e84095800a42ba049c005212d024600290ba811f09bc00a408d84da0052045c00504bd022600290a2810f00148634083800a4092040c005215901ee002909c80f300148504077800a3c5203ac005213d01b600290b280d7001484a4069800a3f12031c00521150156002910480a70014855404b800a43ea022c005010d00de139860b14ed00d65268035037d00c600296528053001439b873a803f16dc012401999aa0bda008c0050fd63eea002c011006e010400c8017000a13ac00f80470052098c20d82f105ea200c40583831026214c018827b08fa16a428a942f227e35dc03b81a88063011c21a80311dd900de6618011808a0c7400c8017015a09240088037017a0bda01bc045015a006400b8249049606740948f570bba00dc08188cb10161f94008828705ee0fdc0bb83cb19910046022802106ee0a041308010808b011c2ee8019002e02b4029828705ee01cc6fb804b006e040c465880b0fca214c02281d3097a54cc3df404582ee01140be810d0259014e01080e68097005c6f4403b8afe00d42bc4031ac6e373200cc017003201040ed80190082005c16e82df00a6157c3c4800d007e092412581292f8e548c93f89c51f3500b6029833a80570cac196804a803300c400c802d00560b7c16e810b002e130c01d880b10a609fcbe38d53027617ecb1c829901b208a43b882be8063))) (q (ReplayFast.packedGroup 4 0x26401f86930022001c7078b1f00d6018c39b80928003005c000804d05ce0006001807300023b5c006827f0082041c00986110c2e006cb6a800a8027000c006827f020e01cc0008ed70082042c1438d4700920c74017833b04a214dc0d282c70616009c04b80150c02004c032807c8027000c02084e50d1a2c2c012808d0d6500361c180008017020c044806d014600e40294001800601cc02080010dda006c0058083011201b405193c28017000c039804105b60032000c003047e01cc18e80410c0e042c19d81a50016602c13f8287012e026c00082a9018a004627980768003000c039800b30160cec17b82c70002004c0118050801717cc00180730082042c007831d06b20e1416d82210742211441d800d048a0464150805b05660ac428681cf018a139427184752f9a158c005400d811201b4041807b1a7601da000c33b000601cc17b82c7301606942f980410216130c007838d063a181c27285390026096c4208845101e022c00085cd007a15a400840018fea2e34088875b008a003400080e102c204040c480d7023d004e02084e504a208fc2b18dcf0d1e545c20380d0801b2e345f580448007330c001833301f5000e661800d0006005c19a8b4e801b000c009800d05ce33ba009c013001b000c143801b001a1b0c66440138006) (q (ReplayFast.packedGroup 3 0x15c1464005800200141bb8007016e36743018e74800f00140008300800b005c001800100ae002c0018005000209fc17c805d000a00041788d4705f20a1c2ff833c800b00340048001000e000c0208087000a0242006c00705da001c00180010082130c03a8077011201b437b96370976214445395a705c201ea003c0070002018412240078006000402b8007001717941464007801e0e141b583830006000402b82f5057200ac03a4001802e000419c80ad00024c9c00180730082042c00380710896002c279812b056a01da005c07306ee0bdc0428229003a58e2003c0011cea4c9c1998377000601cc02080430032) (ReplayFast.packedGroup 0 0x2e000400180050bca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38264 : (runProg 6 (evenMask 217) (s38264,get4 s38264 0) p38264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z7006,(R u1 Z3 1)⟩,⟨(R u79 Z793 79),Z4712,(R Z7730 u118 118),(R u79 Z793 79)⟩,⟨Z1912,Z5649,Z1912,Z1912⟩,⟨(R u113 Z2634 113),(R Z6354 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z218,Z3725,(R Z7170 u118 118),Z218⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z4889,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2109,Z5831,Z2109,Z2109⟩,⟨(R u49 Z2927 49),Z6567,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4004,(R (R Z7290 u82 82) u118 118),(R u1 Z408 1)⟩,⟨Z1363,(R Z5038 u76 76),Z1363,Z1363⟩,⟨(R u44 Z2248 44),Z5984,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3106,(R Z6734 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z690,Z4362,(R (R Z7532 u88 88) u104 104),Z690⟩,⟨Z1542,Z5187,Z1542,Z1542⟩,⟨(R Z2400 u102 102),Z6159,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3256 127),Z6844,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,(R Z7036 u118 118),(R u65 Z28 65)⟩,⟨(R u20 Z926 20),(R Z4749 u76 76),Z7765,(R u20 Z926 20)⟩,⟨(R u38 Z1933 38),Z5696,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2707 49),(R (R Z6396 u88 88) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3764,(R (R Z7204 u82 82) u88 88),(R u86 Z276 86)⟩,⟨(R Z1180 u88 88),(R Z4909 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2137 44),Z5848,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2986,Z6607,Z2986,Z2986⟩⟩,⟨⟨Z459,(R Z4062 u76 76),Z7340,Z459⟩,⟨Z1400,(R Z5054 u76 76),Z1400,Z1400⟩,⟨Z2319,Z6032,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z716,Z4500,(R Z7561 u88 88),Z716⟩,⟨Z1629,Z5457,Z1629,Z1629⟩,⟨(R Z2504 u104 104),(R Z6199 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3273 63),(R Z6879 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R Z7085 u88 88),(R u65 Z65 65)⟩,⟨(R u20 Z978 20),Z4808,(R (R Z7828 u104 104) u118 118),(R u20 Z978 20)⟩,⟨Z1977,Z5734,Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6460,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3843,(R (R Z7231 u82 82) u104 104),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R Z4963 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2153,Z5864,Z2153,Z2153⟩,⟨(R u90 Z3006 90),(R (R Z6647 u104 104) u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4110 u76 76),(R (R Z7409 u88 88) u118 118),(R u15 Z518 15)⟩,⟨Z1469,Z5134,Z1469,Z1469⟩,⟨Z2352,Z6088,Z2352,Z2352⟩,⟨Z3200,(R Z6795 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z739 15),Z4552,Z7648,(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5491,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z6234,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z6914 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,Z7117,(R u65 Z129 65)⟩,⟨Z1023,Z4855,Z1023,Z1023⟩,⟨(R u38 Z2033 38),Z5751,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2879,Z6523,Z2879,Z2879⟩⟩,⟨⟨Z373,Z3875,(R (R Z7255 u82 82) u118 118),Z373⟩,⟨(R u90 Z1320 90),(R Z5004 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2185 u108 108),Z5915,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3056 127),(R Z6704 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4184,(R Z7508 u88 88),(R u15 Z619 15)⟩,⟨Z1516,Z5170,Z1516,Z1516⟩,⟨(R u38 Z2368 38),Z6123,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3235 63),Z6823,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4664,(R Z7685 u118 118),(R u79 Z757 79)⟩,⟨Z1808,Z5596,Z1808,Z1808⟩,⟨(R u49 Z2550 49),Z6264,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3413,(R (R Z6957 u88 88) u118 118),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,Z7013,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4724,Z7742,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),Z5656,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u20 Z2660 20),(R Z6364 u88 88),(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R Z7176 u82 82),(R u65 Z227 65)⟩,⟨Z1129,Z4893,Z1129,Z1129⟩,⟨Z2115,Z5835,Z2115,Z2115⟩,⟨(R u113 Z2943 113),(R Z6574 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4020,(R Z7308 u88 88),(R u1 Z424 1)⟩,⟨Z1370,(R Z5042 u76 76),Z1370,Z1370⟩,⟨(R u44 Z2255 44),Z5999,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3115,(R Z6741 u104 104),Z3115,Z3115⟩⟩,⟨⟨Z695,Z4442,(R Z7540 u88 88),Z695⟩,⟨(R u86 Z1546 86),Z5191,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6166,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6856 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z7042 u82 82),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z4757,(R Z7792 u118 118),(R Z964 u84 84)⟩,⟨(R u38 Z1937 38),Z5704,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2743 113),Z6402,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3793,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u86 Z287 86)⟩,⟨(R u20 Z1189 20),(R Z4915 u76 76),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2141,Z5852,Z2141,Z2141⟩,⟨(R Z2990 u26 26),Z6619,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4076 u76 76),Z7352,(R Z482 u26 26)⟩,⟨Z1404,Z5091,Z1404,Z1404⟩,⟨Z2329,Z6056,Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R Z6763 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z720,Z4527,(R Z7565 u88 88),Z720⟩,⟨(R Z1653 u88 88),Z5461,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2515 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),(R Z6887 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3620,(R Z7092 u88 88),(R Z87 u82 82)⟩,⟨(R u20 Z982 20),Z4812,(R Z7838 u118 118),(R u20 Z982 20)⟩,⟨Z2001,Z5738,Z2001,Z2001⟩,⟨(R u127 Z2841 127),Z6471,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3849,(R Z7237 u82 82),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),(R Z4984 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2167,Z5868,Z2167,Z2167⟩,⟨(R u90 Z3010 90),Z6659,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4116 u76 76),(R Z7493 u88 88),(R u79 Z551 79)⟩,⟨Z1490,Z5141,Z1490,Z1490⟩,⟨(R u38 Z2356 38),(R Z6096 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3209,(R (R Z6799 u88 88) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z744 79),Z4634,(R Z7660 u104 104),(R u79 Z744 79)⟩,⟨(R u100 Z1753 100),Z5496,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2538 113),Z6244,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3341,(R Z6925 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3682,Z7133,(R u20 Z147 20)⟩,⟨(R Z1048 u22 22),Z4876,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2040,Z5819,Z2040,Z2040⟩,⟨Z2883,Z6539,Z2883,Z2883⟩⟩,⟨⟨Z377,Z3879,(R (R Z7263 u82 82) u118 118),Z377⟩,⟨(R u90 Z1327 90),(R Z5008 u76 76),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2191 44),Z5955,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3063 127),(R Z6714 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4326,(R (R Z7515 u88 88) u104 104),(R u79 Z645 79)⟩,⟨Z1530,Z5174,Z1530,Z1530⟩,⟨Z2380,Z6131,Z2380,Z2380⟩,⟨(R u63 Z3241 63),Z6828,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4676,Z7691,(R u15 Z761 15)⟩,⟨(R u100 Z1854 100),Z5605,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2575 113),Z6272,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,Z6974,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3514,(R Z7019 u104 104),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4739 u76 76),(R Z7750 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1925 38),Z5661,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u100 Z2681 100),(R (R Z6374 u88 88) u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3741,(R Z7184 u82 82),(R u65 Z238 65)⟩,⟨Z1153,Z4898,Z1153,Z1153⟩,⟨Z2122,Z5839,Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z6580,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4032,(R (R Z7313 u88 88) u104 104),(R u65 Z440 65)⟩,⟨Z1382,(R Z5046 u76 76),Z1382,Z1382⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6008,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R Z3121 u108 108),Z6747,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z706,Z4454,(R Z7545 u88 88),Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5441,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6178 u82 82) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6863 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R Z7049 u82 82),(R u1 Z38 1)⟩,⟨Z969,Z4765,(R (R Z7801 u104 104) u118 118),Z969⟩,⟨(R u38 Z1941 38),Z5725,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2755,Z6412,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z305 15),Z3823,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u15 Z305 15)⟩,⟨(R u20 Z1199 20),(R Z4920 u76 76),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2145,Z5856,Z2145,Z2145⟩,⟨(R u90 Z2995 90),Z6628,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4096 u76 76),(R Z7360 u118 118),(R u90 Z491 90)⟩,⟨(R u20 Z1414 20),Z5099,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2343,Z6067,Z2343,Z2343⟩,⟨Z3175,Z6771,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z726 15),Z4532,Z7633,(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),Z5483,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2526 113),(R Z6212 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3297 127),Z6898,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,Z7108,(R u1 Z104 1)⟩,⟨(R u20 Z986 20),Z4841,(R Z7849 u118 118),(R u20 Z986 20)⟩,⟨Z2019,Z5742,Z2019,Z2019⟩,⟨(R u127 Z2850 127),(R Z6488 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3860,(R Z7242 u82 82),(R u79 Z346 79)⟩,⟨Z1273,(R Z4990 u76 76),Z1273,Z1273⟩,⟨Z2171,Z5872,Z2171,Z2171⟩,⟨(R u63 Z3024 63),(R Z6668 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4148,(R Z7498 u88 88),(R Z562 u76 76)⟩,⟨Z1495,Z5145,Z1495,Z1495⟩,⟨Z2360,Z6108,Z2360,Z2360⟩,⟨(R Z3225 u118 118),(R (R Z6804 u88 88) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z748 79),Z4642,(R Z7669 u104 104),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),Z5502,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2542 49),Z6250,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3370,(R Z6947 u88 88),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3689,(R Z7150 u118 118),(R u100 Z174 100)⟩,⟨(R u86 Z1057 86),Z4880,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2050,Z5823,Z2050,Z2050⟩,⟨(R (R Z2907 u88 88) u118 118),Z6547,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z390,Z3884,(R (R Z7270 u82 82) u118 118),Z390⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5029 u76 76),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2236 u108 108),(R Z5962 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3083 44),Z6720,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4344,(R Z7521 u88 88),(R u79 Z656 79)⟩,⟨(R u86 Z1534 86),Z5178,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2387,Z6139,Z2387,Z2387⟩,⟨(R u127 Z3248 127),Z6833,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4684,(R Z7705 u104 104),(R u15 Z765 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5628,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2598 49),Z6283,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3454,Z6988,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,Z7031,(R u65 Z24 65)⟩,⟨Z917,(R Z4745 u76 76),Z7755,Z917⟩,⟨(R u38 Z1929 38),Z5689,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u100 Z2690 100),(R Z6380 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z249,Z3760,(R (R Z7188 u82 82) u88 88),Z249⟩,⟨Z1168,Z4902,Z1168,Z1168⟩,⟨Z2133,Z5843,Z2133,Z2133⟩,⟨Z2961,(R Z6595 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),Z4040,(R (R Z7318 u88 88) u118 118),(R u65 Z449 65)⟩,⟨Z1392,(R Z5050 u76 76),Z1392,Z1392⟩,⟨Z2313,(R Z6024 u118 118),Z2313,Z2313⟩,⟨(R u63 Z3127 63),(R Z6752 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z712,Z4468,(R (R (R Z7550 u88 88) u104 104) u118 118),Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5450,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2478,(R Z6192 u82 82),Z2478,Z2478⟩,⟨(R u63 Z3269 63),(R Z6868 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R Z7054 u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z974 20),Z4802,(R Z7819 u104 104),(R u20 Z974 20)⟩,⟨(R u38 Z1945 38),Z5729,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R Z2775 u22 22),Z6448,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z315 15),Z3830,(R Z7227 u82 82),(R u15 Z315 15)⟩,⟨Z1235,(R Z4959 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2149 44),Z5860,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3002,(R Z6639 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u90 Z504 90),(R Z4105 u76 76),(R Z7380 u104 104),(R u90 Z504 90)⟩,⟨(R u90 Z1433 90),Z5125,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2348,(R Z6075 u104 104),Z2348,Z2348⟩,⟨Z3196,(R Z6777 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z732 15),Z4542,(R Z7641 u118 118),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5487,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z6227 u82 82) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3316,(R Z6906 u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,Z7112,(R u65 Z118 65)⟩,⟨(R u20 Z990 20),Z4851,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2027 u104 104),Z5747,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2871,Z6496,Z2871,Z2871⟩⟩,⟨⟨Z365,Z3866,(R Z7247 u82 82),Z365⟩,⟨Z1287,(R Z4998 u76 76),Z1287,Z1287⟩,⟨Z2181,(R Z5899 u88 88),Z2181,Z2181⟩,⟨(R u127 Z3045 127),(R Z6693 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u44 Z584 44),Z4172,(R Z7503 u88 88),(R u44 Z584 44)⟩,⟨Z1500,Z5166,Z1500,Z1500⟩,⟨Z2364,(R Z6116 u88 88),Z2364,Z2364⟩,⟨(R Z3229 u118 118),Z6818,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z752 79),Z4656,Z7677,(R u79 Z752 79)⟩,⟨(R u100 Z1797 100),Z5506,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2546 49),Z6256,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,(R (R Z6952 u88 88) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3699,Z7159,(R u1 Z199 1)⟩,⟨Z1075,Z4885,Z1075,Z1075⟩,⟨Z2104,Z5827,Z2104,Z2104⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z6562 u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3980,(R (R (R Z7276 u82 82) u104 104) u118 118),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5033 u76 76),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2241,Z5968,Z2241,Z2241⟩,⟨(R u44 Z3091 44),Z6727,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z660 79),Z4354,(R Z7528 u88 88),(R u79 Z660 79)⟩,⟨(R u90 Z1538 90),Z5182,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2396 u102 102),Z6147,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3252 127),Z6838,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4694,(R Z7714 u104 104),(R u79 Z786 79)⟩,⟨Z1871,Z5639,Z1871,Z1871⟩,⟨(R u113 Z2623 113),Z6290,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,Z6997,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R Z7009 u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z794 79),Z4714,Z7733,(R u79 Z794 79)⟩,⟨Z1913,Z5650,Z1913,Z1913⟩,⟨(R u113 Z2635 113),(R Z6358 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3726,Z7171,(R u65 Z221 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z4890,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2110,Z5832,Z2110,Z2110⟩,⟨(R u49 Z2930 49),Z6568,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4006,(R Z7291 u82 82),(R u1 Z414 1)⟩,⟨Z1364,(R Z5039 u76 76),Z1364,Z1364⟩,⟨(R u44 Z2249 44),Z5991,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3108,Z6736,Z3108,Z3108⟩⟩,⟨⟨Z692,Z4366,(R Z7533 u88 88),Z692⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5188,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2401,(R Z6162 u118 118),Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z6845,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3557,(R Z7037 u82 82),(R u65 Z29 65)⟩,⟨Z937,(R Z4750 u76 76),(R Z7766 u118 118),Z937⟩,⟨(R u38 Z1934 38),Z5700,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2719 49),(R Z6398 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3767,(R (R Z7205 u82 82) u88 88),(R u86 Z281 86)⟩,⟨Z1181,(R Z4910 u76 76),Z1181,Z1181⟩,⟨(R u44 Z2138 44),Z5849,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2987 u26 26),Z6608,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z470,(R Z4064 u76 76),(R Z7341 u118 118),Z470⟩,⟨Z1401,(R Z5055 u76 76),Z1401,Z1401⟩,⟨Z2326,(R Z6035 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z6760 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z717,Z4521,(R (R Z7562 u88 88) u118 118),Z717⟩,⟨Z1630,Z5458,Z1630,Z1630⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6200 u82 82),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3274 63),Z6880,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R Z7087 u88 88),(R u65 Z66 65)⟩,⟨(R u20 Z979 20),Z4809,(R (R Z7830 u104 104) u118 118),(R u20 Z979 20)⟩,⟨Z1978,Z5735,Z1978,Z1978⟩,⟨(R u127 Z2834 127),Z6464,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3845,(R Z7234 u82 82),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R Z4964 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2154,Z5865,Z2154,Z2154⟩,⟨(R u90 Z3007 90),(R (R Z6648 u104 104) u118 118),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4112 u76 76),(R Z7489 u88 88),(R u15 Z519 15)⟩,⟨Z1470,Z5135,Z1470,Z1470⟩,⟨(R u38 Z2353 38),Z6091,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3201,(R Z6796 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z741 15),Z4624,Z7649,(R u15 Z741 15)⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨(R u113 Z2535 113),(R Z6238 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R (R Z6915 u82 82) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,Z7129,(R u65 Z130 65)⟩,⟨(R Z1044 u22 22),Z4856,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u38 Z2034 38),Z5752,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2880,(R Z6527 u118 118),Z2880,Z2880⟩⟩,⟨⟨Z374,Z3876,(R Z7256 u82 82),Z374⟩,⟨(R u90 Z1321 90),(R Z5005 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2186 u108 108),Z5931,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3057 127),Z6707,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4188,(R Z7509 u88 88),(R u15 Z621 15)⟩,⟨(R u90 Z1527 90),Z5171,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2375,Z6124,Z2375,Z2375⟩,⟨(R u63 Z3237 63),Z6825,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z758,Z4668,(R Z7687 u118 118),Z758⟩,⟨Z1817,Z5601,Z1817,Z1817⟩,⟨(R u49 Z2551 49),(R Z6266 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,(R Z6958 u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R Z7014 u118 118),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4733 u76 76),Z7744,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),Z5657,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u20 Z2665 20),(R Z6368 u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R Z7177 u82 82),(R u65 Z232 65)⟩,⟨Z1130,Z4894,Z1130,Z1130⟩,⟨Z2116,Z5836,Z2116,Z2116⟩,⟨(R u113 Z2946 113),(R Z6575 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4022,(R Z7310 u88 88),(R u1 Z426 1)⟩,⟨Z1371,(R Z5043 u76 76),Z1371,Z1371⟩,⟨(R u44 Z2258 44),Z6000,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3118 u108 108),Z6742,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z696,Z4444,(R Z7542 u88 88),Z696⟩,⟨Z1553,Z5192,Z1553,Z1553⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6168,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z6859,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R Z7043 u82 82),(R u65 Z34 65)⟩,⟨(R Z965 u84 84),Z4761,(R Z7797 u104 104),(R Z965 u84 84)⟩,⟨(R u38 Z1938 38),Z5705,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2744 113),Z6404,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3794,(R (R Z7209 u82 82) u88 88),(R u86 Z290 86)⟩,⟨Z1190,(R Z4917 u76 76),Z1190,Z1190⟩,⟨Z2142,Z5853,Z2142,Z2142⟩,⟨(R Z2991 u26 26),Z6620,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4080 u76 76),Z7354,(R Z483 u26 26)⟩,⟨(R u20 Z1411 20),Z5094,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2338,Z6062,Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R Z6765 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z721,Z4528,(R (R Z7566 u88 88) u118 118),Z721⟩,⟨(R Z1654 u88 88),Z5462,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2518 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),Z6889,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R (R Z7093 u88 88) u118 118),Z88⟩,⟨(R u20 Z983 20),Z4827,Z7839,(R u20 Z983 20)⟩,⟨Z2002,Z5739,Z2002,Z2002⟩,⟨(R u127 Z2846 127),Z6472,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3854,(R Z7238 u82 82),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),(R Z4987 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2168,Z5869,Z2168,Z2168⟩,⟨(R u90 Z3011 90),Z6660,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4120 u76 76),(R (R Z7494 u88 88) u104 104),(R u79 Z555 79)⟩,⟨Z1491,Z5142,Z1491,Z1491⟩,⟨(R u38 Z2357 38),Z6100,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3215,(R Z6800 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z745 79),Z4636,Z7664,(R u79 Z745 79)⟩,⟨(R Z1763 u102 102),Z5497,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2539 113),Z6246,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3352,Z6929,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3684,(R Z7135 u118 118),(R u20 Z155 20)⟩,⟨(R u86 Z1051 86),Z4877,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u38 Z2044 38),Z5820,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2884,Z6540,Z2884,Z2884⟩⟩,⟨⟨Z378,Z3880,(R (R Z7265 u82 82) u104 104),Z378⟩,⟨(R u90 Z1330 90),(R Z5009 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2193 44),Z5956,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3068,Z6715,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),Z4328,(R Z7518 u88 88),(R u79 Z646 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5175,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2381,Z6132,Z2381,Z2381⟩,⟨(R u63 Z3242 63),Z6829,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4678,Z7693,(R u15 Z762 15)⟩,⟨(R u100 Z1860 100),Z5606,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6278,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3437,(R Z6975 u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R (R Z7020 u104 104) u118 118),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4740 u76 76),(R Z7751 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1926 38),Z5662,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2684,(R (R Z6375 u88 88) u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R Z7185 u82 82),(R u65 Z239 65)⟩,⟨Z1154,Z4899,Z1154,Z1154⟩,⟨Z2125,Z5840,Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z6587,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4034,(R Z7314 u88 88),(R u65 Z441 65)⟩,⟨Z1388,(R Z5047 u76 76),Z1388,Z1388⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6015,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R Z3122 u108 108),(R Z6748 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z707,Z4458,(R (R Z7546 u88 88) u104 104),Z707⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5442,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6865 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R Z7050 u82 82),(R u1 Z39 1)⟩,⟨(R u20 Z971 20),Z4766,(R Z7813 u118 118),(R u20 Z971 20)⟩,⟨(R u38 Z1942 38),Z5726,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2761 38),Z6416,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3826,(R (R Z7214 u82 82) u88 88),(R u15 Z308 15)⟩,⟨(R u20 Z1200 20),(R Z4953 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2146,Z5857,Z2146,Z2146⟩,⟨Z2997,(R Z6630 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z492,(R Z4098 u76 76),(R Z7370 u104 104),Z492⟩,⟨(R u90 Z1421 90),Z5100,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2344,Z6068,Z2344,Z2344⟩,⟨Z3177,(R Z6772 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z727 15),Z4536,Z7635,(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5484,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6219 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),(R Z6899 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,Z7109,(R u65 Z115 65)⟩,⟨(R u20 Z987 20),Z4845,(R Z7852 u118 118),(R u20 Z987 20)⟩,⟨Z2022,Z5744,Z2022,Z2022⟩,⟨(R u127 Z2852 127),Z6490,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,Z3861,(R Z7244 u82 82),Z349⟩,⟨Z1274,(R Z4991 u76 76),Z1274,Z1274⟩,⟨Z2172,Z5883,Z2172,Z2172⟩,⟨(R u63 Z3025 63),Z6670,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z579,Z4160,(R (R Z7499 u88 88) u118 118),Z579⟩,⟨Z1496,Z5146,Z1496,Z1496⟩,⟨Z2361,Z6110,Z2361,Z2361⟩,⟨Z3226,(R Z6805 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z749 79),Z4644,(R Z7670 u104 104),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),Z5503,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2543 49),Z6251,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,(R Z6949 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3690,(R Z7155 u104 104),(R u100 Z180 100)⟩,⟨(R u86 Z1058 86),Z4881,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2055 u36 36),Z5824,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6548,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R Z400 u88 88),Z3885,(R (R Z7272 u82 82) u104 104),(R Z400 u88 88)⟩,⟨(R u90 Z1337 90),(R Z5030 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2237 u108 108),(R Z5963 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3085 44),Z6721,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z657 79),Z4346,(R Z7523 u88 88),(R u79 Z657 79)⟩,⟨(R u86 Z1535 86),Z5179,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2390,Z6140,Z2390,Z2390⟩,⟨(R u127 Z3249 127),Z6835,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4686,Z7706,(R u15 Z766 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5630,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2610 49),(R Z6286 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,Z6989,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R Z7032 u118 118),(R u65 Z25 65)⟩,⟨(R u20 Z922 20),(R Z4746 u76 76),(R Z7757 u118 118),(R u20 Z922 20)⟩,⟨(R u38 Z1930 38),Z5690,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2695 u84 84),(R Z6387 u88 88),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u38 Z260 38),Z3761,(R (R Z7195 u82 82) u104 104),(R u38 Z260 38)⟩,⟨(R Z1176 u88 88),Z4903,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,Z5844,Z2134,Z2134⟩,⟨Z2965,Z6600,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),Z4044,(R Z7319 u88 88),(R u65 Z450 65)⟩,⟨Z1393,(R Z5051 u76 76),Z1393,Z1393⟩,⟨Z2316,Z6027,Z2316,Z2316⟩,⟨(R u63 Z3128 63),(R Z6753 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z713,Z4472,(R (R Z7551 u88 88) u104 104),Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5452,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6194 u82 82),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3270 63),Z6871,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R Z7082 u88 88),(R u1 Z45 1)⟩,⟨(R u20 Z975 20),Z4805,(R Z7820 u104 104),(R u20 Z975 20)⟩,⟨(R u38 Z1946 38),Z5730,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2806,Z6454,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z317 15),Z3831,(R Z7228 u82 82),(R u15 Z317 15)⟩,⟨Z1247,(R Z4960 u76 76),Z1247,Z1247⟩,⟨(R u44 Z2150 44),Z5861,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3003,(R Z6640 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R u90 Z505 90),(R Z4106 u76 76),(R (R Z7381 u104 104) u118 118),(R u90 Z505 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5130,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2349,(R Z6076 u104 104),Z2349,Z2349⟩,⟨Z3197,Z6789,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z734 15),Z4544,Z7644,(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5488,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),(R (R Z6228 u82 82) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z6907 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,Z7114,(R u65 Z126 65)⟩,⟨(R u20 Z992 20),Z4852,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z2028 u104 104),Z5748,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2872,Z6500,Z2872,Z2872⟩⟩,⟨⟨Z366,Z3868,(R Z7249 u82 82),Z366⟩,⟨(R u90 Z1315 90),(R Z4999 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2182,Z5903,Z2182,Z2182⟩,⟨(R u127 Z3049 127),(R Z6695 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4174,(R Z7504 u88 88),(R u44 Z585 44)⟩,⟨Z1503,Z5167,Z1503,Z1503⟩,⟨(R u38 Z2365 38),Z6118,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3232 63),Z6819,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4658,Z7682,(R u79 Z753 79)⟩,⟨(R u100 Z1798 100),Z5507,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2547 49),Z6258,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,(R Z6953 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3703,(R Z7161 u118 118),(R u1 Z200 1)⟩,⟨(R u86 Z1110 86),Z4886,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2105,Z5828,Z2105,Z2105⟩,⟨Z2912,(R Z6563 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3990,(R (R Z7277 u82 82) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1341,(R Z5034 u76 76),Z1341,Z1341⟩,⟨(R u44 Z2243 44),(R Z5974 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3093,Z6728,Z3093,Z3093⟩⟩,⟨⟨Z669,Z4356,(R (R Z7529 u88 88) u118 118),Z669⟩,⟨(R u90 Z1539 90),Z5183,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2397,Z6148,Z2397,Z2397⟩,⟨(R u127 Z3253 127),Z6840,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4696,(R (R Z7716 u104 104) u118 118),(R u79 Z787 79)⟩,⟨(R u38 Z1873 38),Z5643,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2624 113),Z6292,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3462,Z6998,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7010,(R u1 Z5 1)⟩,⟨(R Z810 u76 76),Z4716,Z7740,(R Z810 u76 76)⟩,⟨Z1917,Z5652,Z1917,Z1917⟩,⟨(R u113 Z2636 113),(R Z6362 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3729,(R Z7172 u118 118),(R u65 Z225 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z4891,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2112,Z5833,Z2112,Z2112⟩,⟨(R u49 Z2932 49),Z6571,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4008,(R (R Z7292 u82 82) u118 118),(R u1 Z415 1)⟩,⟨Z1366,(R Z5040 u76 76),Z1366,Z1366⟩,⟨(R u44 Z2252 44),Z5992,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3110,Z6737,Z3110,Z3110⟩⟩,⟨⟨Z693,Z4428,(R Z7536 u88 88),Z693⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5189,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6163 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6846 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3560,(R (R Z7039 u82 82) u88 88),(R u65 Z30 65)⟩,⟨Z960,Z4753,(R Z7768 u118 118),Z960⟩,⟨(R u38 Z1935 38),Z5702,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2738 113),(R Z6399 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z284,Z3773,(R (R Z7206 u82 82) u88 88),Z284⟩,⟨(R u20 Z1187 20),(R Z4913 u76 76),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u44 Z2139 44),Z5850,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2988 u26 26),Z6615,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z472,(R Z4070 u76 76),Z7343,Z472⟩,⟨(R u20 Z1402 20),(R Z5056 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2327,Z6038,Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R Z6761 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z718,Z4524,(R Z7563 u88 88),Z718⟩,⟨Z1631,Z5459,Z1631,Z1631⟩,⟨(R u49 Z2509 49),(R Z6203 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z6881 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R (R Z7088 u88 88) u104 104),(R u65 Z68 65)⟩,⟨(R u20 Z980 20),Z4810,(R Z7831 u104 104),(R u20 Z980 20)⟩,⟨Z1989,Z5736,Z1989,Z1989⟩,⟨(R u127 Z2837 127),(R Z6467 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3847,(R Z7235 u82 82),(R u79 Z334 79)⟩,⟨(R u90 Z1262 90),(R Z4965 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2155,Z5866,Z2155,Z2155⟩,⟨Z3008,(R Z6651 u104 104),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z531 15),(R Z4113 u76 76),(R Z7491 u88 88),(R u15 Z531 15)⟩,⟨Z1471,Z5136,Z1471,Z1471⟩,⟨Z2354,Z6092,Z2354,Z2354⟩,⟨Z3202,(R Z6797 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z742 79),Z4628,(R Z7650 u118 118),(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),Z5493,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2536 113),(R Z6240 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,(R Z6916 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3677,(R Z7130 u104 104),Z139⟩,⟨(R Z1045 u22 22),Z4857,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2038,Z5817,Z2038,Z2038⟩,⟨Z2881,Z6535,Z2881,Z2881⟩⟩,⟨⟨Z375,Z3877,(R Z7257 u82 82),Z375⟩,⟨(R u90 Z1324 90),(R Z5006 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2188 u108 108),Z5939,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6711 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4318,(R (R Z7510 u88 88) u118 118),(R u15 Z622 15)⟩,⟨(R u86 Z1528 86),Z5172,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2377,Z6128,Z2377,Z2377⟩,⟨(R u63 Z3238 63),Z6826,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4672,Z7689,(R u15 Z759 15)⟩,⟨(R u100 Z1847 100),Z5603,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2569 113),(R Z6268 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3418,Z6968,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,Z7015,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4736 u76 76),(R Z7746 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),Z5659,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2668 u36 36),(R Z6371 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R Z7178 u82 82),(R u65 Z233 65)⟩,⟨Z1136,Z4895,Z1136,Z1136⟩,⟨Z2119,Z5837,Z2119,Z2119⟩,⟨(R u113 Z2947 113),(R Z6576 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4024,(R Z7311 u88 88),(R u65 Z434 65)⟩,⟨Z1375,(R Z5044 u76 76),Z1375,Z1375⟩,⟨(R u44 Z2261 44),(R Z6003 u104 104),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3119,Z6744,Z3119,Z3119⟩⟩,⟨⟨Z697,Z4446,(R Z7543 u88 88),Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5432,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),Z6860,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z35,Z3577,(R Z7045 u82 82),Z35⟩,⟨(R Z966 u84 84),Z4762,(R Z7799 u104 104),(R Z966 u84 84)⟩,⟨(R u38 Z1939 38),Z5706,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2745 113),Z6410,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3797,(R (R Z7211 u82 82) u88 88),(R Z295 u102 102)⟩,⟨Z1191,(R Z4918 u76 76),Z1191,Z1191⟩,⟨Z2143,Z5854,Z2143,Z2143⟩,⟨Z2992,(R Z6623 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z484 u26 26),(R Z4092 u76 76),(R Z7355 u104 104),(R Z484 u26 26)⟩,⟨(R u20 Z1412 20),Z5095,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2339,Z6063,Z2339,Z2339⟩,⟨(R u127 Z3165 127),Z6767,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z722,Z4529,(R Z7615 u104 104),Z722⟩,⟨Z1655,Z5463,Z1655,Z1655⟩,⟨(R u49 Z2524 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),Z6891,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R Z7094 u88 88),(R u1 Z91 1)⟩,⟨(R u20 Z984 20),Z4836,(R Z7840 u118 118),(R u20 Z984 20)⟩,⟨Z2015,Z5740,Z2015,Z2015⟩,⟨(R u127 Z2847 127),Z6479,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3858,(R Z7239 u82 82),(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),(R Z4988 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2169,Z5870,Z2169,Z2169⟩,⟨Z3012,Z6663,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z556 79),Z4130,(R Z7495 u88 88),(R u79 Z556 79)⟩,⟨Z1493,Z5143,Z1493,Z1493⟩,⟨Z2358,(R Z6104 u82 82),Z2358,Z2358⟩,⟨Z3222,(R Z6802 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z746 79),Z4638,(R Z7665 u118 118),(R u79 Z746 79)⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R u113 Z2540 113),Z6247,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3355,(R Z6930 u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3686,Z7136,(R u20 Z158 20)⟩,⟨(R u86 Z1052 86),Z4878,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u38 Z2045 38),Z5821,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2885,(R Z6543 u104 104),Z2885,Z2885⟩⟩,⟨⟨Z379,Z3881,(R Z7266 u82 82),Z379⟩,⟨(R u90 Z1333 90),(R Z5010 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2229,Z5959,Z2229,Z2229⟩,⟨Z3071,(R Z6717 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),Z4338,(R Z7519 u88 88),(R u79 Z647 79)⟩,⟨(R u90 Z1532 90),Z5176,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2384,Z6136,Z2384,Z2384⟩,⟨(R u63 Z3244 63),Z6831,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4680,(R Z7695 u118 118),(R u15 Z763 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5607,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2594,Z6280,Z2594,Z2594⟩,⟨Z3451,Z6978,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R Z7021 u104 104),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4743 u76 76),(R (R Z7752 u104 104) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1927 38),Z5683,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u100 Z2685 100),(R (R Z6376 u88 88) u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z244,Z3758,(R (R Z7186 u82 82) u118 118),Z244⟩,⟨Z1155,Z4900,Z1155,Z1155⟩,⟨Z2130,Z5841,Z2130,Z2130⟩,⟨(R u113 Z2956 113),Z6588,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4036,(R Z7316 u88 88),(R u65 Z446 65)⟩,⟨Z1389,(R Z5048 u76 76),Z1389,Z1389⟩,⟨Z2295,Z6019,Z2295,Z2295⟩,⟨(R Z3123 u108 108),(R (R Z6750 u82 82) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z708,Z4460,(R (R Z7548 u88 88) u104 104),Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5443,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2454,(R Z6187 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R Z6866 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R (R Z7051 u82 82) u118 118),(R u1 Z41 1)⟩,⟨(R u20 Z972 20),Z4767,(R Z7815 u118 118),(R u20 Z972 20)⟩,⟨(R u38 Z1943 38),Z5727,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2764,(R Z6422 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z309 15),Z3827,(R (R Z7220 u82 82) u104 104),(R u15 Z309 15)⟩,⟨(R u20 Z1201 20),(R Z4955 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u44 Z2147 44),Z5858,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u90 Z2998 90),(R Z6631 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4100 u76 76),(R Z7375 u118 118),(R u90 Z495 90)⟩,⟨(R u90 Z1424 90),Z5101,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2345,Z6069,Z2345,Z2345⟩,⟨Z3194,Z6775,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z728 15),Z4538,(R Z7636 u104 104),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5485,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6223 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3299 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,Z7110,(R u65 Z116 65)⟩,⟨(R u20 Z988 20),Z4846,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R Z2024 u104 104),Z5745,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2855,Z6492,Z2855,Z2855⟩⟩,⟨⟨Z353,Z3863,(R Z7245 u82 82),Z353⟩,⟨Z1277,(R Z4995 u76 76),Z1277,Z1277⟩,⟨Z2179,(R Z5886 u82 82),Z2179,Z2179⟩,⟨(R u63 Z3036 63),Z6672,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4164,(R Z7501 u88 88),(R u44 Z580 44)⟩,⟨Z1497,Z5147,Z1497,Z1497⟩,⟨(R u38 Z2362 38),Z6112,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3227 u118 118),(R Z6811 u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z750 79),Z4646,(R (R Z7671 u104 104) u118 118),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),Z5504,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2544 49),Z6254,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3393,(R Z6950 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3696,(R (R Z7156 u104 104) u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1059 86),Z4882,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2083,Z5825,Z2083,Z2083⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6555,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R Z401 u104 104),Z3915,(R (R Z7274 u82 82) u104 104),(R Z401 u104 104)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5031 u76 76),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2238 u108 108),(R Z5964 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3086,Z6723,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),Z4348,(R (R Z7524 u88 88) u104 104),(R u79 Z658 79)⟩,⟨Z1536,Z5180,Z1536,Z1536⟩,⟨Z2393,(R Z6143 u104 104),Z2393,Z2393⟩,⟨(R u127 Z3250 127),Z6836,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4688,Z7708,(R u15 Z767 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5631,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u113 Z2621 113),(R Z6287 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,Z6993,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R Z7034 u118 118),(R u65 Z26 65)⟩,⟨(R u20 Z924 20),(R Z4747 u76 76),Z7758,(R u20 Z924 20)⟩,⟨(R u38 Z1931 38),Z5692,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2700,(R Z6391 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u38 Z262 38),Z3762,(R (R Z7202 u82 82) u88 88),(R u38 Z262 38)⟩,⟨(R Z1177 u88 88),(R Z4906 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z5846,Z2135,Z2135⟩,⟨Z2976,(R Z6603 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),Z4048,Z7333,(R u65 Z452 65)⟩,⟨Z1394,(R Z5052 u76 76),Z1394,Z1394⟩,⟨Z2317,Z6028,Z2317,Z2317⟩,⟨(R u63 Z3140 63),(R Z6754 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z714,Z4488,(R (R Z7555 u88 88) u118 118),Z714⟩,⟨Z1606,Z5453,Z1606,Z1606⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6195 u82 82),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3271 63),Z6873,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R Z7083 u88 88),(R u65 Z62 65)⟩,⟨(R u20 Z976 20),Z4806,(R (R Z7821 u104 104) u118 118),(R u20 Z976 20)⟩,⟨(R u38 Z1948 38),Z5731,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z2814 63),Z6455,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3832,(R Z7229 u82 82),(R u15 Z318 15)⟩,⟨Z1248,(R Z4961 u76 76),Z1248,Z1248⟩,⟨(R u44 Z2151 44),Z5862,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u90 Z3004 90),(R Z6643 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4107 u76 76),(R Z7395 u118 118),(R Z507 u76 76)⟩,⟨Z1452,Z5131,Z1452,Z1452⟩,⟨(R u38 Z2350 38),Z6080,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3198,(R Z6793 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z735 15),Z4548,(R Z7645 u104 104),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5489,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),(R Z6231 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,(R Z6909 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,Z7115,(R u65 Z127 65)⟩,⟨(R u20 Z995 20),Z4853,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2029,Z5749,Z2029,Z2029⟩,⟨Z2875,Z6512,Z2875,Z2875⟩⟩,⟨⟨Z369,Z3873,(R (R Z7250 u82 82) u104 104),Z369⟩,⟨(R u90 Z1317 90),(R Z5000 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2183 u108 108),Z5907,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3050 127),(R Z6696 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z586,Z4176,(R (R Z7505 u88 88) u104 104),Z586⟩,⟨Z1504,Z5168,Z1504,Z1504⟩,⟨(R u38 Z2366 38),Z6120,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3233 63),Z6821,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4660,(R Z7683 u118 118),(R u79 Z754 79)⟩,⟨(R u100 Z1799 100),Z5508,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2548 49),Z6260,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3399,(R Z6955 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3704,Z7162,(R u1 Z201 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4887,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2107,Z5829,Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R Z6564 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3992,(R Z7287 u82 82),(R (R Z405 u88 88) u104 104)⟩,⟨Z1343,(R Z5035 u76 76),Z1343,Z1343⟩,⟨(R u44 Z2245 44),Z5979,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3099,(R Z6729 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z671,Z4358,(R Z7530 u88 88),Z671⟩,⟨(R u86 Z1540 86),Z5185,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2398 u102 102),Z6155,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3254 127),(R Z6841 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4708,Z7722,(R u79 Z788 79)⟩,⟨Z1886,Z5647,Z1886,Z1886⟩,⟨(R u113 Z2632 113),Z6310,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,(R Z6999 u118 118),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,Z7012,(R u1 Z9 1)⟩,⟨Z811,Z4720,(R Z7741 u104 104),Z811⟩,⟨(R Z1918 u102 102),Z5655,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2647,(R Z6363 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R (R Z7174 u82 82) u88 88),(R u65 Z226 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z4892,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2113,Z5834,Z2113,Z2113⟩,⟨(R u113 Z2940 113),Z6572,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4018,(R Z7307 u88 88),(R u1 Z421 1)⟩,⟨Z1369,(R Z5041 u76 76),Z1369,Z1369⟩,⟨(R u44 Z2254 44),Z5996,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3112,Z6738,Z3112,Z3112⟩⟩,⟨⟨Z694,Z4440,(R (R Z7539 u88 88) u104 104),Z694⟩,⟨(R u90 Z1545 90),Z5190,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6164 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z6847,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,(R Z7041 u82 82),(R u65 Z31 65)⟩,⟨Z961,Z4756,(R Z7778 u104 104),Z961⟩,⟨(R u38 Z1936 38),Z5703,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2739 113),(R Z6400 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3774,(R (R Z7207 u82 82) u88 88),(R u86 Z285 86)⟩,⟨(R u20 Z1188 20),(R Z4914 u76 76),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u44 Z2140 44),Z5851,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2989 u26 26),Z6616,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4072 u76 76),(R Z7351 u118 118),(R Z480 u26 26)⟩,⟨(R u20 Z1403 20),Z5090,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2328,Z6040,Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z719,Z4526,(R (R Z7564 u88 88) u118 118),Z719⟩,⟨Z1644,Z5460,Z1644,Z1644⟩,⟨(R u49 Z2511 49),(R Z6204 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),Z6882,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R Z7091 u88 88),(R u65 Z70 65)⟩,⟨(R u20 Z981 20),Z4811,(R (R Z7832 u104 104) u118 118),(R u20 Z981 20)⟩,⟨Z1998,Z5737,Z1998,Z1998⟩,⟨(R u127 Z2840 127),(R Z6468 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3848,(R (R Z7236 u82 82) u118 118),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),(R Z4980 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2156,Z5867,Z2156,Z2156⟩,⟨(R u90 Z3009 90),(R Z6652 u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4114 u76 76),(R Z7492 u88 88),(R u79 Z550 79)⟩,⟨Z1478,Z5140,Z1478,Z1478⟩,⟨Z2355,(R Z6095 u118 118),Z2355,Z2355⟩,⟨Z3203,(R Z6798 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z743 79),Z4630,Z7651,(R u79 Z743 79)⟩,⟨(R u100 Z1752 100),Z5495,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2537 113),Z6242,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3335,(R Z6918 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3680,Z7131,Z141⟩,⟨(R Z1046 u22 22),Z4858,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2039,Z5818,Z2039,Z2039⟩,⟨Z2882,Z6536,Z2882,Z2882⟩⟩,⟨⟨Z376,Z3878,(R (R Z7258 u82 82) u104 104),Z376⟩,⟨(R u90 Z1326 90),(R Z5007 u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2189,(R Z5947 u118 118),Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z6712 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4322,(R Z7511 u88 88),(R u15 Z634 15)⟩,⟨Z1529,Z5173,Z1529,Z1529⟩,⟨Z2378,Z6130,Z2378,Z2378⟩,⟨(R u63 Z3239 63),(R Z6827 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4674,(R Z7690 u104 104),(R u15 Z760 15)⟩,⟨(R u100 Z1848 100),Z5604,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2570 113),Z6270,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3420,Z6972,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R Z7018 u104 104),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4738 u76 76),Z7747,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z5660,Z1923,Z1923⟩,⟨(R u100 Z2679 100),(R Z6372 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3739,(R (R Z7181 u82 82) u104 104),(R u65 Z237 65)⟩,⟨Z1151,Z4896,Z1151,Z1151⟩,⟨Z2121,Z5838,Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z6579,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4028,(R Z7312 u88 88),(R u65 Z437 65)⟩,⟨Z1376,(R Z5045 u76 76),Z1376,Z1376⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6007,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3120 u108 108),Z6745,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z702,Z4448,(R (R Z7544 u88 88) u118 118),Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5436,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R Z6861 u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R (R Z7046 u82 82) u104 104),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),Z4764,(R Z7800 u104 104),(R Z967 u84 84)⟩,⟨(R u38 Z1940 38),Z5707,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2750 u118 118),Z6411,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z300,Z3813,(R (R Z7212 u82 82) u88 88),Z300⟩,⟨Z1192,(R Z4919 u76 76),Z1192,Z1192⟩,⟨Z2144,Z5855,Z2144,Z2144⟩,⟨Z2994,(R Z6624 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R Z485 u26 26),(R Z4094 u76 76),Z7359,(R Z485 u26 26)⟩,⟨Z1413,Z5098,Z1413,Z1413⟩,⟨Z2342,Z6064,Z2342,Z2342⟩,⟨(R u127 Z3166 127),Z6769,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z723,Z4530,(R Z7630 u118 118),Z723⟩,⟨(R Z1656 u88 88),Z5481,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2525 113),(R Z6211 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),Z6893,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,Z7095,(R u1 Z92 1)⟩,⟨(R u20 Z985 20),Z4838,(R Z7842 u118 118),(R u20 Z985 20)⟩,⟨Z2016,Z5741,Z2016,Z2016⟩,⟨(R u127 Z2849 127),(R Z6487 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3859,(R (R Z7241 u82 82) u104 104),(R u79 Z344 79)⟩,⟨(R u90 Z1271 90),(R Z4989 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2170,Z5871,Z2170,Z2170⟩,⟨Z3018,(R Z6667 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),Z4140,(R Z7497 u88 88),(R u79 Z557 79)⟩,⟨Z1494,Z5144,Z1494,Z1494⟩,⟨(R u38 Z2359 38),Z6106,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3224 u118 118),(R Z6803 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4640,Z7666,(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),Z5499,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2541,Z6248,Z2541,Z2541⟩,⟨Z3359,Z6943,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3688,(R Z7145 u104 104),(R Z163 u36 36)⟩,⟨(R u86 Z1053 86),Z4879,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u38 Z2046 38),Z5822,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6544 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z380,Z3883,(R Z7269 u82 82),Z380⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5011 u76 76),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2230,Z5960,Z2230,Z2230⟩,⟨(R u44 Z3079 44),Z6719,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z648 79),Z4342,(R (R Z7520 u88 88) u118 118),(R u79 Z648 79)⟩,⟨(R u90 Z1533 90),Z5177,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2386,Z6138,Z2386,Z2386⟩,⟨(R u63 Z3247 63),(R Z6832 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4682,Z7697,(R u15 Z764 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5627,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u49 Z2597 49),Z6282,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,(R Z6980 u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,Z7024,(R u65 Z23 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4744 u76 76),(R Z7753 u104 104),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1928 38),Z5686,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u100 Z2687 100),(R Z6378 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z247,Z3759,(R Z7187 u82 82),Z247⟩,⟨Z1167,Z4901,Z1167,Z1167⟩,⟨Z2131,Z5842,Z2131,Z2131⟩,⟨(R u113 Z2958 113),Z6591,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4038,(R Z7317 u88 88),(R u65 Z447 65)⟩,⟨Z1390,(R Z5049 u76 76),Z1390,Z1390⟩,⟨Z2300,(R Z6023 u118 118),Z2300,Z2300⟩,⟨Z3124,(R Z6751 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z711,Z4464,(R (R Z7549 u88 88) u104 104),Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5447,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u44 Z2465 44),(R Z6188 u82 82),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3268 63),(R (R Z6867 u104 104) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R Z7052 u82 82),(R u1 Z43 1)⟩,⟨(R u20 Z973 20),Z4801,(R Z7817 u118 118),(R u20 Z973 20)⟩,⟨(R u38 Z1944 38),Z5728,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2767 38),Z6428,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z314 15),Z3829,(R (R Z7225 u82 82) u118 118),(R u15 Z314 15)⟩,⟨Z1202,(R Z4958 u76 76),Z1202,Z1202⟩,⟨(R u44 Z2148 44),Z5859,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u90 Z3001 90),(R Z6632 u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4104 u76 76),(R Z7379 u104 104),(R u90 Z502 90)⟩,⟨Z1427,Z5116,Z1427,Z1427⟩,⟨Z2347,Z6071,Z2347,Z2347⟩,⟨Z3195,Z6776,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z730 15),Z4540,Z7639,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5486,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3300 127),(R Z6905 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R Z7111 u104 104),(R u65 Z117 65)⟩,⟨(R u20 Z989 20),Z4848,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2025 u104 104),Z5746,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2859,Z6495,Z2859,Z2859⟩⟩,⟨⟨Z354,Z3864,(R (R Z7246 u82 82) u118 118),Z354⟩,⟨Z1280,(R Z4996 u76 76),Z1280,Z1280⟩,⟨Z2180,Z5891,Z2180,Z2180⟩,⟨(R u63 Z3037 63),Z6691,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4168,(R Z7502 u88 88),(R u44 Z581 44)⟩,⟨Z1499,Z5165,Z1499,Z1499⟩,⟨(R u38 Z2363 38),(R Z6114 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3228 u118 118),Z6815,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z751 79),Z4652,Z7674,(R u79 Z751 79)⟩,⟨(R u100 Z1796 100),Z5505,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2545 49),Z6255,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3394,(R Z6951 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z194,Z3697,(R Z7157 u104 104),Z194⟩,⟨Z1064,Z4883,Z1064,Z1064⟩,⟨Z2084,Z5826,Z2084,Z2084⟩,⟨(R (R Z2910 u88 88) u104 104),Z6559,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z3976 u76 76),(R (R Z7275 u82 82) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5032 u76 76),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2240 u108 108),Z5966,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3087 44),(R Z6724 u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z659 79),Z4350,(R Z7527 u88 88),(R u79 Z659 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5181,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R Z2395 u102 102),(R Z6144 u104 104),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3251 127),(R Z6837 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4692,(R Z7710 u118 118),(R u15 Z768 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5632,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u113 Z2622 113),(R Z6288 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,(R Z6994 u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3542,Z7035,(R u65 Z27 65)⟩,⟨(R u20 Z925 20),(R Z4748 u76 76),(R Z7764 u118 118),(R u20 Z925 20)⟩,⟨(R u38 Z1932 38),Z5694,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2706 49),(R (R Z6395 u88 88) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z275,Z3763,(R (R Z7203 u82 82) u88 88),Z275⟩,⟨(R Z1179 u88 88),(R Z4908 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,Z5847,Z2136,Z2136⟩,⟨Z2977,(R Z6604 u104 104),Z2977,Z2977⟩⟩,⟨⟨Z455,(R Z4052 u76 76),(R Z7336 u104 104),Z455⟩,⟨(R u20 Z1399 20),(R Z5053 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2318,Z6031,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z6756 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z715,Z4492,(R Z7556 u88 88),Z715⟩,⟨Z1627,Z5456,Z1627,Z1627⟩,⟨(R Z2503 u108 108),(R Z6196 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3272 63),Z6878,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R Z7084 u88 88),(R u65 Z63 65)⟩,⟨(R u20 Z977 20),Z4807,(R Z7827 u104 104),(R u20 Z977 20)⟩,⟨(R u38 Z1950 38),Z5732,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u63 Z2815 63),Z6456,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3842,(R Z7230 u82 82),(R u15 Z320 15)⟩,⟨(R Z1256 u26 26),(R Z4962 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2152 44),Z5863,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3005,(R Z6644 u104 104),Z3005,Z3005⟩⟩,⟨⟨Z512,(R Z4108 u76 76),(R Z7403 u88 88),Z512⟩,⟨Z1464,Z5132,Z1464,Z1464⟩,⟨Z2351,Z6087,Z2351,Z2351⟩,⟨Z3199,(R Z6794 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z737 15),Z4551,Z7646,(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5490,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),(R Z6232 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R (R Z6910 u82 82) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R Z7116 u118 118),(R u65 Z128 65)⟩,⟨(R u20 Z996 20),Z4854,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u38 Z2032 38),Z5750,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2878,Z6519,Z2878,Z2878⟩⟩,⟨⟨Z372,Z3874,(R Z7254 u82 82),Z372⟩,⟨(R u90 Z1318 90),(R Z5001 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2184 u108 108),Z5911,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3051 127),(R Z6703 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,Z4180,(R Z7506 u88 88),Z618⟩,⟨Z1510,Z5169,Z1510,Z1510⟩,⟨Z2367,Z6122,Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R Z6822 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4662,Z7684,(R u79 Z755 79)⟩,⟨(R u100 Z1800 100),Z5587,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2549 49),Z6262,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,(R Z6956 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3706,Z7169,(R u1 Z213 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z4888,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2108,Z5830,Z2108,Z2108⟩,⟨(R u49 Z2921 49),Z6566,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,Z4000,(R Z7289 u82 82),Z406⟩,⟨Z1345,(R Z5036 u76 76),Z1345,Z1345⟩,⟨(R u44 Z2246 44),Z5980,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3101,(R Z6731 u82 82),Z3101,Z3101⟩⟩,⟨⟨Z688,Z4360,(R Z7531 u88 88),Z688⟩,⟨(R u86 Z1541 86),Z5186,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2399 u102 102),Z6156,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3255 127),Z6842,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4710,(R Z7728 u118 118),(R u79 Z792 79)⟩,⟨Z1911,Z5648,Z1911,Z1911⟩,⟨(R u113 Z2633 113),(R Z6352 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,Z7000,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38264 ok38264)
