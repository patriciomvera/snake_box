import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s32806 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 8560036937906308562980) (lf 90117)) (node (lf 10773348923200854310916) (lf 105557411610640) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173196812426) (lf 9298023806540972556346) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091621) (lf 891816086688284732) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 756688309476966532) (lf 3441023) (lf 8707908131370195288106) (lf 756688309476966532)) (node (lf 7315234859) (lf 819738700165857304) (lf 7315234859) (lf 7315234859)) (node (lf 6241820755) (lf 9150666042126304673878) (lf 6241820755) (lf 6241820755)) (node (lf 16980549861) (lf 1099005860212703327) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182728842672787832836) (lf 107213658374184) (lf 8117513257211776352326) (lf 10182728842672787832836)) (node (lf 103366039732372) (lf 9298023790048298139676) (lf 103366039732372) (lf 103366039732372)) (node (lf 68725718605909) (lf 936853735249412108) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719037) (lf 8560181037701221892104) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663780156267462668) (lf 119859854393420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091067) (lf 981890277923356716) (lf 16980091067) (lf 16980091067)) (node (lf 7852564517) (lf 891817740720455718) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 8117459182130410602508) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3473751) (lf 8117459195324550135844) (lf 1335435)) (node (lf 1035920284480454790) (lf 963872580610506768) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 61028331806795) (lf 8043708263219759530048) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911055) (lf 945864779774967878) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 105564055535632) (lf 9003056040948131495986) (lf 13624500363)) (node (lf 59927477723149) (lf 927825091357147160) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704470319253) (lf 630578720997998600) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577650871) (lf 6051198663690790535176) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 116561319460908) (lf 8707854105766852788298) (lf 5838921751)) (node (lf 1107989974220161190) (lf 864783491727196200) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510733455517) (lf 860280997248581652) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138689183988937637950) (lf 8707908112678497615880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6936696433977169445004) (lf 1080981571400237142) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362575929) (lf 1117009263874179116) (lf 4362575929) (lf 4362575929)) (node (lf 15638257831) (lf 105014769418282) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 9003001976861882023948) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 7305757421183091310630) (lf 9463472261)) (node (lf 31338833158153) (lf 963883575726948368) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071971074416656526) (lf 963886874261880908) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1153054011731804368) (lf 1062960575552520266) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10470137988) (lf 89620398571544) (lf 990902974870536248) (lf 10470137988)) (node (lf 4362444817) (lf 8855419023669752184856) (lf 4362444817) (lf 4362444817)) (node (lf 135804116164807) (lf 909832137216704520) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284712) (lf 6936723444023752441864) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10330428900450345598984) (lf 136352529055790) (lf 9003074078436385194076) (lf 10330428900450345598984)) (node (lf 11511308769138242289688) (lf 7822284270745919422504) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 140752254009504) (lf 1044940126843371540) (lf 140752254009504) (lf 140752254009504)) (node (lf 8658034753) (lf 8117306059743079727116) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 981868287690473488) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511622) (lf 1116998268757737518) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 136905372803241) (lf 105015306289202) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424567) (lf 846758097833099284) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 7305757423382114566186) (lf 11208351879)) (node (lf 127554691563656) (lf 702645109854011416) (lf 127554691563656) (lf 127554691563656)) (node (lf 63228026216531) (lf 8043735292514105196622) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 1044950575089516626) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 89620667007004) (lf 8707773033276978577468) (lf 1204243)) (node (lf 12282388627) (lf 7084369465202851627036) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825607806998102042) (lf 860277698176778252) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 891787497708126216) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 107215269232704) (lf 12550643867) (lf 12550643867)) (node (lf 1548349) (lf 138546786975788) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 936853736860024868) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 846753699786588172) (lf 3350935) (lf 3350935))) (node (node (lf 12953329817) (lf 92364077334544) (lf 12953329817) (lf 12953329817)) (node (lf 1477237857751449608) (lf 954863182198439990) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16846250187) (lf 108864469516344) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 8117477200926966628372) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3457359) (lf 7674611236765148987428) (lf 155659)) (node (lf 1368103) (lf 117653515911184) (lf 1368103) (lf 1368103)) (node (lf 7315497035) (lf 8043744288718243676218) (lf 7315497035) (lf 7315497035)) (node (lf 138554573168874) (lf 990896933999181884) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 2885787659) (lf 89620666875920) (lf 8117459203021131530290) (lf 2885787659)) (node (lf 33538124898317) (lf 9150404799263056248856) (lf 33538124898317) (lf 33538124898317)) (node (lf 5704933397) (lf 105012488036360) (lf 5704933397) (lf 5704933397)) (node (lf 2023543) (lf 6051162634893771505672) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046451145187332) (lf 963877533915988008) (lf 8560280150977884684358) (lf 10182981046451145187332)) (node (lf 1098981675118133396) (lf 1080949679992700956) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 68725718605853) (lf 990896930777956364) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 8560199052099731406856) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186381) (lf 138551552344140) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472861) (lf 113254932774956) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638241445) (lf 936839988334166054) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 7674755338759085572108) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 8707773020082839044132) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 954868679756480528) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929432590) (lf 9298113881832055013440) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584161873) (lf 1044943972181205062) (lf 7584161873) (lf 7584161873))) (node (node (lf 42333143965709) (lf 116559171977232) (lf 936852081955274808) (lf 42333143965709)) (node (lf 3154485289) (lf 1080947480969445400) (lf 3154485289) (lf 3154485289)) (node (lf 134705007206549) (lf 738665112055087112) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926621122617) (lf 8559955857719852957704) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14429659287) (lf 136350381572140) (lf 8560235120479169036368) (lf 14429659287)) (node (lf 35737953558553) (lf 1116985074618040360) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353181) (lf 860290892853379092) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 666609714423037964) (lf 2105535) (lf 2105535))) (node (node (lf 8117414155484147122316) (lf 1080983770423492698) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922720) (lf 1117024657037197356) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577781927) (lf 909832139498405930) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 6272631656766815633428) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 9002956955159259398182) (lf 11074117765)) (node (lf 7046897705) (lf 1117009263874179088) (lf 7046897705) (lf 7046897705)) (node (lf 5436465229) (lf 1135023662652096588) (lf 5436465229) (lf 5436465229)) (node (lf 7852679251) (lf 945870283775557712) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239499) (lf 878304192119652376) (lf 1044949469739221048) (lf 3154239499)) (node (lf 7583834153) (lf 819740897712635932) (lf 7583834153) (lf 7583834153)) (node (lf 2040023) (lf 945860934235734024) (lf 2040023) (lf 2040023)) (node (lf 8389615675) (lf 6567806576947399835656) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520954912905) (lf 107214598144054) (lf 88520954912905) (lf 88520954912905)) (node (lf 67623924949035) (lf 1134999473396219944) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 1098983322371915796) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 6936723446222775697420) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564823) (lf 819740897712504848) (lf 1564823) (lf 1564823)) (node (lf 963883583311200390) (lf 1135039055815114798) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465768) (lf 909832140035276850) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3326265) (lf 1062930883168108564) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 8707709972986590625834) (lf 13356032135)) (node (lf 58827831894059) (lf 7084306412609045069848) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512451469814947858) (lf 9150548944137946316878) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 13724936103172250681444) (lf 1098993765584724050) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659219) (lf 878304192388087836) (lf 8707854098070271393852) (lf 10134659219)) (node (lf 133603213631667) (lf 8043600157037493141532) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733373595) (lf 860280996711710732) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 990866690986672136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627467) (lf 963875884313002048) (lf 12550627467) (lf 12550627467)) (node (lf 33539064438813) (lf 981884780365135916) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990851) (lf 990896932388569124) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 990868890009927692) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 100059182366736) (lf 319523) (lf 319523)) (node (lf 50032947060747) (lf 7896134305132256542774) (lf 50032947060747) (lf 50032947060747)) (node (lf 1941613) (lf 114362027737144) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 8117504222524730900500) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 846766893926121508) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 138546786975760) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6241787981) (lf 954868679756578880) (lf 6241787981) (lf 6241787981)) (node (lf 7584211023) (lf 1062954528037240892) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 2953076752) (lf 9002920932959310135346) (lf 9597722763)) (node (lf 3020201997) (lf 9150422813661565763608) (lf 3020201997) (lf 3020201997)) (node (lf 64327672045589) (lf 105015306608690) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 630578718380752904) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537345173) (lf 107214597963820) (lf 9003056051943247773766) (lf 10537345173)) (node (lf 65424767508531) (lf 7896134290838605381660) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718491165) (lf 1062954524816015372) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445872513900345000124) (lf 8707800026287440527368) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682645) (lf 1080977173353726030) (lf 121506840682645) (lf 121506840682645)) (node (lf 532543) (lf 136347495530540) (lf 532543) (lf 532543)) (node (lf 1099008067021611172) (lf 990883183862710310) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3440927) (lf 9002920912068589207564) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3178845) (lf 8707854084876131860516) (lf 2483101701)) (node (lf 3825541159) (lf 1116998268757737488) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967751) (lf 8855419045659984740416) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419347177) (lf 1098987168514957382) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 81000834017453136398098442) (lf 119859854393360) (lf 1062952873400696888) (lf 81000834017453136398098442)) (node (lf 4362461225) (lf 7896134288639582126104) (lf 4362461225) (lf 4362461225)) (node (lf 12618104422856248672278) (lf 765686709819359240) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 6272631650169745866760) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642887) (lf 105564055535662) (lf 9003056057440805912656) (lf 14429642887)) (node (lf 66524279136281) (lf 954855485616799784) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 909832138022010900) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 8707529812508821061644) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 1135039060579942512) (lf 221207) (lf 221207)) (node (lf 696397) (lf 1080963973643681838) (lf 696397) (lf 696397)) (node (lf 8121098345) (lf 945860936517435434) (lf 8121098345) (lf 8121098345)) (node (lf 3244337) (lf 7748380189865518874644) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 9002812842170206535722) (lf 1006706695)) (node (lf 128104447402149) (lf 1117010363385823248) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843434513) (lf 1135024762163740748) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 1044949475577888848) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 107212584878104) (lf 1098993765584617528) (lf 13892706439)) (node (lf 11216124835160998084624) (lf 963856087935975452) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 1745049) (lf 1044940126038065160) (lf 1745049) (lf 1745049)) (node (lf 16980599003) (lf 7674611221371986198536) (lf 16980599003) (lf 16980599003))) (node (node (lf 720660063086346376) (lf 1135014320695902262) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916399648923) (lf 105557411610668) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 860280998322323492) (lf 1892581) (lf 1892581)) (node (lf 2105585) (lf 7674611223571009454092) (lf 2105585) (lf 2105585))) (node (node (lf 2214830105) (lf 954848888546885648) (lf 2214830105) (lf 2214830105)) (node (lf 663623) (lf 9150422830154240180278) (lf 663623) (lf 663623)) (node (lf 7315742763) (lf 945860937054306354) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 7674737328758622568468) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2751602697) (lf 3391869) (lf 8560181056392919564330) (lf 2751602697)) (node (lf 102266058326154) (lf 819738698689380376) (lf 102266058326154) (lf 102266058326154)) (node (lf 133605361361107) (lf 9298276019115222040654) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712114419) (lf 1062970471157170268) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013723795) (lf 954870333855924252) (lf 8117477228414757322822) (lf 12013723795)) (node (lf 16443220147) (lf 7896044218846057807900) (lf 16443220147) (lf 16443220147)) (node (lf 138003407855771) (lf 105012756152332) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792886373586534460) (lf 7305757404690416893960) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 1116999922857476160) (lf 1286173) (lf 1286173)) (node (lf 68723839311917) (lf 102259682132012) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315726437) (lf 1062954526426628132) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 7453331359479384997900) (lf 3440913) (lf 3440913))) (node (node (lf 1368227) (lf 113254932512784) (lf 1368227) (lf 1368227)) (node (lf 12175328519691929477130) (lf 8043744286519220420662) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 68726792233005) (lf 120952655151160) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227975) (lf 8707809040083765051412) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 7305757420083579682852) (lf 1204359)) (node (lf 127005875314855) (lf 1080963973643681808) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241755149) (lf 1116998268757835840) (lf 6241755149) (lf 6241755149)) (node (lf 16175194347) (lf 909835982755938374) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476787339) (lf 13086605328) (lf 8707809056576439468082) (lf 11476787339)) (node (lf 7315234829) (lf 7822284261949826400280) (lf 7315234829) (lf 7315234829)) (node (lf 16443416787) (lf 127556167467103) (lf 16443416787) (lf 16443416787)) (node (lf 16577880279) (lf 7674476113383164837896) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822122132367603810436) (lf 107215269134380) (lf 9002947967751213940810) (lf 7822122132367603810436)) (node (lf 135801968418983) (lf 8855401011470265925660) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853205) (lf 860277698713649172) (lf 14832853205) (lf 14832853205)) (node (lf 1056863) (lf 9002956938666584981512) (lf 1056863) (lf 1056863))) (node (node (lf 103914386137229) (lf 1080980471888609364) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581247) (lf 981897974504865836) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 1062940778773078054) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 9002947933666353479692) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3318163) (lf 7305676356389798494246) (lf 106501)) (node (lf 57728185999399) (lf 119852807847952) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717199) (lf 963883575726948428) (lf 131405532717199) (lf 131405532717199)) (node (lf 9445818464107210014928) (lf 990902981514461258) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 85771370446980) (lf 138549404860432) (lf 1044943972181000248) (lf 85771370446980)) (node (lf 7583686673) (lf 8043735262827291246616) (lf 7583686673) (lf 7583686673)) (node (lf 14430134423) (lf 74773166489608) (lf 14430134423) (lf 14430134423)) (node (lf 141303956283625) (lf 8560027915313891016712) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31337759301653) (lf 116561319460910) (lf 9003002015344788996178) (lf 31337759301653)) (node (lf 66524279021593) (lf 9150404808059149271080) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810593) (lf 945860935041040404) (lf 1810593) (lf 1810593)) (node (lf 8658067577) (lf 6936714439023520940044) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 864774695634010128) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 954868679756480558) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 1062954526829281322) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277107) (lf 8707628896098669903892) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 936842186350592042) (lf 9597689991)) (node (lf 127554691580068) (lf 1117024657037197328) (lf 127554691580068) (lf 127554691580068)) (node (lf 16174948559) (lf 1117024657037197388) (lf 16174948559) (lf 16174948559)) (node (lf 16577880243) (lf 1098992671106433104) (lf 16577880243) (lf 16577880243))) (node (node (lf 2214731789) (lf 981891931351760920) (lf 8560181066288524214332) (lf 2214731789)) (node (lf 11289920815357227327522) (lf 1134992876326191132) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1794139) (lf 1098983321566609416) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 8117369107938839773192) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 954870335869190202) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 117653515911212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 860290893927120932) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 9002776796880513089548) (lf 3187075) (lf 3187075))) (node (node (lf 4362346521) (lf 92361929850896) (lf 4362346521) (lf 4362346521)) (node (lf 860241) (lf 8043645207327418089526) (lf 860241) (lf 860241)) (node (lf 15906726091) (lf 1062954527366152242) (lf 15906726091) (lf 15906726091)) (node (lf 3408193) (lf 8707754996888236507156) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92919001325701) (lf 3539325) (lf 8117504234619358806058) (lf 92919001325701)) (node (lf 1053944578863022218) (lf 1116976278525018136) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929188018558074372242) (lf 9150566961834990714964) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028053) (lf 1098999263142862940) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161436819) (lf 1116999920441557020) (lf 8117504250012521594950) (lf 14161436819)) (node (lf 12684927125) (lf 7600923335263932383260) (lf 12684927125) (lf 12684927125)) (node (lf 1126020867820175514) (lf 891817738975625228) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139105067180253) (lf 7453376393276635529224) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51131384569869) (lf 116561319460940) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559227) (lf 105558217064492) (lf 12953559227) (lf 12953559227)) (node (lf 7852630117) (lf 860280998456541222) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 8707709956493916209164) (lf 3293461) (lf 3293461))) (node (node (lf 10773096719422698307588) (lf 136347495268368) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129206509461643) (lf 864793388137316410) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016824881924623630434348) (lf 129749620613176) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3162443) (lf 9003001981259928535060) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 765702100364902436) (lf 155653)) (node (lf 11342749829) (lf 5100650512) (lf 11342749829) (lf 11342749829)) (node (lf 5436448843) (lf 963872580610654266) (lf 5436448843) (lf 5436448843)) (node (lf 1135039063399416036) (lf 909830485197799484) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 92369178402950) (lf 3506559) (lf 9003056036550084984874) (lf 92369178402950)) (node (lf 33538124898341) (lf 7600878297068635340824) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045651) (lf 9298239994716249522262) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549845) (lf 1099008064269221996) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182981046451145187346) (lf 878301994170105896) (lf 8560235114981610897478) (lf 10182981046451145187346)) (node (lf 134153036513444) (lf 927827290380402716) (lf 134153036513444) (lf 134153036513444)) (node (lf 51133398294557) (lf 936825694683004940) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653533) (lf 8707754990291166740488) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86322065875085) (lf 131954482479180) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 1080969471201902636) (lf 139100906021021) (lf 139100906021021)) (node (lf 827429) (lf 909832139229970470) (lf 827429) (lf 827429)) (node (lf 3522841) (lf 8560181039900245147660) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597579) (lf 3490135) (lf 8707755005684329529380) (lf 1597579)) (node (lf 8486322021408760414342) (lf 1135009369000722448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028197556295) (lf 9298086860234290741312) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 990900782491205702) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 107215269134352) (lf 9003074055346641010738) (lf 7453250302387237781643)) (node (lf 3154468903) (lf 954846689524023320) (lf 3154468903) (lf 3154468903)) (node (lf 16443482325) (lf 860268901815189512) (lf 16443482325) (lf 16443482325)) (node (lf 9150697582724241866934) (lf 7305577260705321746440) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893331) (lf 119857706909740) (lf 9003002010946742485066) (lf 10268893331)) (node (lf 1107989974220161174) (lf 92364077367336) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103053766813) (lf 765693306889125908) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 9003074032256896827400) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 1117010368419266646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 1080981565829988396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 860290894329774122) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 8707908114877520871436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 7453331373773036159014) (lf 10000343173)) (node (lf 57728185999397) (lf 963886874261880848) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071971074416623758) (lf 981901273039798348) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1153054011597586640) (lf 1062960569982378058) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1171471) (lf 107212584615960) (lf 1062960569982206008) (lf 1171471)) (node (lf 7583834157) (lf 9298140881439586730008) (lf 7583834157) (lf 7583834157)) (node (lf 1108003719927611542) (lf 909801897895477256) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056315) (lf 7305658325498614562824) (lf 2056315) (lf 2056315))) (node (node (lf 84122774184073) (lf 138551552344110) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 8855301938875533361192) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1044916484390510612) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 8560027917512914272268) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 1116976278524854288) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 1135012667535654958) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465828) (lf 860290894866645042) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506487) (lf 936830091722686484) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 7453331375972059414570) (lf 13355835527)) (node (lf 1400875) (lf 9297861658262689251352) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 9150539936938691559502) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 1044950569250971730) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 107212853067804) (lf 8707800054874742849596) (lf 3422724115)) (node (lf 16308953267) (lf 819740899189112860) (lf 16308953267) (lf 16308953267)) (node (lf 121510733439179) (lf 738667311078342668) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 909801896486043656) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 927847087293972544) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026797) (lf 864791188308672556) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 936838888822538276) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 891789696731381772) (lf 3178761) (lf 3178761))) (node (node (lf 1319065) (lf 954855485616750608) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 963870381587398710) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 108858027065400) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 8707773011286746021908) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 9518673074317735018500) (lf 3490127) (lf 8560054952304818077732) (lf 9518673074317735018500)) (node (lf 30239724216359) (lf 119852807602192) (lf 30239724216359) (lf 30239724216359)) (node (lf 5167996941) (lf 8855419042361449857082) (lf 5167996941) (lf 5167996941)) (node (lf 138554371817700) (lf 990895278490615868) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5033271307) (lf 107212852920336) (lf 8707755013380910923826) (lf 5033271307)) (node (lf 59927477723179) (lf 7084387477402337886232) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158293) (lf 105012756471820) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 6124949611188743929864) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657363) (lf 1080971124227833896) (lf 8707854103567829532742) (lf 86321931657363)) (node (lf 134153036398740) (lf 1116978477548535836) (lf 134153036398740) (lf 134153036398740)) (node (lf 68725718556749) (lf 990868890211549196) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104127525053) (lf 8707773004689676255240) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572230797) (lf 954876383787122766) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091037) (lf 116553870311468) (lf 16980091037) (lf 16980091037)) (node (lf 16443613413) (lf 945860936248999974) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 8117477196528920117260) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3440987) (lf 8117504231320823922724) (lf 1089541)) (node (lf 31338833174565) (lf 963875879145439248) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858300615) (lf 8043744292016778559552) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192107241) (lf 1062958376529264710) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42334217707533) (lf 116561319460880) (lf 945859281344233528) (lf 42334217707533)) (node (lf 4362461229) (lf 1116976278525280280) (lf 4362461229) (lf 4362461229)) (node (lf 1098999269653364884) (lf 860278797419986952) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528306077753) (lf 8707529810309797806088) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 138549404860460) (lf 8707809073069113884752) (lf 12282159251)) (node (lf 66524816023607) (lf 819747494782418984) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053717661) (lf 846758100181942292) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056439) (lf 7453151215494289850380) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615890572) (lf 1117012567442522202) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 1135039055815114796) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 909820589593149482) (lf 15503777959) (lf 15503777959)) (node (lf 3195179) (lf 738671706507608084) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 6936777505910978658346) (lf 11074183301)) (node (lf 7046766601) (lf 1135023662652096528) (lf 7046766601) (lf 7046766601)) (node (lf 44535523155985) (lf 981902372551442508) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 945870277333106768) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239495) (lf 864780748853870616) (lf 1062963868517138488) (lf 3154239495)) (node (lf 7583637521) (lf 837755296490553372) (lf 7583637521) (lf 7583637521)) (node (lf 1761433) (lf 945830694914506760) (lf 1761433) (lf 1761433)) (node (lf 8255135803) (lf 765686707202113544) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805780629) (lf 981891933365026870) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 7822347321140702724136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 1098959680724262932) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 765688906225369100) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564815) (lf 837755296490422288) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 7084387493895012302902) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621449384) (lf 909824987639660594) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359035) (lf 1098959680723943444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 9002857878166480322602) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 756688305382555672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470512453668838203410) (lf 9298122896727891165262) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 13724918087124272316500) (lf 1044956072647655516) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10403094675) (lf 864780749122306076) (lf 9003002003250161090620) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 9150404801462079504412) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139035) (lf 765688908842614796) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658419804) (lf 1044909887320424456) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111115) (lf 981890282822516800) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860077) (lf 1080963973643681836) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990819) (lf 990882084351082532) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 1044912086343680012) (lf 3293453) (lf 3293453))) (node (node (lf 352291) (lf 102258474057744) (lf 352291) (lf 352291)) (node (lf 12175328519692063703115) (lf 7896161326730020814902) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 68726792478797) (lf 114355585286200) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342661) (lf 8707800032884510294036) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 990882084149461028) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 864791188308672528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315529805) (lf 963875879145537600) (lf 7315529805) (lf 7315529805)) (node (lf 7584210991) (lf 1062952873400983612) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 10939105296) (lf 8117504239017405317170) (lf 10403029131)) (node (lf 7315234853) (lf 9297996766251510611992) (lf 7315234853) (lf 7315234853)) (node (lf 7852433429) (lf 12818571320) (lf 7852433429) (lf 7852433429)) (node (lf 16712130791) (lf 6936606350433440595976) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295441557) (lf 102265520603180) (lf 9003074066341757288518) (lf 14295441557)) (node (lf 30239992635415) (lf 8043708243428550230044) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492372788973043788) (lf 1062926485121916940) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 9445872513899808129212) (lf 8117513223126915891208) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914654638221) (lf 1117005970372755534) (lf 103914654638221) (lf 103914654638221)) (node (lf 516155) (lf 138546787221548) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1044940128051331110) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 7748569336651822268428) (lf 3490079) (lf 3490079)))) (node (node (node (lf 73733) (lf 3244381) (lf 8707908128071660404772) (lf 73733)) (node (lf 2751782921) (lf 1135012667535654928) (lf 2751782921) (lf 2751782921)) (node (lf 114912858267791) (lf 9298239982621621616704) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057856721) (lf 936859785985917002) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 81000834017453136196747268) (lf 131952334995472) (lf 936857579513495608) (lf 81000834017453136196747268)) (node (lf 3154452497) (lf 8043708241229526974488) (lf 3154452497) (lf 3154452497)) (node (lf 12618104422856248573974) (lf 860285394489851912) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554793) (lf 738665109437841416) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429905047) (lf 107215269134382) (lf 9003074071839315427408) (lf 14429905047)) (node (lf 35737953443865) (lf 1080956277062221864) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 909808494965243924) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 9002677717688710758412) (lf 2023615) (lf 2023615))) (node (node (lf 778267) (lf 83565836697616) (lf 778267) (lf 778267)) (node (lf 827469) (lf 864793387331960878) (lf 827469) (lf 827469)) (node (lf 108807751488355205487820840) (lf 990896932791222314) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162419) (lf 9002758786880050085908) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 846770192461004842) (lf 2617319431)) (node (lf 128104447402121) (lf 1135024762163740688) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965261) (lf 1080983764853276748) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 1044949469739343952) (lf 16443662547) (lf 16443662547))) (node (node (lf 113259295359110) (lf 927848735823216664) (lf 1062970465587003448) (lf 113259295359110)) (node (lf 1466419) (lf 981870486713892892) (lf 1466419) (lf 1466419)) (node (lf 16711852185) (lf 1044909887320743944) (lf 16711852185) (lf 16711852185)) (node (lf 16980598971) (lf 8117333079141820743688) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 864793393975787578) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 5100650540) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 860285396368900132) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 8117333081340843999244) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 963856087935844368) (lf 2214830097) (lf 2214830097)) (node (lf 860231) (lf 9297996782744185028662) (lf 860231) (lf 860231)) (node (lf 7181262891) (lf 990896933328093234) (lf 7181262891) (lf 7181262891)) (node (lf 3277117) (lf 7748524305053594992660) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2751668233) (lf 3416479) (lf 8707755008982864412714) (lf 2751668233)) (node (lf 128655344099490) (lf 864774695634173976) (lf 128655344099490) (lf 128655344099490)) (node (lf 133605361377491) (lf 8043744303011894837332) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 1062970465587028060) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 8560199086184591867974) (lf 14161207443)) (node (lf 12013838485) (lf 9150422815860589019164) (lf 12013838485) (lf 12013838485)) (node (lf 1126020867820241098) (lf 76972189745164) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139105067245805) (lf 7674692286165279014920) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 33537050976269) (lf 1135012670153392192) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 1080966172666970156) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852597349) (lf 1062939679261450276) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 7674692288364302270476) (lf 3178773) (lf 3178773))) (node (node (lf 1400995) (lf 116553870049296) (lf 1400995) (lf 1400995)) (node (lf 12175328519692063694858) (lf 8855401025763917086774) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 110016824881924623630630988) (lf 127556167467064) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293511) (lf 9002956945263654748180) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 7674692301558441803812) (lf 1335431)) (node (lf 127004935774343) (lf 1116992771199516688) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315496973) (lf 1135012667535753280) (lf 7315496973) (lf 7315496973)) (node (lf 16175194343) (lf 936857586962661446) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 107214597963792) (lf 9002956961756329164850) (lf 13624270987)) (node (lf 33538124849165) (lf 8043645190834743672856) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916693) (lf 129755190755423) (lf 14295916693) (lf 14295916693)) (node (lf 16577880247) (lf 8117197971152999383048) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 10939367468) (lf 8117513259410799607882) (lf 1237015)) (node (lf 135801968418967) (lf 9298275991627431346204) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353243) (lf 738671709124853780) (lf 16980353243) (lf 16980353243)) (node (lf 1007711) (lf 8560280116893024223240) (lf 1007711) (lf 1007711))) (node (node (lf 121506572181645) (lf 1117009268907638868) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564859) (lf 1117005965339246636) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 1098983323579875366) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 8707809035685718540300) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 9002812839971183280166) (lf 2483200005)) (node (lf 3825541157) (lf 136347495530512) (lf 3825541157) (lf 3825541157)) (node (lf 131405532684431) (lf 981897974504865868) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731837160) (lf 990902975072010314) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9463480452) (lf 138551552344080) (lf 1062958370958917688) (lf 9463480452)) (node (lf 4362444841) (lf 9150539907251877609496) (lf 4362444841) (lf 4362444841)) (node (lf 16577650887) (lf 860290892048072712) (lf 16577650887) (lf 16577650887)) (node (lf 17249018101) (lf 8707601867903835865096) (lf 17249018101) (lf 17249018101))) (node (node (lf 31337759285257) (lf 117660831105070) (lf 9003056058540317540434) (lf 31337759285257)) (node (lf 11511056563710617518104) (lf 7084387486198430908456) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2105553) (lf 945837291984273428) (lf 2105553) (lf 2105553)) (node (lf 8658067569) (lf 7305649320498383061004) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 83567984181264) (lf 1319063) (lf 1319063)) (node (lf 5839118407) (lf 963875879145439278) (lf 5839118407) (lf 5839118407)) (node (lf 136905372803301) (lf 1062942977796333610) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309875) (lf 9002776801278559600660) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 990885382684344362) (lf 10134560903)) (node (lf 1044928033423917192) (lf 1135039055815114768) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16107839694) (lf 1135039055815114828) (lf 16107839694) (lf 16107839694)) (node (lf 16846315731) (lf 1098992666073096272) (lf 16846315731) (lf 16846315731))) (node (node (lf 5435957261) (lf 1080971123154092056) (lf 8707755018878469062716) (lf 5435957261)) (node (lf 11289920813158002606098) (lf 864776894657445916) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278219) (lf 1098953083654496264) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 8707664918298619166728) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 963877535123947578) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 119852807602220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 891817740586237988) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 6936777489418304241676) (lf 3219847) (lf 3219847))) (node (node (lf 10805813401) (lf 92362064068624) (lf 10805813401) (lf 10805813401)) (node (lf 663561) (lf 8855301946572114755638) (lf 663561) (lf 663561)) (node (lf 15906726059) (lf 1062947375842844722) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 9002902902068126203924) (lf 3440961) (lf 3440961)))) (node (node (node (lf 756688309476966532) (lf 3359103) (lf 8560226092389193351210) (lf 756688309476966532)) (node (lf 3020251173) (lf 819738698689396760) (lf 3020251173) (lf 3020251173)) (node (lf 8929206032956583854226) (lf 8855419057754612645974) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980582645) (lf 1062977068226936936) (lf 16980582645) (lf 16980582645))) (node (node (lf 7748434236364146507923) (lf 1135014318951071772) (lf 8560226107782356140102) (lf 7748434236364146507923)) (node (lf 16443220133) (lf 7822284264148849655836) (lf 16443220133) (lf 16443220133)) (node (lf 1126020317460381850) (lf 891789698409218060) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139105067180221) (lf 7674737322161552801800) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85835946946058649289785356) (lf 117658683621452) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 927847081589604396) (lf 106115557187741) (lf 106115557187741)) (node (lf 893029) (lf 860285396503117862) (lf 893029) (lf 893029)) (node (lf 3326229) (lf 9002857861673805905932) (lf 3326229) (lf 3326229))) (node (node (lf 10773348923201055662114) (lf 138546786959376) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1053962173398212802) (lf 7600923351756606799930) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824868412175078228012) (lf 134153237332024) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3195211) (lf 9003056024455457079316) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90119) (lf 3408207) (lf 6936741473815424745508) (lf 90119)) (node (lf 15369314469) (lf 113254932529168) (lf 15369314469) (lf 15369314469)) (node (lf 59928820162635) (lf 1116994970222952506) (lf 59928820162635) (lf 59928820162635)) (node (lf 1135039063399416036) (lf 936852082962071612) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 92369178402948) (lf 113262784528419) (lf 1098976173398360114) (lf 92369178402948)) (node (lf 24741897609229) (lf 7822239225953552613400) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995624981) (lf 9150666044325327929434) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443547861) (lf 1099008059235991647) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981044251920580612) (lf 864783498371137576) (lf 8707809067571555745862) (lf 10182981044251920580612)) (node (lf 134153036513428) (lf 954848888547278876) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725718605901) (lf 945860934504169484) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104664527069) (lf 7674755336560062316552) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 103914386186389) (lf 136350381572172) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559197) (lf 1116998268757737516) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 909818390569893926) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 8707754992490189996044) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3539287) (lf 7674755351953225105444) (lf 1335443)) (node (lf 1035927981061849222) (lf 105558217064464) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028197523471) (lf 8043735284817523802176) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584194665) (lf 990900776048754758) (lf 7584194665) (lf 7584194665))) (node (node (lf 1155085) (lf 13086851088) (lf 891816085010481208) (lf 1155085)) (node (lf 7449468971) (lf 963853888912982040) (lf 7449468971) (lf 7449468971)) (node (lf 14832803989) (lf 666607518017028104) (lf 14832803989) (lf 14832803989)) (node (lf 2039929) (lf 7748299118475156291592) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 131952334995500) (lf 9003074068540780544074) (lf 10268893319)) (node (lf 1107989974220062870) (lf 954855485616783400) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353237) (lf 860285395295158292) (lf 16980353237) (lf 16980353237)) (node (lf 2105591) (lf 6051198665889813790732) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939732) (lf 1135024766928781398) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115624304800) (lf 1135024762163740716) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040911015) (lf 891817740988891178) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 9003056020057410568204) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3211625) (lf 8117504232420335550502) (lf 11074084997)) (node (lf 57727112224777) (lf 981901273039798288) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071970524325265550) (lf 1080980466318344268) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1990771) (lf 1098989372571549770) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 107212584632344) (lf 945870276460675128) (lf 3154255887)) (node (lf 7583670289) (lf 756690502392545308) (lf 7583670289) (lf 7583670289)) (node (lf 1761493) (lf 936853734980976648) (lf 1761493) (lf 1761493)) (node (lf 8389615723) (lf 7674593206973476683784) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893333) (lf 878304194132918326) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487979) (lf 9150449844055423057960) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 1062954525352886292) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 8707601870102859120652) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 85764859985936) (lf 1564827) (lf 1564827)) (node (lf 127008023044231) (lf 136347495530542) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080992019110461608) (lf 891817741525762098) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3211577) (lf 945837291111645204) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 7674692304856976687146) (lf 11208417415)) (node (lf 32438747504683) (lf 756688303235072024) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512453668972429395) (lf 9298113889528636407886) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727597867093) (lf 1062964968028889170) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570207763) (lf 878301993364799516) (lf 8117513251714218213436) (lf 5570207763)) (node (lf 16308986035) (lf 7822239228152575868956) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139091) (lf 860278797688422412) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 936823494652919816) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 954868685058244672) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 100060658843692) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 945860936114782244) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 909804095509299212) (lf 3227913) (lf 3227913))) (node (node (lf 1581217) (lf 1080956277062172688) (lf 1581217) (lf 1581217)) (node (lf 50033081294923) (lf 1116992771199696950) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 111063492804664) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 9002920916466635718676) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 8707628904894762926116) (lf 1106053)) (node (lf 30239724199943) (lf 131948911902736) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625469003) (lf 9298276008120105762874) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554573168868) (lf 1044940129527726140) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5033287691) (lf 92369915805712) (lf 9002902918560800620594) (lf 5033287691)) (node (lf 59926403964941) (lf 837753098675372056) (lf 59926403964941) (lf 59926403964941)) (node (lf 7852499029) (lf 105013293342740) (lf 7852499029) (lf 7852499029)) (node (lf 8121147447) (lf 6272523563778688778248) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 10939121708) (lf 9003002008747719229510) (lf 10537312403)) (node (lf 1499191) (lf 1134992876326453276) (lf 1499191) (lf 1499191)) (node (lf 51132995575837) (lf 1044940126306500620) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445872513900345131228) (lf 8117504215927661133832) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730843) (lf 963883583041880142) (lf 121508719730843) (lf 121508719730843)) (node (lf 1135012671898730652) (lf 117653516156972) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906676901) (lf 945847187588923430) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 8560199054298754662412) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3490139) (lf 8560226089090658467876) (lf 872488965)) (node (lf 22542605918217) (lf 981890277923356688) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967755) (lf 8855401031261475225664) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192107217) (lf 1062958370959122502) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 42334217805837) (lf 117658683621392) (lf 990895278289027128) (lf 42334217805837)) (node (lf 3154485265) (lf 1134990677303197720) (lf 3154485265) (lf 3154485265)) (node (lf 1761367) (lf 747672311309844488) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 9002677715489687502856) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642899) (lf 107214597963822) (lf 9002956978249003581520) (lf 14429642899)) (node (lf 31339772715033) (lf 864783491727212584) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135028616763703452) (lf 891817739512496148) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056431) (lf 7674512144379207122956) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 1135026965952036954) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 864791188308672558) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 936853737262678058) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178801) (lf 8707601874500905631764) (lf 3178801) (lf 3178801)))) (node (node (node (lf 738671712145571973) (lf 3342701) (lf 7305712387385840779306) (lf 738671712145571973)) (node (lf 57728185999369) (lf 981902372551442448) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965263) (lf 1080981565829988428) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 990906280049344592) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 878307490654584856) (lf 1098992666072973368) (lf 5301985295)) (node (lf 7583834129) (lf 864776894657429532) (lf 7583834129) (lf 7583834129)) (node (lf 16711868569) (lf 990896930509520904) (lf 16711868569) (lf 16711868569)) (node (lf 16980599027) (lf 6936741458422261956616) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268876937) (lf 1080971125167358006) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550600218) (lf 100059182383148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 860278799299035172) (lf 942187) (lf 942187)) (node (lf 2105593) (lf 6936741460621285212172) (lf 2105593) (lf 2105593))) (node (node (lf 855771900466610318) (lf 864776894657298448) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1035945575395639430) (lf 837769591349788726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 936853737799548978) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 8707709960891962720276) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3219847) (lf 7674737340853250474026) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 9150341748868272947224) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470512453668972421138) (lf 9150566958536455831630) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 13724936101522781798484) (lf 1044956066809110620) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013707411) (lf 107212853313564) (lf 8707908141265799938108) (lf 12013707411)) (node (lf 12685041829) (lf 7084387479601361141788) (lf 12685041829) (lf 12685041829)) (node (lf 138003407855819) (lf 860285394758287372) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 1062924286098341896) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 1080971125838446656) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 1116992771199516716) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 1044940127917113380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 1062926485121597452) (lf 3326221) (lf 3326221))) (node (node (lf 417827) (lf 105557411594256) (lf 417827) (lf 417827)) (node (lf 12175256455500821782538) (lf 9150539923744552026166) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 68727060930637) (lf 115461539381304) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162439) (lf 9002947938064399990804) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 1044925280483213348) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 954863182198259728) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436448781) (lf 981890277923455040) (lf 5436448781) (lf 5436448781)) (node (lf 7449927727) (lf 1098983325056270396) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 13086588944) (lf 8707800049377184710706) (lf 11476770955)) (node (lf 4094009357) (lf 864774696439644184) (lf 4094009357) (lf 4094009357)) (node (lf 12544308438262509879316) (lf 105015977697340) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130775) (lf 7305541231908302716936) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312389) (lf 107214866432044) (lf 8117504252211544850506) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 8855364982673246896156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839352759550854397980) (lf 1098983321835044876) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 9335178535360133824700) (lf 8560235080896750436360) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506840682637) (lf 1135020368882270286) (lf 121506840682637) (lf 121506840682637)) (node (lf 516151) (lf 954876376337989676) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 1044926379995160614) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 8117504218126684389388) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 9003074047650059616292) (lf 1409392645)) (node (lf 7046766631) (lf 116553870311440) (lf 7046766631) (lf 7046766631)) (node (lf 131405532717255) (lf 9298276011418640646208) (lf 131405532717255) (lf 131405532717255)) (node (lf 141303419347153) (lf 936859779543466058) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 81000834017453136398098436) (lf 131954482479120) (lf 945864778902454328) (lf 81000834017453136398098436)) (node (lf 4362461201) (lf 9150512885654113337368) (lf 4362461201) (lf 4362461201)) (node (lf 14430134471) (lf 801715506838388744) (lf 14430134471) (lf 14430134471)) (node (lf 16712130805) (lf 6936714436824497684488) (lf 16712130805) (lf 16712130805))) (node (node (lf 7896026202252887867526) (lf 13086851118) (lf 8560280157574954451026) (lf 7896026202252887867526)) (node (lf 66524816023593) (lf 7084369471799921393704) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810641) (lf 936853735786283028) (lf 1810641) (lf 1810641)) (node (lf 1958079) (lf 6272631652368769122316) (lf 1958079) (lf 1958079))) (node (node (lf 778263) (lf 83565970915344) (lf 778263) (lf 778263)) (node (lf 630789) (lf 105558217064494) (lf 630789) (lf 630789)) (node (lf 136905372803303) (lf 1044940128319766570) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195187) (lf 765693304271880212) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764803079) (lf 3228021) (lf 891806189405798442) (lf 4764803079)) (node (lf 128104447385737) (lf 1080983764853276688) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436448785) (lf 1117012562409111628) (lf 5436448785) (lf 5436448785)) (node (lf 16443662515) (lf 1062963868517261392) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973581) (lf 963859940656201752) (lf 1098999263142838328) (lf 1140973581)) (node (lf 63225878470707) (lf 1080949679992438812) (lf 63225878470707) (lf 63225878470707)) (node (lf 2039961) (lf 1062954524547579912) (lf 2039961) (lf 2039961)) (node (lf 16846315739) (lf 8560054936911655288840) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378259) (lf 107214866579514) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393259) (lf 113254932529196) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 801730900001177636) (lf 1990885) (lf 1990885)) (node (lf 2105537) (lf 8560054939110678544396) (lf 2105537) (lf 2105537))) (node (node (lf 4362346525) (lf 1080949679992307728) (lf 4362346525) (lf 4362346525)) (node (lf 581641) (lf 864791189114060854) (lf 581641) (lf 581641)) (node (lf 16040960235) (lf 1044940128856637490) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 8117459186528457113620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79790579942186610048679940) (lf 3441021) (lf 9002902914162754109482) (lf 79790579942186610048679940)) (node (lf 128654337392778) (lf 83567984345112) (lf 128654337392778) (lf 128654337392778)) (node (lf 8929206034056162730178) (lf 8855401042256591503444) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980549875) (lf 1098999263142838335) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013756563) (lf 981891931620196380) (lf 9002920943954426413126) (lf 12013756563)) (node (lf 16443138213) (lf 9297996768450533867548) (lf 16443138213) (lf 16443138213)) (node (lf 990912328639266970) (lf 860290892316508172) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139105067245789) (lf 8560136001704948105224) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129237020685) (lf 113262784528460) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 1116994970222805036) (lf 68723570745373) (lf 68723570745373)) (node (lf 860261) (lf 1098983323445657636) (lf 860261) (lf 860261)) (node (lf 3195157) (lf 8117414146134136815628) (lf 3195157) (lf 3195157))) (node (node (lf 1466531) (lf 117653515894800) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 9298122883533751631926) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630956) (lf 127550328922168) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342663) (lf 8560280123490093989908) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 8707709969688055742500) (lf 1597575)) (node (lf 819747502366670982) (lf 864793387331960848) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1695823) (lf 7822347334334842257472) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 936857580520210502) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 102265520603152) (lf 8707854092572713254962) (lf 11476885643)) (node (lf 59927477723173) (lf 9150449835259330035736) (lf 59927477723173) (lf 59927477723173)) (node (lf 134705007206611) (lf 134153237332063) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 8559919828922833928200) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 13086851116) (lf 8707809069770579001418) (lf 3691192343)) (node (lf 135801968320663) (lf 92362064101416) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 860278798225293332) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 8707854069482969071624) (lf 974959) (lf 974959))) (node (node (lf 121508719730837) (lf 1135023667417153620) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564855) (lf 1135020364117164076) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 1098969576328912934) (lf 16577798375) (lf 16577798375)) (node (lf 3260709) (lf 8560280119092047478796) (lf 3260709) (lf 3260709)))) (node (node (node (lf 172037) (lf 3162467) (lf 846767993437749286) (lf 172037)) (node (lf 2751766537) (lf 138546787221520) (lf 2751766537) (lf 2751766537)) (node (lf 1071971074416656582) (lf 1117005965339246668) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1085498367919587536) (lf 1044946177043005514) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10470137994) (lf 878287699444989976) (lf 1098987168514752568) (lf 10470137994)) (node (lf 3020234769) (lf 8043744270026546003992) (lf 3020234769) (lf 3020234769)) (node (lf 14430036119) (lf 891817738707189768) (lf 14430036119) (lf 14430036119)) (node (lf 16712114409) (lf 6272640657369000624136) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330320810210796666888) (lf 119859854393390) (lf 9003074072938827055186) (lf 10330320810210796666888)) (node (lf 11511308769138242404392) (lf 7822257249148155150376) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1712289) (lf 990896931314827284) (lf 1712289) (lf 1712289)) (node (lf 8658067521) (lf 7453223273088327909388) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 954846689523597328) (lf 1319055) (lf 1319055)) (node (lf 6912925767) (lf 981890277923356718) (lf 6912925767) (lf 6912925767)) (node (lf 132506789388457) (lf 1098983323848310826) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326259) (lf 7748434233061047418900) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 1044928579018096682) (lf 11208302727)) (node (lf 1044928033423917192) (lf 6862891440528599253016) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 1135043453861691468) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 990907379560972370) (lf 16846315699) (lf 16846315699))) (node (node (lf 5435957257) (lf 1116999920173121560) (lf 9002902924058358759484) (lf 5435957257)) (node (lf 11289920815357025861650) (lf 1080949679992455196) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961242) (lf 860268902083624972) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 9002812823478508863496) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 981891933633462330) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 131948911902764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 891802892548751396) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 8560090967907697573900) (lf 3285391) (lf 3285391))) (node (node (lf 12953329821) (lf 819747494782369808) (lf 12953329821) (lf 12953329821)) (node (lf 860169) (lf 9150449851752004452406) (lf 860169) (lf 860169)) (node (lf 16040943819) (lf 1098983324385181746) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 7674755343157132083220) (lf 3506497) (lf 3506497)))) (node (node (node (lf 83572078723204) (lf 3383707) (lf 8707800044979138199594) (lf 83572078723204)) (node (lf 4094009387) (lf 864774695634190360) (lf 4094009387) (lf 4094009387)) (node (lf 8929206034056095482002) (lf 9150566962934502342742) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114405) (lf 1062977062656868447) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 92369915838504) (lf 8707800060372300988486) (lf 1220629)) (node (lf 16443220117) (lf 7896071240443822080028) (lf 16443220117) (lf 16443220117)) (node (lf 1810525) (lf 909832137485139980) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 7748524298456525225992) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280084) (lf 117660831105100) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 954868679756480556) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693605) (lf 105014500982822) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 7453376395475658784780) (lf 3375385) (lf 3375385))) (node (node (lf 88255274378863047984037892) (lf 100059182383120) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 7822284280641524072506) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110016824881924623227781164) (lf 134148203995192) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3244363) (lf 9003074038853966594068) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155655) (lf 3440975) (lf 7305676355290286866468) (lf 155655)) (node (lf 1026913085091496068) (lf 116553870065680) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6241755211) (lf 1135009369000869946) (lf 6241755211) (lf 6241755211)) (node (lf 131957302051044) (lf 945860937725395004) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1138699) (lf 107212584452112) (lf 9002857882564526833714) (lf 1138699)) (node (lf 59926403964965) (lf 8043600154838469885976) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852433491) (lf 9298239996915272777818) (lf 7852433491) (lf 7852433491)) (node (lf 9298276040563618513108) (lf 5460866824533992112136) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981046450943836164) (lf 927848736896958504) (lf 9002956972751445442630) (lf 10182981046450943836164)) (node (lf 134152365310100) (lf 963856087936237596) (lf 134152365310100) (lf 134152365310100)) (node (lf 51133398229021) (lf 945832893937762316) (lf 51133398229021) (lf 51133398229021)) (node (lf 139104664527037) (lf 8117477194329896861704) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506572230805) (lf 136352529055820) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980123837) (lf 1135012667535654956) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 936853736994242598) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 9002902897670079692812) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3359067) (lf 8117477209723059650596) (lf 1597587)) (node (lf 1384489) (lf 927847081589604368) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 9150539929242110165056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194641) (lf 1044943978019749958) (lf 7584194641) (lf 7584194641))) (node (node (lf 24740957921293) (lf 113262784528400) (lf 909830483788398648) (lf 24740957921293)) (node (lf 7449468967) (lf 981868287690899480) (lf 7449468967) (lf 7449468967)) (node (lf 16443416725) (lf 860277697908342792) (lf 16443416725) (lf 16443416725)) (node (lf 66528440393785) (lf 8117233999950018412552) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282175639) (lf 131954482479148) (lf 8117513262709334491216) (lf 12282175639)) (node (lf 35737953558569) (lf 1080956277062205480) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832803997) (lf 105013293023252) (lf 14832803997) (lf 14832803997)) (node (lf 2105583) (lf 6272559594774731063308) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939724) (lf 1080983768276009050) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1153027620231151776) (lf 1117012562409111596) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781959) (lf 891806191083634730) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 9003074034455920082956) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 8117513239619590307878) (lf 10000375941)) (node (lf 3825541129) (lf 1080980466318344208) (lf 3825541129) (lf 3825541129)) (node (lf 1712209) (lf 1117009263874179148) (lf 1712209) (lf 1712209)) (node (lf 8255348851) (lf 1098989367538212938) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301739535) (lf 878301993096364056) (lf 990906273405468728) (lf 5301739535)) (node (lf 4362412049) (lf 85764994334748) (lf 4362412049) (lf 4362412049)) (node (lf 14430150809) (lf 936823495659749384) (lf 14430150809) (lf 14430150809)) (node (lf 8389615707) (lf 8560036922513145774088) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893321) (lf 878307492667850806) (lf 10268893321) (lf 10268893321)) (node (lf 32439015923739) (lf 1116985074618302504) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 1062930883168428052) (lf 942181) (lf 942181)) (node (lf 2105597) (lf 9002749775282748817420) (lf 2105597) (lf 2105597))) (node (node (lf 1237135) (lf 85764994203664) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442498) (lf 1117024657037197358) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117020816129425576) (lf 891810589130145842) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277113) (lf 990873288056438804) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 8560136020396645777450) (lf 13355901063)) (node (lf 32438747488267) (lf 6715371531134182948888) (lf 32438747488267) (lf 32438747488267)) (node (lf 12470404365078758055954) (lf 8043744299713359953998) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 112434676557187077582389332) (lf 1098993770618060882) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570453523) (lf 837759151358033948) (lf 8560280145480326545468) (lf 5570453523)) (node (lf 102816619585683) (lf 7896026204447548293148) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139083) (lf 747674510333100044) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 945830694041878536) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111123) (lf 954870336271843392) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 954863182198259756) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 945846088077295652) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 936825693676175372) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 3087368208) (lf 303139) (lf 303139)) (node (lf 58829979623499) (lf 1135007169977614390) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234301610) (lf 111057050353720) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 7748569341049868779540) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 9002812838871671652388) (lf 1138821)) (node (lf 56628540203047) (lf 136347495284752) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551710733) (lf 927847081589702720) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 1044938474623066172) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 107213658325008) (lf 8707773027779420438578) (lf 5033517067)) (node (lf 4094009381) (lf 8043618169236979400728) (lf 4094009381) (lf 4094009381)) (node (lf 6241820693) (lf 105014501302310) (lf 6241820693) (lf 6241820693)) (node (lf 7986667575) (lf 6567671468958578475016) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 13086605356) (lf 8707908146763358076998) (lf 86321931657349)) (node (lf 31339772796967) (lf 7822347314543632957468) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 1044912086343999500) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131196) (lf 8560226073697495678984) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88521223348365) (lf 981897981551394894) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 131948912148524) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 990896932522786854) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 8707773006888699510796) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 8707800041680603316260) (lf 1409359877)) (node (lf 57727112241189) (lf 1080969471201902608) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 9298122889031309770816) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074449) (lf 1098987173548294214) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81000834017446539126980612) (lf 117660831105040) (lf 1044938474622779448) (lf 81000834017446539126980612)) (node (lf 7583686701) (lf 7822347312344609701912) (lf 7583686701) (lf 7583686701)) (node (lf 12617996332616565440534) (lf 860280996443275272) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259515448) (lf 6125057697579801018376) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159239) (lf 107214866432046) (lf 8707854109065387671632) (lf 12282159239)) (node (lf 66524279136297) (lf 92364077383720) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 891794096455729172) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 8559955859918876213260) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 1117024662070427760) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 954863182198259758) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 936842187357421610) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 9002749779680795328532) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3285391) (lf 8560090984400371990570) (lf 1105927)) (node (lf 92919941079177) (lf 1080981565829988368) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465169) (lf 1117010363385823308) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 990906273606893648) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 89620398833688) (lf 990907372917112888) (lf 13892706443)) (node (lf 11216124835161132335144) (lf 85767007600668) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 2040021) (lf 990866691188293640) (lf 2040021) (lf 2040021)) (node (lf 16980599019) (lf 7305676339897124077576) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780617) (lf 1116999922186387510) (lf 10805780617) (lf 10805780617)) (node (lf 103916399648939) (lf 102258474074156) (lf 103916399648939) (lf 103916399648939)) (node (lf 13060808272824844976162) (lf 747687704472633380) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 17249018049) (lf 7305676342096147333132) (lf 17249018049) (lf 17249018049))) (node (node (lf 1318945) (lf 85767007469584) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 7822257256844736544822) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 936846585403932722) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 9002857866071852417044) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1677860873) (lf 3375485) (lf 8117459198623085019178) (lf 1677860873)) (node (lf 129205167022219) (lf 83565971079192) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605092925651) (lf 9298140911126400680014) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028083) (lf 1062970465587003455) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161191059) (lf 927848736091652124) (lf 9003056046445689634876) (lf 14161191059)) (node (lf 12685041813) (lf 837755297698627612) (lf 12685041813) (lf 12685041813)) (node (lf 120410684874907) (lf 801717705861644300) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 1098953083654176776) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 1116998271643877440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221912093) (lf 864793387331960876) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876069) (lf 1044925280483532836) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 7305757406889440149516) (lf 3375377) (lf 3375377))) (node (node (lf 1351843) (lf 5100634128) (lf 1351843) (lf 1351843)) (node (lf 12175328513094859710474) (lf 9298113876334496874550) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 68727060930605) (lf 120959097602104) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211591) (lf 8117513229723985657876) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 1062939679261130788) (lf 1138823)) (node (lf 100616656707719) (lf 981884780365135888) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315628109) (lf 1080969471202000960) (lf 7315628109) (lf 7315628109)) (node (lf 7449731119) (lf 909835989198389318) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 10939121680) (lf 9002947954557074407474) (lf 13624254603)) (node (lf 7315365933) (lf 7600923333064909127704) (lf 7315365933) (lf 7315365933)) (node (lf 14832804051) (lf 115461539487826) (lf 14832804051) (lf 14832804051)) (node (lf 16712130743) (lf 7453115184498247565320) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295474325) (lf 105564055535660) (lf 8707800062571324244042) (lf 14295474325)) (node (lf 93696104730989123407757334) (lf 8043744272225569259548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492372788972978204) (lf 1098955282677751820) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 9445872510601273245884) (lf 8707809033486695284744) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719763613) (lf 981901280086278228) (lf 121508719763613) (lf 121508719763613)) (node (lf 516143) (lf 963883575726948396) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 1062954526560845862) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 8707800028486463782924) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3342685) (lf 6936741474914936373286) (lf 2483134469)) (node (lf 31338833174537) (lf 117653516156944) (lf 31338833174537) (lf 31338833174537)) (node (lf 113813078204559) (lf 954876376337989708) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419314385) (lf 945866978798223434) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 85771370446980) (lf 136352529055760) (lf 990900775847247928) (lf 85771370446980)) (node (lf 7583834159) (lf 9298086838244058185752) (lf 7583834159) (lf 7583834159)) (node (lf 16577650899) (lf 105012487716872) (lf 16577650899) (lf 16577650899)) (node (lf 16712130793) (lf 8117306057544056471560) (lf 16712130793) (lf 16712130793))) (node (node (lf 1253401) (lf 113262784528430) (lf 8707854110164899299410) (lf 1253401)) (node (lf 66524816023577) (lf 819747496258879528) (lf 66524816023577) (lf 66524816023577)) (node (lf 2105565) (lf 936830092729516052) (lf 2105565) (lf 2105565)) (node (lf 1153058960071049406) (lf 738667308461096972) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 86441664369572614215221262) (lf 819738698689216528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221260487196676) (lf 927847081589604398) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 132506789404841) (lf 1044928579018416170) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227955) (lf 8560054943508725055508) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 909820588183715882) (lf 4765048839)) (node (lf 92919873962120) (lf 1117012562409111568) (lf 92919873962120) (lf 92919873962120)) (node (lf 7583965201) (lf 1135026961187029068) (lf 7583965201) (lf 7583965201)) (node (lf 16577880275) (lf 1098992666072973375) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140957193) (lf 963877532842246168) (lf 7674737350748855124028) (lf 1140957193)) (node (lf 11289668611578869858322) (lf 1116978477548273692) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136353804877976) (lf 1062924286098661384) (lf 136353804877976) (lf 136353804877976)) (node (lf 16846315707) (lf 8707628889501600137224) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 927848738104918074) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 116553870065708) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 105014366765092) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 8707628891700623392780) (lf 3162371) (lf 3162371))) (node (node (lf 2214797329) (lf 1134992876326060048) (lf 2214797329) (lf 2214797329)) (node (lf 7047012361) (lf 7822284278442500816950) (lf 7047012361) (lf 7047012361)) (node (lf 16846266603) (lf 1044932977064927282) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 8560181044298291658772) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92919001325703) (lf 3506557) (lf 8707773023381373927466) (lf 92919001325703)) (node (lf 1053944578863022218) (lf 927825091356885016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8043744303020015894674) (lf 8855419056655101018196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662549) (lf 1098999268176199772) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161240211) (lf 1080971123422527516) (lf 7748569368537659473990) (lf 14161240211)) (node (lf 16443138197) (lf 864776895462899740) (lf 16443138197) (lf 16443138197)) (node (lf 1126020867820241050) (lf 846753702135431180) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139105067245757) (lf 8707709954294892953608) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569877) (lf 116559171977292) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900736126696652828) (lf 1135009369000722476) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 7047258149) (lf 1098968476817285156) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 8560136003903971360780) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 131948911886352) (lf 1351717) (lf 1351717)) (node (lf 120410416439435) (lf 8855419040162426601526) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016382146554406048989228) (lf 129755190755384) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375433) (lf 8707854076080038838292) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 7674737337554715590692) (lf 1204363)) (node (lf 1035927981128999074) (lf 102259682131984) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535523139655) (lf 7896134310629814681664) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 945864786217418822) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 107214866432016) (lf 9003001997752602951730) (lf 13624369291)) (node (lf 59926403915789) (lf 9298023787849274884120) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785941) (lf 860264503768612872) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 8707493781512778776584) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 113260637044780) (lf 8560280153176907939914) (lf 5838675991)) (node (lf 855784546461073558) (lf 819747494782402600) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139103053766869) (lf 747678908379611156) (lf 139103053766869) (lf 139103053766869)) (node (lf 974943) (lf 9003001974662858768392) (lf 974943) (lf 974943))) (node (node (lf 121508719730829) (lf 981902379597906006) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581121) (lf 1080980466318344236) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 860285396771553322) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 8707854071681992327180) (lf 3309861) (lf 3309861)))) (node (node (node (lf 303109) (lf 3260771) (lf 1044926379994841126) (lf 303109)) (node (lf 7046766629) (lf 954876376337989648) (lf 7046766629) (lf 7046766629)) (node (lf 936862535504150670) (lf 1135020364117164108) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153054011731837136) (lf 1044946171204460618) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 85771370446980) (lf 878294296514854936) (lf 936859778536783928) (lf 85771370446980)) (node (lf 7583670313) (lf 8855401009271242670104) (lf 7583670313) (lf 7583670313)) (node (lf 16577650839) (lf 891787499385962504) (lf 16577650839) (lf 16577650839)) (node (lf 17249018089) (lf 747672308692598792) (lf 17249018089) (lf 17249018089))) (node (node (lf 10330428900450345598996) (lf 131954482479150) (lf 9003056064037875679324) (lf 10330428900450345598996)) (node (lf 11511308765289750265880) (lf 864783492532666408) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2105505) (lf 990873288258060308) (lf 2105505) (lf 2105505)) (node (lf 8658034801) (lf 7674584201973245181964) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 963853888912556048) (lf 1564833) (lf 1564833)) (node (lf 5839052807) (lf 1080969471201902638) (lf 5839052807) (lf 5839052807)) (node (lf 136904835899561) (lf 1098971775352168490) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359031) (lf 9002812830075578630164) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 1062942977796014122) (lf 13355786375)) (node (lf 127554691580040) (lf 7084252369413516525592) (lf 127554691580040) (lf 127554691580040)) (node (lf 50033618231379) (lf 7896161339924160348238) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 990907373118521426) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907356971112272592904) (lf 1135014318682636312) (lf 8117477222917199183932) (lf 82209907356971112272592904)) (node (lf 12550856883) (lf 6863008536317934354460) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357895706) (lf 666609717040283660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 846751500763332616) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 105564055633984) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 136347495284780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 909832139095752740) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 9002812825677532119052) (lf 3293443) (lf 3293443))) (node (node (lf 1319069) (lf 864783491727163408) (lf 1319069) (lf 1319069)) (node (lf 7047094281) (lf 9298023804341949300790) (lf 7047094281) (lf 7047094281)) (node (lf 16040943787) (lf 105015977410616) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 7748542319452104507412) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92368171745412) (lf 3408255) (lf 8707854088174666743850) (lf 92368171745412)) (node (lf 3020251149) (lf 7084369463003828371480) (lf 3020251149) (lf 3020251149)) (node (lf 1744981) (lf 9298140915524447191126) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 1099005865245966440) (lf 16712114389) (lf 16712114389))) (node (node (lf 46731190542357) (lf 107213658357800) (lf 9002947965552190685254) (lf 46731190542357)) (node (lf 16443023509) (lf 9150449837458353291292) (lf 16443023509) (lf 16443023509)) (node (lf 51133398294605) (lf 909804096918732812) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224719069) (lf 8117459179931387346952) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 119857706909772) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 963875879145439276) (lf 12685107357) (lf 12685107357)) (node (lf 958565) (lf 860290894061338662) (lf 958565) (lf 958565)) (node (lf 3424537) (lf 7674737324360576057356) (lf 3424537) (lf 3424537))) (node (node (lf 10773348921001831055364) (lf 102258474074128) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053955576127045770) (lf 9150449853951027707962) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091627) (lf 891817742196850748) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260747) (lf 747687701855387684) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p32806 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487a90dc1f32435485e1cd9216a4470ebc91151fb8ba647ea8ebc3ad23ad47661d691d8a3bf197c8ef51c5875a47128ccc57d2331467602f919ca3730e4c8dc51d3875a474a075c39b01d54576291915c84e307cc138427583e609d2139c1f304e50ff61d683fc87f70eb41fd4321873a0c82192c39d064911d61d7847486bf0e6c1af435987360d621abc39b06ad088e0f88222843f07c410f422583e2089223ec3af08f911de1d78476843b07c410e43cd87560f3218fc39d063d0c8e1ce832285d707d4175427983e609e21e5c3ab07950f1e1d583c687930eac1e443ff875a0ffa200c3ad080111ee1d7847a874b0e641d25151875a45421e7c3ab079d49262c691da84ef07cc13b438983ba0e228c1c39d2305491e16d91e5020d1dfe432877e8f1f1e3c0db4fb18f86208e41d88228f8321943e04a9d9f622a72922c1dd074d490e3bc8858a48316a42d086c0a47f17fc300856ca47b05ac8b543cf80d216ac1e7523b802a155c06052398abe00741105237857a0afc51752358da2148c3884479875e11e27d8c48709263ec2919c1d506ca055c0be52318b0a171a3c5c7e10f1548be0ad86cb08be1372916c6d306b148ae2d085c6a453186c30c856ca44f0e74093831e90c721944315049a092489c534832b14cd489e19b83311669412619c832f066a29fa7c8c40908363e42544cff9091244e223cc65f08f129b65448a6c95af2dd457f8af306c62b5a54ecfb30912412223cc0f908f12a4654e8a9106c629e290dc3ad0bca15b25bad21b170a0d945ba435b87360d6a59cc1b90382054203dc04500ba01ea544ca8906660ca459c4a89968a0cb45ee4a6d951229b41938a9ca44b48740ed81c10349488e077847aa443005400e807aa43f017411145a58b52169439b42db83da0b6a90ec1db02a1486e1b4836f17fd48661d780ef08f1485e369835aa42b30645858365180946d63a291b4a4270ebc23c476790721d9a908c043029a0202907c3ab0b3e0f2a906cf871f22107c7cc520b83e2168410f435d87360d72904c39b0da60d7213bc5e5014209da903c39903ba0e927abcf571e9a0a047bc4f57852e09f47ab5155852a4552902c1eb011209b21d4c75507514806900920508123e7a902c4072401480e0f78323044948067c784171f153a4606d80dd1d2147fe39d86eca3fb00e48fc51fb83d6023c13651f98af60eda3f4c8390fd147de072803b091645e48fac77702091de641c8778a3e70ce4335477b8faa1dea8f8cf13090e3c7a8f7c41708323a7a36fc55b0aba1b7a8f6c5530aaa1b7a8f5c75523d307941d3438987121d241d3473d8e7a0e8a8f3c5790dca17ea8f2c7b30ee5478e10387430e6d4786047826a8f6721ac3d951df81f211f218ac395062947762c480c0a3b7012406051d9812e0ff28ebc16302be0ff28eac12d005205740e642078d9e1b342b640c183de081a05ec0bd001e0302110c1f10441474e04b83fea3a30e643a783a8a22f445c20584091f2d445e88b841b1f11473e2f083ff07f600848e6c6d50ad9472e1cc83a8a3931b442918712a38f056426f51c5812e10028e1c6d508e213da8e0cf1108363a628dfc41708323e5a8decf95083644ba8ddc5850bb2181a8dcc6cb02b60d2a8dbc39b0db646d630c8736a3670e6c36e8736835707941d441a9835206e40d551b18926038c08351af8aee07fa8d6c6d30e6d46ae0cf80bea3531d1438651a790921e6a8d2c81b10fa1df28d1c70b0c11468611f827b03f9467e385838ca33b155c2a883caa3371b8c248866ca333079c01b829f0401465e0ce852ca32b173c2fb519382e2041a8c8c1e7050608028c7c5d1051a17da8c6c0b72317060c0c781cca3131f94424c85d1091461e0c980b6a30b1b9433651838d4204cc19147f98ff221ac3f151818c46116a0a4c7f910d61e5a0a1c017001e024403e8149028607328bfc57f007a124c1db517d8c6218ac39b517b8916039408351798b0208023bbc79d0d73213c3bb46b38d661ae439b5177823e1a2c8bac14122e71ac48b8c7811076219a8b7c61d0c7d45b61ca811d0d1a0c5c35887bf10fa217a8b5c6d109ed3a26744829305223a7a744ce8905323aea042c095016d020e042800d010545a62e186438d6e1afc39b45fd875a45a22fcc5fd0a8a17e231ec63d0e4e190a8b4c5e501420ffa8b3cfc105f63f2a38bc2fb05da3efa075c6db06b103a607580e903991c5638a87230e2d211609381508fe71e9c41c87f28fdb21ac3fc47598eb21fb2409c12703991ea643587a88f9304a40e647618ec21f223aec75d10251d6e3ad88448f731d743dc47ef8eb61fba3d2c7a510da1ed28b2c5fb22c71fe443588468f4721b43d2460d8f4a21b43d5413190d61e8a096c12d026200a2304c60d0aa618228b0c12f025600a28afc125024600a21d3c399074d4576368915b82c613da8acc7cb10fa21ba8abc293052209ec7ab5155853209fc83451538832102c860515182be058c200514f8e4e0eac1d68444a29b123424090d0a297452c7bc841921d1452e20d84171ee907f60f381fca29307c42ae82e90449451e4c0845f12f94516394872302c20d6a4b6d14312da228c15c8932a2873a8449f82b511693a8615b82cd11310196030806503993a1e8a18e87005a00c47924e87a2863a8401b8e86a28700bc01a803b1d11) (ReplayFast.packedGroup 6 0x366a565c13b13652b2617d8d9b05f2124c68e428999ca35f41cd81bf038a0e741cc8d7f05124d0417f8d1d034205cc5648acb159a0cac1b38ad70cf62b629a0cce51afe0a246be81bf038a0e649a08d1d034205cc1d08acca683366c67282891afa1ca4399804b2686364c36086ab26814d0e67282891afa0e648ee825519560e8406b89eca6830e6c1cc8ad72682044453c428985420a2499e5341873a0e6499fcb8506522db299ecd971af24cee1cd9280a673192c071933705b61eec3d9877910a6041419b866aa66f0cac1949336a3e7192c071933905b61eec3d9877910a647cc0825339865a0cbc99bc105248619aa5a2cd7d1b361ca439983991b261b0412486ab16894cd62b893338c4a17da998c3451afd4cbe04480b2a65b0e6c2e685cf04f202846c15205868a1744902532b8ed21e6a994c09504e14c9e01d8105264b1ddc0ff5323829a095a990c4b524314c7e25a931d8b3e0f3298dc2010cd64c66427879ca62f365c14f8ce4a62b0d146bc53138c9619aa988c65324454c3e1ce805d04394c361c986c9107d4c2e3df87d6a4f349e40fe53098ea646ba983c45f07ca13fc88d53058e96170431d46598cba1962377c6c90ddd4c0e01d81f8a60302a40e9817ea5ff176c30152fd8e4a1cc431d52fb8d16047c25941e183c20e9297cc5510b6e473a97bc16d0dba13da97ac1570d920d2a959c1e525654a1e1ba8265250d4bce08f868b09614bc61c291eaa5df1e843ca526786da499a976d16100520b8419152eb866204743468316a5d30a641498f42a5cf0a641498f36a5cb3db41489016a5c740cc1488fa2a5c304cc26152df8d161aba96ed2010816106c89040f381ee03cc0e652db822e068296cc00d25af005c05f52d582c20dfc0d052d3873a06aa968c39b02c20732967c51d0a814b360b0835ca53f01bc94f52b782424ada965c095253b176c13a45cb87064a722e4c5c90aa2172a964c041016d4b1e2f18278a58b0504961c7810f851f3e3e7817ca583010c03e52bfa36a01f295ec47d09551c76401881b0e3a10a295dc3af075a13d295cc16103494ade3478314a4fb49f440352b582ce0732959c7550a814ac6391872709f24abe0e18440a4cb49940bf47cf8f121f3a933c1570d92499c0bf52ada4ca1bb226ec15909b94aae3978712a507077c941529787364a5a954c043236a00a2953c067097a169c1e652a582c614740d352a382da0d6a92dc74724b54a160ab9284a54305740af8028a50b0db4942529f823a050238ec71d096520164148804a53b0584904484d8e4a1cac389476d8eda213294dc6990e6d4a661f28617084d4a5e36b835b0cb3196439b529583ba4a4e3a983a6a52300e4059528f80be01f2946c6db06b94a2e368851b0e254a260ab836502fd4a1e0ab92858d920d32941c7510a814a062ed8272a4ff0a447a8410f90ae1f62085c10f021600a2405c80b108549f640f84b2a4f71d548d752798f421faa93bc1c702a149d636583e509bd47f61d191fd028149ce0668428a4e31b7427d526f824212ca936c127064549ae02380b8a4d3209c3c252678dde49963c58878a4c7056c26f5261824e0c9292fc27506bd49762d08220a4b7077c2948540a4b31504385863ea4af058c27c52558b560f32929d1a70bf549460b686dd09f1493e07f817c8f071e0c417524d8b0e171a925c041246f025c05f522f8da213e28fec7810fb90f861dd83e0a3ef46d403f51e182b21b1c22f84dca39f182c31d51c78eba1f9a8dfc8570e410ea61cc83a8a37b07748e551b580b2016c0e651b180161e4a8d7c1e1239546860db8842a3371b1c43651918c3a19028c6c0472319050e0498142a30f15e48cd51798b0246128b6c33122d929b68df91bc91070aec91b48818a5e48ba43fc41b23f921f636791b490f74124536473d87221cf2439c1e723ed21c62e991e090db14bc8e341ab8ea206aa435c03b22f121962c0919090bb079c8d748518082461a41dc3ad239d20e601e91b0905b010403f47e18aee468238bc2f90e2d0b5e0f682d683f3079c0fc426d83d609b2135c1eb04d50c5e1ca8316842b07a410a421183d20842109c1e9042507fe0f381fe83f7079c0fd420183ce080216ec1ed05b90b660f682d887470e441d144df8a5e137a213c533084d1e463f087908fbf1f843ef47d18fc21f423c1c7e10f0506de41d81b68f1320ec3c4480b9076202a3eac83b10591e0641d87808f431f543d0476d8faa1db23dec7d50f79002e41c800a8ed720e43b5481590722052404c8511011207e432881e90af21cc438482990e620a240cc87310311f3643987cc907f21f441f475f90fa1d7a413c87d104d206e43e881a900721f440147cb90fa1f2a3dfc87d0f7d213e4278856906b213c41a47d3909e1f4a3e3c84f0f8d20ce42e88328ffb21743fe47b190ba1ec23b4c85d0ed11f1643687c48f5f21b43d7483d90d620f23abc86b0ead2036435880c8e4321fc390484391061c82420c8810e4120fe43d87208a9f20fc2a7483d907a153a3cac8430a9d1e4e420854e836f1e4c0db47918f2a06da3c6c791036d1d7e3c681b680171d7c00547578eae002a1a5c39306950d361c9834c89c314bc27044dd8a5e1372258c531096112be29884ae896714c425944298a6610a2916c39b245901ee127807a875307941d4521f83e2)) (q (ReplayFast.packedGroup 6 0x2b5c0c0803b04021e7c1b6848900152cee12c8b3a98530d8401a8d4d0192364c2bb8ad7030200ec100879d109e1e7c3bc80fd07360e643318311061248146c5917b091619b45fec36d16dd2bee1ce8399175a0cc453e4ad7806a2b5c6a640c9806a35340648ad7a3e61f0e01a8d4d05124cec98b40c9806a35342c180c8892305c41cd839902ee0e346bf40c9806a35340c0803b073208043cf879d0fa612446cd8afb00164d0c06483771afe0e2c56640c9806a353401d82010f3621240648d7f02ee363c3828d9715ae17ec20980cb8a6a361a064c7070e12365c6c78ad70a1a17ea005c77925de00d46a6803b03ce323c1cd838f073a0e64082810703a203246148bfd17722f5c33d8157023a309c00592ea81931de401a8d4d00764bbc083810503a2079c647839b071e0e741cc867f0d0630d46008bdf17864bac0ab811d00171f0c0db80cb0192002a57dc6e126862bea9a3c2f11af6193424c8d8aa6870604248932d1b354cf635e93398ca61a1a996c47f0b0e1af434386530912362a57dc4911b3600d46a68181007608043cf87e90ef24bbc0838afb09464c561cc8b7c95f7060401a8d4d0076363c30ac511076d124601a8d4d030200ec100879d109e1e7c3bc92ef073a0e6418886151b1e12443368afb16c5185618880351a9a060401d82010f3a213c3cf87790c2a124c98a866c8623192c1888d7aa62b0604977839d07322bec5ea52ef81ca038c6c592051af52bee01a8d4d007616bc33581050e7245b230ac663006a35340c0803b04021e7442780fd060e0c449028d8b091619b43708afb0c2a3392902c39b073a2d1607c865f05d52bee20d8d970b0a10542058d871b0618cc564c5d90c05185601a8663030203f418383110616353401d82010f3a213c1cd8399033e124c33683498dc20e32188c39b073a191432482eb01f2362a0c0cd1d15f6365c01a8d4d15920bf46cd858106220604672829f16890c4617e8d9b07360e6437086e3071a06746c741819a3a2bec6cb8ad715920bbc6bd82fd1b36192c01a8d4d0b0235f41b08c8f0e5e0e6c394838f073a0e64052819905120e346bc86e10e1a0a1c27e8b5116de2d8c5668349068e0c440c087850c2a19a442d87a10d5300fc10046158b02079c354832f107e07ec30a92ee95f700d46a68afb267647ce13d8d7895f74c5456482ef1af60bf46cd864b006a35342c082010f3a213c57d866b0cd21b8456482fd1b360e6c1cc838d033a47ca57dd31515920bf46cd839915f619945c3870b23e712346c74afb85fa366c6be80351a9a1604100879d109e0bbc6bd864b07360e6433686e115f6045c1c64afb873a0e645eb832f06622d049918a98959300d46a6839b073a35fc56c8ac91af60bdc0768d7d1b360bac2c08645240a4c54100879d109e47cc57d866aa62b00d401f8d4ca40b0e6c1ce80ed05d6197c6c582f7090e366a57dc6e71b1e0e6c1ce83990cca12945fe8bd706da0cc457d8111153147ce1cd839d01da0bac32f8d8b0c8a00d46a682f71b361604243866c968b2b5c01a8d4d2332106c9294ad78ba24cb46bc4ac9806a35345a28d970afa35fc56c8d7d047607ec3cb87a915222d146cb8d7f15b200d46a6839b0732339401b920516a22dbc6bc8ad7265a0ae45644b459afe2b641cd839916de4cec98a4ad9806a353414e828326792b5e01a8d4d0afa4664996879f0f361dac424841b016a0db42fd4ac9806a35348cc879b109215f420d85f695230e6c1cc8b6f05124c5201ac39b073200d402482891af22a448ee8255159247cc68e82f305f235ec6bf834504fa2dba564ca91006a01248ee8255195635f41d08d7f05da0be417d8ac91af634746cd802f15b24ce2548c035051235e46be839b0e520e7439983991b262d1468e82ff05e60be46cd86c11af635fc3558ad7068a2f440888bff06522a425a2cd7d168a4d0c17d9345874235fa9a1cb451b2635f439487331b361b043559331a5f20aac1608a0ea5f32d7c15a89f8968b00d402491f325f203042c78b44a5f300d41448d7925f229a49a18035051235e46be839b0e520e74399839916de2d8c1988b850d820bd417d93311af54be66c9803500921cd4394839900ee4d0c5a889ed05722e0c05e80bb16f2025c1e983b11b0636045be8407098e363c1e6852b0ab64be29a1cd93006a0a246bc8d7d0e521ccc1cc827d1afe0bec6cd86c10d564d0651882ad178129a61cd839914d147ce07e8035051235e46be81c9073606fc1cc8cab02a204ec534ca8b14fa0994539428987364ca201acd7d07361ca4399839919ca0a2417d8d9b26824d0c01a8d930d821aac5ff8bc104ca35e499d82991b2d00d69a18ce505120be468e803505f6366c1768d7b1afa07240df839915924d148ee80450afe32ac0a891f3027629a29a2d34305120be468e8ce51afa07240df839904aa32ac0a8813b01ae26e29a1d34119ca0a2417c8d1d006a0bec6cd82ed1af635f456493390af2365c99d827f1af14d0614493412686339417c8d1d006a0bec6cd82ed1af635f456c849326714d0e17d8d9b05f235f40e481bf073a0e645c28b6306621aac1978a731b262c8412a8150a683339414482f91a3a00d41768d7b01c60bec6cd864b1afa1ca439983990d4a1b045648ad90cd64ce48f9885916421de412a8105027632aa56cc2fb0afe) (ReplayFast.packedGroup 6 0x4d162a8855b0c0d4d0e1cd839d266703b4175532d823e4b7c98ad171027d360e56c8d831ad946062ec91d29b8b05340cd81189b4b1224249848f1aca35d46b486531b37162c38286869b17156c3054d8799b21aac65b4d4d8dc21c1c3828dff1c4605dc1d0828f06ed17ae32980ef0942484a0f6cd8715b217ac3258d9b1a9a356c1ee8ad91c56362c0f691810ba236046d24d4d87a6366a2f5cd8715b217ac7138d6d1cf6375401f92051a9a39841138649090e07fc3cf879d0fd2213c8fc887f22f20f5420b84091a1a38346688e6b1c7a010404b91aa8bd72b641e98d5b1b8a38ac0f3803f240a353470f82270c92121c0ff87970f3e1e743f4884f07ba47e433685950bd620f26a6c39b073a087410f80191a99361e6c39315265a2b641e98d5b052638aa996cad90e6a1ca41cc83d31b8a38bc715863b1bc20bc43128dff07422e0a98ac39b073a35b473f8e7b1baa00fc902865505d60bdc73082f10022038400f8d411c1a122414e82010f3e1de43f4810710fe05c405c8d0c9b0f361c6cdcd6d1b364c546685317812a09e298acad907aa389a728c00d0175366e01f8e7b261e089c14981fd0f3e1fa46cd805d15b2389c1e88e510a6a39ac2478d4125df010c96bc14d00f947ce04480ae9b3747e420b84131cd614d47284d8787ba361c56c8d9b07a638aa6cdcad91b1646046c08d9b0ba20f4c6d24d9b83da19143268d9aa3032b641e98e169b37366c1138d929b372b646c7803f0b2a2b641ce805d044a154414981fd0f361e64424875b0c4a16cc2fa83d30d4a1b847178e1f09321a1a0f6c03f0b2a07b43ca87a11b26089c42e4d9395b24c3c6c7c3d31979362e1498d8a8b2b2b641ce85930b2a089402e8cbc9b17173c204803f04021e6c42493329b0f2b646c1c3d31ab536061cd82769047208c4214d7f955635ee6bd8be49afb156c1ff4d7b86520cc460c4d4d8aba0baa68ec0e50c9211a2672c533019a06da655c9b7065626e2647c41d23012b661ce83118b5601a411242698ab6005c11240c98bb2471201ad2d700f9002e1348d8f0192347400580350832101c6728d83008e025c05c8199191d00d61348d8f019234740058035091a35ea01ac0351a9a00fc2c180c91a3a002c1db87eb0fce1e8442781ff04022b646bf82fd1afa366c19a83110cd509a60648d1d001600d46a682690a6a361c2c1803f04021e7c3f491f3076e0f641e883db1b263604655859f00be0f3425a8d7d1b160e842438d7f05fa366a8f9c5351b0e032468e8415080633946c180471b2f066c91b44518f2e1e7c3cd87ed0ed621241f780af08a217da6bdcd9b05fa323e9a28d7c9523066c05f40b381161e7c3b580b2819710ac2fe40c98192032c64747c389c6471230ac4b50923017c1e64349811e174c1f840cb819203f401a848f0912363c6c580cb240a0c02065c0c90e124cb46c983d90195032697780351a9a00ec005839d0192363c1a4879f0f3a1de4427810509221f0c6cd8a911af635fc38493471afa0ca419b8bed0cfa18526bdd2ef0192363c1a480351a9a00ec3cf8779020e002c1b28d7d25de03246c783490f3a213c01a8d4d00761e7c3bc810509221f0c6cd800b07360e7419484a3179d2a4697780c91b1e0d243cb87b30f3a213c01a8d4d00761e7c3bc8107020a12443e18d9b02e2002c1cd839d152235fc1b2817305ba33946bd86551af30bac56bc011003e02e2548c00b05e235f46bd832905b51f0e00583110cd60cdc6be461589224bbc01a8d4d007603246c783490f3e1de408381710fd21e5c40684a3076e14b426c85351b0e0f642018d931b061af427186871b1619142354491806a160c6a6434984d200d46a6803b0b060802134c0351a9a0e6c1cc8ad90f8635fc6bc8287050a365c672870b0303067c1c640c9806a353401d800b03ce03246cd858104d2060443542698192366c18880351a9a1604977803b0f3e1e743bc884f1521032601a8d4d0076002c2c180c90f3e08040c0c2bb03fd032601a8d4d0b064bbc01d87790fd2041c1db8177082e35fc6cb87070921002e01a8d4d0192364c2bb8ad7030200ec97782010f3e1de43f482691b1e0d246cd91f3020e185400551f3830209a42478d8e9523041c33686e1092109a61348d9b06930d2456b818109264c52134ca911afe09a4614c19f07360e6459dc70907190d2613480351a9a03246c9857715ae060401d82010f3e1de4977847f020a04dc1ee8cab07a601049478d8084d3339459d8d79152235fc01a8d4d0192364c2bb8ad7030200ec100879b10921e7c3b5877925de0e6c1cc8b5116de09a41a48d97185210642058d8f1b061c2c2ec838d0c1605c42c58107191f124c6cd4c29806a35340648d930aee2b5c0c0803b04021e7c3b5879b10922a446bf8b3b1af20e6c1cc8b6f16a209a41a48d970fd245fc9978d9b02e21c1c1c6434987360e6420d85fb06924cba59dca911afe00d46a680c91b2615dc56b8181007608043cd88490f3e1dac1cd8399267609cc1388d970b9a021c20d80b30bf60d260b8834895230e640c080fd037e07141b08a91034233940b98ad715992a4659d8d7b15ae2a4259dc0c91b2600d46a6839b073248146be8d8b04862cec01a8d4d0192364c2bb8ad7030200ec100879f0ef24bbc6148489020d30a66148d9b006a35340648d930aee))) (q (q (ReplayFast.packedGroup 6 0xe647308e7f1be6383412e84870cda41246ff811306ce2cf270dc00b041207dc6c34dff873a0e6482481131681361e12b85c690bb481416981ed090e37b23c1c1f7240a002c117803f0f060bdc9a1864510ba1e744278dff07ba332466c8d87090e19aa6ffc5af001608246bcc25910d9328e355866a90db05340414783801616bc0fb920504120e6c1ce87831a72337443684871a921954175801100320f746ff8ca290db21b41ee8ca290db002c2d781f704120e6c1ce804110da352432a82eb003237fa436d2051a72192401f800b045e21743ce884f0cd61aac6934783807e002c2cb822f240a07a41cd839d10ba1e5c3cf879d0ef21fa44278d79092645fc1ee83d907a6386c3c18cc91c3e010402f807d026e04146f680e10d560bac322866a8f072034072864922f6041441e846908d619ac33681d1023e0f9c363850710da1aac3c181409c37203400581e91a0a327c6808cf901ca192402f883d08d211ac25683e7079210ac67e4d79807e002c117885d0f3e1de42d781f7240a08241cd839d1af2341468a80e5091219541ee810505d6327c09b8011003209640404d79807e002c117885d0f3e1de46bc8289240a0e6c1ce8db11b7a03942448655020e0bac0b88ad69af300fc005822f10ba07dc9028d7926b2004400c8e1b07ba332270dc5af001608246ffc25900fd35e63cf87790016165c1cd839d01ca122408381711af2191432a800b03d21e5c406883d08d617442e984d91d0603247224d938856116a6c7c39b0bb64c5a6c1c29f03f92efe15682c1177d33566748d8119f932f665e884a999b01749774cbd8ed647ca659c2b90bed2b6632992128ecf039408242d18c7e170a134c32913d107b66fd82f71b81002e005839d03da482c12882531b06364c6598269007e00cc6534269873a482c129825115b24c3c2c1839d2416089c0ff85a1044a005c00682d105220a3c13d826919d2368c0cc80be85a31e6c3d8879d0fa61e7c3b3839d0b42089400b804f001a482c1138ad905a232f46c79355033605c40cc83d507b6388c6ff8e2f1c360e841bb86bd0b0e1ba42e186331c5532f63ce87d3073a16841128017001a482c1298ad9073232f466c858705fa32ec66683a10d7a04441e885c3198a18cc66a80b9193e106c5bc42d1873a482c129813705a2336417e8ccd873a482c129858715b232f42d082250032003465d83a107a2331425386bd0232170c0b886330a6a0ddc66a86e919990b4656c82d107aa38ba168c39d0b42482c1138ad90b0e0f5403786bd0b860bf43118dff07420b429a8c56304f132ce6c98cb31b054d3e072935899670e7490582530b42089400c8017009e0034113825115b24d3c6599351194532ce01f858303fe1e7c3bc87670fd24d4c1db9357020a042407180e502e24d649aa8cb2a6af04ec65e8cd907a2161c35e8cc50b8618cc66a84170a6a33329a9c47f091e12249ac935302764d5c666535987360e7490282eb0caa399a9a9c03f0b0607fc3cf8767091e4d4c244847f26ae363c9aa819f06014d5e664933d86020c1c2c3870926794d5605c8d8ea69f0e74905825304a22b649874e2781c603946a992051ac9364e6c1839d0b42089400b804f001a482c113825304a22b64713930f269e364c09d935187aa34b29a7c57f007e07fc3cf87670ef24d3c6c9cca30926364c9a8534f9b1e0f5405c8d2d02e2124c0844e279b060e74905822704a6094456c8e27269e12349a9cccd07aa388a9a7d351006615fc1ea83db1ab6388c70d81ff0f3e1fa41db8407082e385c9a78e2aa6a315fc6538cbd199a00fc0ff879f0fd20edc1e88407082e33146608cd5269f17649a5c5850c66181a713c39d0b42089400c8017009e0034905822704a6094456c8e2715224c3c2bf839d073200fc0ff879f0ece364c6c7806f094a28541948a289c4f198c23f84871522389c0ce934f269633229a7c303240a0f5470f534ba40a0c0a713c119026e389c987cd5b07aa329a713c57f007e07fc3cf87671b1e364e65e83d10a6a33126c7c07507aa035c67c4d83873a482c1298ad9196e0f546f045958c66170a0f6c00b0b2a07b23ccc499242516563cc85951b1d3536198833716c52086741848d1ce109a61cd839d04e609a4138479995b2389c4108595849e4c3a0f6c1ed0aea160c6b641ed801607b46c185950f312c7658e82b516411e666f98799044e09049878cd08f332b64713879910430f546684799807e07fc3cf839d00ba08942a8855b0aba1fa46f9803f0732182c99d8db504f61e6434187071c1a0e845be83b116f11e6673f934b0e160e2c735848d076e106405e8d0c8b2b002c6c181ed0e521ccc41086a50d82162c33d8d9315b200fc0ff83d30f321d6c2ca806d1a99165656c839d0b2a32f42d9805d0c4608949a6c55b0c05363e56c8d4d87a60f7465e4821801635341ee8d8e9013202441053498606067408c4d8f83da360c01f8d9303fe1e643ad8ad9073a16546c7805d044a15442ad93490b661aac1e98de09b1f2b646c74d93844e09146c9534b86164d0c18153498c46181a6a6c00b1b0607b456c839d007e0f4c1ee8e2f197a162c987805d044e08946f081ff0aba1e7c3ce87e90fa64d243438d4d25de34b29a4c72f038a11fc24c84a3076e13dc7118419080e33e40648e16a68f162c34385630c05) (ReplayFast.packedGroup 6 0x15749028d65090e19243c18d1905de3564372828b0cda199c42a8815109211ac1bb91e68f07158c9028d65090e19243c188590cda1b8442547838c921e0a425c39b07321b9437187939ab206060c08d688ccf002c0f4884b10b21e4c2fa86670b2e188c35285c31ad91e0e24488150fd211ac8bf837789b210248e28d5e86970d2c17981ed240a002c0f482ed06ee1e0c6938ded19e2377c249864901ca0a2442e8da110a621642e8880d107a1fa423485930b3245fc2568de1082610241e38de9085637923c1c37705da0d2c17a82f303da48143c18cdd1a520a241a08d208f071ca42f4872f0e1e1e0c534803d19ea217442c87790fd245ec8bf81770826342429a8d0094d30e641448a691b461b941d08297170d29a60728649092600f4005839905020a8c534933716a129a61ce8b4c8f0734147038289068236c21bbc2ed05ea345470a8dfb05120d046de434b85ea02341a583771a2237dc1768e1105120d046dc437783da0ddc3c18cf090cb04c4109478385da33d499d834119d10dde99d8663240a0e6c39487330732492417982ed06ee34846d88da11b4600f424980e50f0645ec082813b195e09543608db50d562dd23c1c0e50c92124c3b986b90ef220343f3885908d645fc335866d09b21aac37080c91b6a18246d48633080636b21bbc66300160e6c1cc83771a4e377c249827d05462d5c5a88b4f09560d9c1b28b610a562b1a1bbd249068234a4703803d092619240728d29001607240df839d05460ddc0a88cbb027629a499b8a7a86ef198c3948733073209543608e0d0d564cc45e0434180160e641a041ed8afe0234902839b073a15ec1a5865505d60bd417b80e11aca07b468c434b80160e646ba8e8305da4cec70a8dfb1b7a0d0613e834083db122401e85750af615bc2a3800b03d20e6c1ce865505d6006417882f51ab235b46708d711b1e35440f68773101a11a423584ad09b203246af808f0eae015c98e8d5a83db041c0bb88651ad102362c1920500160e6c1ce878303da00fc1bb8d0519ba0394244808d1a2a19541758cf10022006411581ff0f3e1de40828137027601f464f408d83da1e0c1bb8cdd240a341424480e5191600fc1cd839d0732192426f81ff011a1e7c3ce8779109e0414083866b0cda07441a54377a40a002c1bb8cc91cc23364114848901ca326401f81ff011a1e7c3bc8105020e04dc09d817122f2334266cd2051cc21224072803f00160e6c1ce8e7f0caa0bac6f98011003208ac0ff879f0ef2041409b813b00fa3342664c00b19921a948c98229240a399c6e2803f07360e740ff879f0ef20414083813702e22b5c8bc82eb0caa336409d8dfaa32700fc1cd839d0926137c0ff879f0f3a1de4427866b0c8a0bac070919315ad4d3e2e885f6a62f00fc987c4df03fd399e24486bd1ccd3326664848909264d64905c01f1b0f004405d4cc9807e481426f8d8703fe1e7c3bc80bd02e245ec0848ded026e04ec664804100fa461600b80ba9b0f137c01f81f7001608241cd839d1b8a07fc3cf8779020a041c09b817115ae0bac2ae85551b0e45e60208034a0930edc8c485f69c5f00fc0ff879f0ef2041c3e9c17101790dde6a08d2703ee38bc185800b045600fc69481ff0f3a1f4c1cd839d0caa0bac008801f051e1af469483a10b0e02e40df81c502e206941bb84a30dc21a1a717d20505e234e46a4848700160a2405e8d21033e0a8c13d84ab16ad3716070934e86970cc419b834b06da2f2a59ec5630aaa191e385860a8697198c90282d307360e741cc8331066e2f2c5eb8157095613f40bf87850f960d2c97a86470cd9219638286bd09461a1a046c08d03fd16562c2859489bf08a4005408d8c92122c072800b03d20e3c3cb879f0f3a20343bc884f08d211ac8bd81050cd619b4345811f0d8e14240ac81d10e721ac48bb886700a61f540db8757011a137a03ac053027601d242ec48b0c9246120f6c78303d90d0615183a116a107b6005803f03da216c3d0822903fd07b617793430aaa158c32282f7240a07b46828d1519ea121c33691790dc2182c68841ed85de4d0c2aa85630c8a157407682f7240a0b4c0238341167a21743528dff03da19b44328da30dce37146d948658d4a00fc2aa855d00160e744328e0d1bbe08ac0ff879b029a1ec42e1862304f60a8c70d832b066e29ea432c6450cda011c01f800b03d2219437382830f2e1ea41518e1f10e237bc6cb8de49c3f002c1cc83a105462bec0898bb883db00fc0058e7f03da38546de822b050607fc3cd87b10b86188c1d08e1b85460b3a6ffc39b262d217690282f701da2cf401f93430ac61914005872f038a217411581ff0f3e1fa41db866b1bfe13dc73b91c5080e39126ffc0471b8b066c252814d02312cf6023847f167a399c2408dc51ced2cf623f8047090e12346e28e5c8683011c01f82ef26861554322855d01da0bdc9028dff03fe2cf43ce87c710ba386c23f8e1f090e123470383411cb9387e70d847f007e37fc0ff879d0f8e011c7338e15090239dc1a0c19b023204dc1d083409c3700fc6ff81ff0f3e1fa40fb800b04120edc3358e7f1c2a33641ed8e5904ae0e642e286331d06105c1d08e77094a2d0242ed3430c8a0b4c0f6885d0cd537fe005822b045a32da59ec6a505de4d0c2aa86450aba0bdc0fb92051c36002c104839b073a)) (q (ReplayFast.packedGroup 6 0x1fac3d08200867b0cf42c1803f1b9234c4071884b1c820a1c100879f0ef2041c0828de502e204dc09d91791981212e2c1803f00160e6c1cc8707071a05c44258de4867b0cf43ba8dd900160e741518baf10ab0c3c6fb484b820e08ac99247758e0e1dd219ec583007e0a1c19e8d250d521e5c3cf880d0fd20edc20b8d3d033e1c2429684d909c634e43e2c0e70f891aa62c186a8867b0a1c2c1803f04021e5c3cf880d0fd20edc2098417067a002c1ce8dd31bde0c3c1518bae867b067c384852d09b2138c42580e50f8a0cf2425c5351c911f16326846a8f6f339442142d5868a335467480e3073a0e640bb836d06ca34243ca8d110e0a2f7c5e182d504191e5620485cf0bf5083600581e90736083c10687950eae17340438278853b0a0c14e8ce9267634423dac08d06010cfe187833e8f4f002416e47758b161d862ec860a8cd3080420486678f3e1fa41db433d8a6a373219dc7df10d1098e16e87bd0f2908e61b98b76830302340c08d5683db105c8fc418199c207b4131823907360e6419d8d19091e060219dc39b073206641c64263867611fc6a9800b061e0e6c1ce83991ab20c04181833d1aca0ebc077865308f6199c1318d508ccf011c00582090e5e07141ce839903e6360404a84f90052066c11883a102322cd403b8256867b002c187864d01ce0b6c3da87c504620e8419e42398676354c005830f07360e741cc82391ab20c0418186670cf635945e88bdd09020d946b4819b15d5199e6ac8d5307360e7418083030cf62f4433383451b1e354211cc6e10eea35941c5866905fa19ec11c4669867611fc6a9800b061e35d4183857f0c9619a402380ef10b604643b08137029a0cfc11b8ca68eeb121c2408d750e1235a219dc6a504720cec6a9800b061e1dd46ba848d1ad21e4e0cd80bc8eeb35c423f86671aca1934073848105b635a43db819b10921dd417e8d590f260d146a88dff0aa6158c343479387360e741cc8bcb17a60dcc56f47758af61b843848d59051235442e8828b076217ea333cd7108fe1cbc39481c501de194c23d86671ad213e46c08d510eea0bf4389477587360e7417e8d590dd20d145e946678ca603bc23d8d710336138c6af82fd081235641cd839d07322b8c5ea8365179908e623f8d190912124c2478d651aea35a411c8709060108e63298d5300160c3c104839d0d0e4cf42a98d6d1bfe08e46a8825905462caa19dc6a508fe0cec6d28d188677354c1cd8399067635d42468d690336467c181433b9b1e3544005830f07360e741cc82fd1ab2098e1a283a1179507b66a9800b061e338439781c503da151c2bd857f1ae235d433387750f06346419d82631aca12a40738d6909ee0b6c06487bb1abe205426d846a8f07038c01e810523ca0b6a3bacd8f1aa2002c187839b073a0e6409b833715f62f2c1328b628ccf363c6a8839b0732199c1a28d590e0e0e3417e81711a32038c01e92468ccf0e6c1ce8bd10cfe2f3a0f6cd5300160c3c670839b073a0e640f68d190cce04dc3ba8bd7179e0cdc5f6878305fa19ec6ac836717dd1e0e6a9800b061e011c6ba83030c9619ac0cc885302321ecc07082da8eeb354c0f68d190cce129c6ba8775093635923bac64b00160c3c1ce839901ce0b6c3dd87b3102a214c235866d0cd60cdc08b84a515c214246b446679a32002c187839d0732153c089866684c70e6c1ce839904c5153e5d78a15056a2f5a19dc39b073a0e64250826397ae2a145e782fd022235641b28ae483db354c670800b061e153c020823103da359401e80e3073a1e0c13181050ee61dd409887b30f8a0b6c19d854b0c9608446ba82b5093228523c1c54f0082002c118803d009e005c02f8d5b0b3208543c187a68ccf0e741cc8a7f14f60ad44db454f801608c407e8209039206fc1ce8ca702a2095c09d8a6686ef08442a582da86971a0c1c641ed807a038c005830f0c9a0b6c3dd8779020e04140b88137027645e4653408da40a02341a58ce11aca07b46ba82f705e234646ab8d5909120a246a8837700160e6c1cc82a307422ecc5dc8adb06da1a0c5e143779ab20a246a881bf038a06946ab800b07320a8c1d084a31771098e09b813b00fa329a0f6c08d069633840f682891aa107b604692050696359432481ed19c2121c1bb93431a320e6c1ce82eb0022038400f803d004e07d4131854f1ae2032426c846b102e1dec333454f811a48141a58d650c9207b4670848706ee4d0c68c839b073a0bac00880e1003e212c33686e1073221748c3879284c735942438649109619ac3528263001607a439787351abe174c42c87e70a9e21548bf85930b2e179c2018d6d0b2a358242cc03d0d72199a42ac00b03d21f9c2a7917f0b26165c204856d1ada16146b8484b807a121c42c87838ef2199e0838171017d0dde9028d65090e19242b185551bfe35441bb8d710f06212c3368853101a11ac26c91c51abe023c2e984db0cce35a4305870b04fa3562425c5630aaa1b84305478386ee35c490280091c4e34641778d571ab2158c6ff8d511aca121c324827d0f06387c335478390a6011c6ff8d510e5e071433385d31abe025c0648a9109ed199e3d48dff1aa2199c00543778ac637fc6a892051aca121c324800b0ba20ddc0048e271a320bbc6ac86e5051619b442987a90ccf0a8c13543778ac637fc6a885d10aaa) (q (ReplayFast.packedGroup 6 0x37466e883d307a244c26e8d11107b243fa6e6c597042537261ee83d521f537166e28f0f07a63bea6e2c3d907a23c026d9c25523b936c60ec813e9b4b12c47d892b691af07c41d585ab040d235646a88d70ad9363e41988109b17105c20490de9aeb187c2b64d698a8206e40de84f90e5a11026afc6550d0d212e01f884a9ab71c9c396870c9a8b1d3c8d74d3d83aa4a2269cc64b05b5330666092de9a63093c03f41058eee0412696c19924d534a61c580bc9a4b01040424d21a63207fa082c03b020934162b185550c1533e604a827494cf12042038a6699cb045c05e4cdd806e15dc148823f03f93366326830f05b533562ed827899a3136c3e24cc98d5a33064318840995f192c3364ca78812173c408875d0ffa1f9c1f8800123f1327e2a88d8a991f102c1db46678cce1faa614c8630d612fbe01f9279076d2f7620c83b697a7490c3364bd186460c941718bcf843215b25e6c38b0e212f2e151821296ef0ebc8ef4b758bb20fea5b4c05f07912cee2598b2b87ae1ac257dc6dd02da0d72545c37306da2a2a575c57b20912b960f881ef04b12b8e034925495c30e0490b4adf8e8a46b23ccc0f30f3129fe02b8212902b0a7c43544518116173c22847bb902a1eea53dc29b040129a636884f294cf136c62149b78bb6182a42dc69d0ad921662ec83fe907b179420047b58b9e103c3348c8f0bed1e96045840f015d1dd60b184fa8cd3022c2e786688cd70f5c8114669881e0fba2a7c1050cd611a409b854e8ccf1dec082454f895a1a9426b45478d021c3a26fc6a125c10b6600b83fe85af022c2e7840f22ca0fba106c20d19d90a768e383b6850f08a40fe420d841a0bf467a420d853a00fc2c182010f2e1ea43d9879f0fd208341438ce919aa1fb4098800b19e20c3c11582d705b6152c322864d042a341402b932119f10b5e0f9800b0012001c07382151a0a15242c98597075e194c9118d0d09b2161c1f8856d0812176c688428780160d14117828685ab138c911428785b20b5c2a6800904d908be1878cf0841b11fc25084a9076e3414684864d01ce101c16e834519a907a60c0808d03d211fc01f8583045e0c241068ced19ba33d414e80e304021e5c3cf879b0f421ecc3bc8849020e05dc16a8d0905ba12743268d04841b137c2c1803f08fe0834694930f01c61e5c3cf880d0ef21fa408383b708fe12642518e070a8e3822106c03f0b0611fc987879f0fd20edc3bc87970f521e8426f820d05123484141834523f634c439781c50932128c27b80c9050d083634187b308fe0e64071810702ee128c24c8e5d0c9a0b7416d834506da0d946d9820d1785137e2c1803f1a4a370c987879f0ef2199c0bb866886970b7441c836d0cd908be0f48181011a0c1c2c1803f09be160c01f847f0a9e1e7c3f483b7045e30a469e8287080e1dd4698422f807e153c3cf877905120e6c1cc822f0cce05c41a546698946374a333c47f020e039424c8dd08a9f160c98b422f81c6160c01f847f00161e5c3cf87b3101a1de43f48107076e153c187822b045e0b6a2a7c47f0932128c6f68def0a8f141c3e2422f8c9a038c005822f05ae1cbc0e2839d0932128c27b8e5d1b62141c1328b6889bf002c6768cdd19e2038c187822b03fe1e5c3d982db0c9a1264682437787460cec357433d90be1ac2143cd3d082e3512117c22f0f2e07fc2a3854305b61e94108422f82621ecc1bb41e98f6a0604046800b007e160c0f48ced19ba038c1178ce919e20c3c11581ff0f2e04c43d982db0a96191432682151a0a013c02b8cf9073612d41e692130ab6007c13c426788123442117c22f19e2002c1878858845f038c2c1803f0912123c2498d051a1234543298cf100160c3c11581ff0f2e04c43d987ed05b60b5c2a6854b04220854133804f00ae33e425a83c908ea107426c84e307e633f20f4c39b07320cf40f48d25091e124c6e9854f1bb907a619e8583007e002c333822f03d2123c24684811a82352469c85870ca61af434386e10e0e349c6a2822b050e174420b925303fd07a619e8667045e002c1ce81e90912124c26f8e771cd639742c386530d7a1a1c3838def1ce20c3c14382a31699137e3338583007e137c0ff87970f660c1c0058209073a1c2415186691be609641878b2a8cd3124c24480e30016161c99e8e671bda1a1c187864505b507a60058d3d1852352411484871a72160c01f800b03fe07a43cb85490b2616643f68d2d096a0f1c1e6841d003211dc26c84e31a62023c1f9422f8cd208ba0f4c583007e002c0f4864b090e07fc69c8797107a17342e987c31a6108be0058597045e160c01f8d27061e07fc3cb813110b519a6005822f0b0600fc247849303fe1e5c0988669033e002c2cb8def061e216e15182108cd3002c1178583007e07fc3cd884907360e641c686e110b61c2438386691ce1216e1cc839b071a1b8473b870b1d0619a614385d10c4a17d2333c28907360e64690848f092636cc6de854f833e2cea19ec33d0512367c6d0800b073a0e64187854e867b0c1c19e86671a4a002c42c830f1a4d199e2c1803f00160e6c1cc86690cce038c42c830f1bee1c1c1c68171033e041c6f786b9080e1f9c1db485987360e745e78baf04ca2d9a333c583007e002c1cd83991bb21c1c1c6819f1b82374c11584070cce07fa334c583007e0a1c334484b876e) (ReplayFast.packedGroup 6 0x1644512861d144e112496785530aa2163431692e3232647846e9827504f641b483d52e39b8a4c6412d510f944a41f61d88a288cd701b45e385bd0c7a154c2a8825b263a19ac13d829120fa33e488746f18e72199437843178e5a1c9c18b52cf8b222f1c30e89f1075226e44f681d913b616f41028c2913f20cdc967826100da4e3c97152cf8b222d564f783b113e516465e389db0752164416082ad14fa30a45aa8bc0a2af455c9674b55976a02ac30e8bb70896031c0eb877180de037c3b8881f09662eec1d884c5177116465e389db075229bc9d18591056a4e9c19b861d16aa075c037938f16b213149d5c3b116ad1a163bf83610fb60e8a2c8c9db07522f1c2de8a6f040a4e9c9d1861d0aa24eac34286a70c5a16429d6c05d00f91a9e0378b7b0896075c26283c7273e2dfc08f83bb21fe1aac353930ea7570ea49d4c3b116f926e64d989b5936a0aac4dc53a7a74e0ad46148b84a74f30a45af53a58a46495a9d1cb79056a2d4a9d0cb7b056a2d529cfcb7f273b01bc9c74b6196c20ad45c34a6f94de0ad453943178b1e0c5a596d3150d5d0d3e1a78272963b113c22a8b8893bf007c00c80d293b70ea4154cb1d13b6277c15d82a91401277e4f682b113cd276e58e89d913b60aac4ef4b1d963a0af416382b316a12c7658e82c1055a2cb2840c2df230541f69ce907d0c5e0f74840539d8b0a18b41ee907aa73712cc4fa5399870a4a529cbc23f1f5d4e5609084b0a72701b412d5391a7223cdc13d8f4aa7230a4413f9002a4fb0abc1628a0ea05b15040dc84f6885349f42144dd39ba640b29c7c11f09664e368d28140a7170f4c7ed5279865649e29c4c7310e4e1b02836cdd304f60f4c83644b3823e12ca9c3c2df15c14e1608e8314a70713e42798167242512ce1dd868b09654e0642b8860a6ff146c27c537d8a522f329bdc03f076d43f687e8f108de3142c378537981ea07329bbc68d023a45d29bacb51066e29ba9b9c59907814dc61518870a6df10248fc536d82da059423d536b828245c4357536982660c92952c3a925494d9e01f81fe90cb21943cb532b803201f2952c2c32549443e7d18e9f07ae3e1283fc40720fd3c8679083d5221d43f61ea90fc94ff166453f4ed1a0da0f547685073806e41cc8f940b1806e02c4839d32b03f90fc676b83d520e505260a483f0a6cb43a429a90e28a8f1cb43938546a6c706c40be4b278926212a164c2bf05922c9a9b0c34f060d4d7e124823120014d763a091fc978f4d6c9114a59978e0ab452c535b87520b0a441d2230587220c16182c5055e280299ed33d1dd608d475f533d849608cc81f4eaf848e08c475742cb8596488a967d2cf267947f60ec91fca6b3025c05d53578082214495f50299e8a102c814535580b6130a902c9e507a6461a4f2cf3b0532408a15fc9e5058a0abc15f89da85974814165535382da0d7a05ac0b52052101c818534380d2088275cceaf046a3ae28b9c68d22e623f2988d3110cd60a0480583d7200d4cf6806827f1e894cc667c93119d764bd61408eb0a59f0a641408f34977f1d040ec92f4966707645ae4a0d8e5a1c9c96749e5966627941548a0c96670ab415e8b32945f019c25e83cc91072efc51782ab14190b2e165888313c9488e988922326492c9e593932587522e0a92ac68d023a4682306d2551d75084e3068212a63b10c498cc06907954c5e0498189017d40ce26283c68cd740cc3358ebaa6230ea495251e1801e4782987c3bb07c212cc40d87f6a6170adc5a952f5a5d64c2c1d152e9865629c2614c7270e6219f42df86c0862f14d438641ad90be21a43df87df062e06b41d14b5d874630a43ed4b27964e0ac45ae52e3898a27d2970d1cb03ba02f2967c5250e190b261d482c8a54b4a9415c82b713d94a965a882cd13cd4a7e0cf80bca53303cc23e51218a0a0f9489052898ed61e9293cc68d0d6102d62048417204d02c605a800101612d0e02f920e85970b0415e8b4285930b2c4f682c913b10b2e16582cd164149d60b0835aa4ab0f54811524793f60d9c4f552439706488e4fb82b516b9481616182c5057e277a7b8c4091ee147ee20d84091e79479e2058f78a3cb2e4c5b8836716f1478600b807ca3bf44942058fa6a35b025405d519f885a474a8c9c05f07950b7632580e305b934e669c8297052a3d1269ccf3905324072651c0e31a71114641f885f0d5d10162028450846f15cc651420d811a083203ac23700e9461e97492e291fb075c94f488d91fa22326f6c59b1bd9212e2c1884a9b0700dc6c14c8f807607fa56fc039191d20561cd8ade83cf079c40a4bdd80722f723cac57b0f2945960669298a263056c93a4e678a064782146c28d1ccd389e1298e26a2231d4c8e550fb86da4bd286fc49b264141260ef92cea03f077c952487183d621c20d5c399035521ae0f3886a9b6701146d944a189424c427fac28f04f6419247ec2b3055a23f27d8c2b111f9223644682a911253c3e2c1848f10953c063128b269df70f4c7754e77808202ea733c0891cc317441354e5d89c61002713c5870d7a48aa70fc59b0b3a1cda19fc22b067d0c5634683149c2b14749414e098e621cb433092289c0f157c2ab85c29bff019c1e44def838206ec0d14ded8baa16142b64de58b460f2a6f0c0630399372624684931fe937166e283db1b91374e1e983d9203d))))) (q (q (q (ReplayFast.packedGroup 6 0x187418b872d0e4e48cc0e881550a4a1a0c33987110e8242cc1b083a3098a1f6c40f845d08de0ad49cd89f082ab0c5c5b087390f22074439c837307461f6c431881f0fae42cc322861d0c1e117423782b5112227c44f48533019a1a3493c930d0d5e15cc0aa446f8f822d3408e84b1062a11bc5ac445da16619dc2b58569062e1cc41719183240a382408d845d23fa4bcc353479183a218745a8891712322dec4f6839724520334412861d16f614cc48c891724521e449e98b63023a1e32412c15302b24cc45c0479185c6460c9cf46a780de27d2339c61b0c3a245c48c89ed245219cc506862d0d4e2de2342d2a5062e2e0c56a93b127862eac9ef8495823e1a2c0ec874106e61cf48fe87db103e218c59d41b187520c5c39687310d0a187424a81b1066e35349e08b5112322b345bd9229072e03340e885330cea0b8c90291830cc2046c0e08b7f08ba2b849798b6f0f2220920d8c495075206c21acc38106b143ee29991310d9643ea0d8c6850c3a0c5c5d1923301fe469496f8741216619d40d884fd041e0d841b2835913d60ad45a7420f83a2083c1d141b181fe074439687270e220d841d187db0fba1dfc3c4813f036204740be850d16c942ce30d8619062e42cc9db82b512194b7e0e88b5116f62d8c1cb80cd0a66047409f877d0f7e1d7c18a815302ae0b4c5708b6ea34b1cc49e08ba3062e1cb439381d101fe46943a093b70cea4814171811b026604ac3308db108ee1dfc28d92dea76f186c30c8317216648a4996c2b5121d46963968731123248a433a920505c6046c0998661027e2dfc22e91a49f8306ec2a0449587521a1430e83170e5a183c3988fc1066e35345a8891712322b345be8b87072e48a407f850f0cca1ce490282e3038204cc5bf868b276e12549de8b8108ba0e3427d85fd06bd3f061d4923307521a149968b61174603fc7e053d1a40a04cc26b532d8e624f040e8831716c22e8c39c80ff0cca2064996891916fe4f6c9145233a7a227127e0c73903a2199440c93dd16c52e8e5be8b57056a27ca5b0cb6113f50d6630c872d05ca0d62342d2a5062e2e0c56a9325173e1d040ec80ff10322eac5c793b10a1a1a145b58ba306c20e041d1923316e52e8e0ec87410e5a1c9c3878663265a2e8c8c182df05ee2dcc1b28fc08d0b07643a0872d0e4e04749ee8db10cc61a1240cc0ff03b20dcc287873d041f1f6c3ee877f0f1220620aac68d023a0e5c39c81d10f7e1d7c41f92eb062a055410753df898a2e8a9eec11d0d1a2cb28dcc3bb095d13861f2815b0d9646e4270845d05a638228d2d1a525e54a8e17292a2a7b704cc90253cb82c24f2a9e6c16106fe4f321acd3cd06b24f660b48274a7af0e5c660c6c90d1633029eaca6f13654be697c8b84a7a71f0448b891916c648a408e84b1062a2dfc237c2d308dd4f4656682b5158d4f3e08e868d0f6d4f3630c872d06b60d740fa82e504ea008c91453cb8e5a0dfc96693bf03414f2607f8b2ca78f175430253c582c20dfc16f835aa7871a0c50653c183e207d419053bf8bbe33e29b1d3b11ab520669b1813e892b4bcc24a881910394ef6298872d0c1e143c9db8b8127762dbc16f92a2a7774c34364836d277321bc37653b78a62399c36390fb90521c823e7d0fb06da055c3e753b5a19a14d486a52338fba1e2491953b38b36170a9d8c5d50c0d35d63108d748f23055c3c852a58c464a929cec1d727394ebe172835aa7571ce433286aea64b0cdc99251e7a3ce43829d4c015004602fa238c47122b54e9e294838b0e2545c68b88db08d0b1a14387533f821e0e8a998c51923854c660b08ae0867b0cf425952df8fb61c441b083a28963218c258866325bd11be396873108de19dc3305311808e04628c3c7270e62461a971c917123215b2967cd4d267d4ade0fa83af0cbe15b2461c8c1118615b25d4c4d5175148161718322a30f19c436044b18d1e04843968731103e1f04258510f85c649b2174c2e906b50cf6345881b067943ce22780c7085112c625892b708ba0b4c33050b3912a224c2b64b558d161ac218bd0b316aa0aac16083171ba7280c26883b1140d2d5618b84d116aa42cc6e982b527564e8a864cef907ba43ca859cdd321660c5c8648dd3062e0ab45da84d107622ee2864c4d1221d42ce6e9831716f213449d44d3d815a34f283dc163034540061b386c90cca1bb2744c0d30399374e18b8c638e4e46ba614c09904e92016898880522c927960668429824210a24dccc470892318a362c20904b119ae1b883370e7910a61dd868f0851098e11f82291d8d083e362820f04c5164686483d32165092e1258233047a400218bc317259e16444ed866b055630a4507466b862e16444ed83a9185228c218bd2cf0b222f1c4ed85bd137219ac1558317142119ae4dc8591178e276c2de83a914660c5e300863d062e2f1c4ed85bd0c7a111c967861d0aa61544335829313ca374c8c991e11cee48126e9d3311d1127965e385bd0c7a154c2a8806d04b64c749888cf9230e0f5c4f249b9a59e2f1c1d485911372187439c8dd303b20aac19b8371140a280c1d185f10fb61f6440f8857141312cc3788a09098a281a6e9c9db075216445e392cf0c3a289c51285f10892374c102866b93b64b3c2a9866b20f6478413a8e7722ad41ee7448ebb19f241b613d8ed69ba72f1c4ed85bd0752) (ReplayFast.packedGroup 6 0x19ec3604bd1a7822f425e7d3c102664da49028bce981b0a148394b1ba45a4f6490b494f929e2372579cb1b06ce0dcc5794b1b96360d946065257881642fa8d2c9cb146530ce0e081c70146457a166d1a5059a30ca900d20108324b7212dc07d04b5493e7b380d71dc9085602b8214a48f143c927524380de115c2d892338d16488e08f930e9397272c4e6836d14390f8e1f19284976314943884a139762284a8fec51d24ad46fe03785351d4d272e1b3837313953d5e39687270a4a3d5a8d2cc33056a2f22859d0b314652f6e130825900ba282a5d8cbdb059a2ec28aac26104b201049d650f381f211ea777c3d51ddd2f6e8aa8bda9957044490e4c3398660ae45e14a318d1a0cac5ae4a1b80ae4dca50cc04100f9284e50990f31431270e4e18cab066e0cc450949c39462270c1948a1aa2ab0ae45d651218a4e4a0a884c1b90a812ec615a8bb0a1e70adc4fe50b394220adc52d506d86e62d724b8c013004202e2463c7910656231a4a7c9710652253a82fc40708323e3281ec58b0c0503c607893789feb1d041d14fa981de04627abc6830e212d763a08b5c96671d045994f278b0e4eca6e9c5a3078d35362c293b2953b0a8c54e4cc1a07a0a8c8294a0b8e6a1cb43938a0a98c717741ff4c1da27e0f4c8864bc18b623c6c5dbc3d522112eae049809103992cee006800f01a529f603183ca945b41b475d45df8bbe09d2214c09d039905ee0bd815508521c9c8d782c29417169411247db85da0d7a214c72702f646bc0aa83170e62186c30c84292782282c15587da94170c5c30c861b0e624f040aa8a2d0fb71f6c5054a2d8e624f0430c861b02aa0c5c15688a31417443c2b6442989961c9c8d7842905820aac6e944298c3a183c2148a01175a2edc8798bba8853187430782ad144e284c51580cd085211245124a098d164eea4dac14f0399200e0ed8111244a069403c807702ba057c01481ef03ea0c023edc933058222623ecc183017d1f5e16f8ae103820c8a3e5c01f02311f067db8fbb0d563ed23b8cff5203609f480444e1983a11246084495866e1252238c72d0e6211cc3e04427866e20620bdc17b02aa0ea41acc9b5055a0b0453e417b82f60ea41ac41b183621df21f1d1590ddd0d660aa831705860d6415682ab1142228c9148a330c3a289c30c872d144a182c2f8844907c6273483e8a25144e11c42938a2d07f644821f1c5f102e202b428880bd1f3e14d47cb435982aa0b0c30e8a0f06b228040ec8a110cd61f6442b87db103e0dc45028a030be228221acc1550586187450782c1176e031c0eb8bb5089602ac3b8417b82aa0c5c5b982c317561f5c1608931126648a430e8bb7018e075c39687270cea2ed422580ab02f64df456d417b926224cc914835917660e4c33a8bb50c3a2edc299872d0c1e05c41b48157017a282c5dc80ff02f61e143e58803104e1d7c2708427023e2ef41f18bbb0a3611cc2794a0b976a1c9c29293c30c5a15047ca81b90a0e470c5de47d7975605545b98a0f05860c5c50083370e82076444b889924521874502872d0e4e19d41ac89ff14060d8c1d187dd0fae1f543e584e11416146c388870d071618b44e385410372470c59d8a06975705545b982c3062e1cb439382ad0556228445192290cea0d6450e8b5904ca2eac9be89cc97570c5c45088a3245228940aa872702e20da405e80ad1e9a2eac514852527863d4c31685070a8228b40dc91c2975702b407f850d1e4e3d4c17c870b22ad283e5d58a0f05822f025d5c2ad055628c25b9c38723d52d867d482811f592d662ef827296770dbc07f850d041d1ac698a86b0941b19949ee49f593ea0a5c13e905e93eb414c14090b0928f45547ab48cda5ce4b92448c29304f63ee243cc37f10452096176826090470b9493a44718a4211c23e0c2e50cc11e464668331128d05560aa922313b60ea42e091870f2112c62588b628f23488c30d8619062e42cc971473d8b464c72237c6c105ea09820aac46f09a20552353c01b079511be2378ba307621a169d189ee8ce71c1430544b1969a0ad44f4446f98c605560aa83a927a90cee0ea83730e7a0cec9d5415582aa0ea497c41b182b21d7a0aad2a50e4e183c0aa81df03621314293854125e2045c9e592430c3a18b49e18b610e7219cc9d0846f0a660cdc5a88b7f16de12cc1cb84b08ce71ce44f389f113ea27ac1cb8533096612c634586c9104511be0eb93a1273e0ad49ce8b5883634a9418b873103620cc419b932507522d8c48b891927a248a222ec2a316a506c622e81550362187418b872d0e4e4f34237852924b60e2c316871288df2e8c3078b610e72199425893a1274614cc285846f0ce60e4415a8b4d169e1a3436491bf200119ce39c8b5116de2d8c1cb86c90d1a1142258c73913da27bc4f592470a16400443c87df03b20e8a237c6650e720c5c30793a1274614cc225850b276a1a1c32a918308de0e4415a8b5919822d3a237c73916a22dfc9eb8b6e88bb05549cc81b183be4a9418b872d0e4e2e7c9788b83171e4ec40d893a7175506c60ec87410e5a142c0d88b6b278a2dcc1b3933f200106c633281d90e821a349ee86af01fa21849e5885720022dca0aad2a5062e1cc41d481b102aa0cdc9928d4d27822d4448c8acd0c3a0e5c91481d116f620949028533019a046c099878d16fe207c25941558d0a)) (q (ReplayFast.packedGroup 6 0x12dca0cc4871cc5505e25a849709c639742b18474a82b051c5d5541381c24c9aa07c8350a2950162ec856c993b341c64e8cfb1942157430a52d78a6614bc04785d307e54ad6303860b0c3a1d1436887370d32216a11bc6490ade20344298236a42312d471445f38b9e500c8b185f2a3f3006408c4d8f8f4246620f3c1e70101359e02394049a9714cc2978d4a993b341c66f90df19f5127e249810285ab127c16a47678a5e48422b7c52f0a62192423241e78ade1544297853103ce0f6c1ec83d119a638a402f8491096a398c243864908ca1d743f38c9d0a621924297848708ca205c3bd8137029a350c01e8766993b286403e8d0f005610541db4a91808e2a42241c52f0a6219242418c9d1b1e119264ec52f0dc6120c289484b812e00a20f3c58507b60f4464e940f0b1215542a8852f03ce32a465f803f080a332c86f84b5194a0f34249917f00321f9c9098835092e484466744058a5e14c442541e78b1214bc29881e71aba00fc2028e211097121c32492b523f1101601f85550aa615bc6b38cfb053e1aa4425840508fe12342498e191c4a0b546974d678a5e359c8fc87e30fce1fb441a94031c321f0c71292118dc6144a6b3c48d09263894697814d2661079e2c485510922017c25a92d71ace079c24992ef1a75079e01f8551092212d402f91f90fd61e84a098d071b06079c11392111a75504e0209411899601f296bc05f0ade14bc29884870c9211943ae87e7076e45fc015803f25ae346aa07c5890b0a15bc2a8852f0a6238b46b98cd7092200fc25a8e65090e19241db92b5a38e119264ec5590aae154c2a884150826100c6898c9b1c5a335c72191d3086e010402f8a2f238a025c01492b5029e01f2040c081193a0f642098e810b0a3a1264ec081193a0f6c1ec83d1082a1044209840319b63a047188d171cf23a14723859f168610d424885d9019212ec273873722fa1c0c301540d8122025c22054038a6614bc2e783ea9cd3090c6474d4b81160fb2040d4031a9600f41ed83d907a2336c7408e310b3e017c24884b51cd21224a04875d0fce0edc2b785831aee095402285c7099a0202a05c1750a295026297853101ca119aa03c3371659500ea0183db19b550160cc9236a807010c1e88e312803053494742db8c9a0b6a3a4c74923d14ffe240884a850f160c1434d31808a017469853fd873a1a5c39b483d814220f29f6c06927d94fee1c58714a7f316ec2da856ca7ef1a5436053f5988a115c51a53f38ea218742a081bd08854fc60328224a7df3e741e98f80a7db16ac1e553eb89961a8a9f4c55b0aa6171a934d13124d24c0298dc58126354f9e7fb84071fc5195e32d86570e6d4f9634c87370cb6130a963c355258d4a162448a34a2b31ce4364928522b21bb29f1c6510c9e1cda510ca5306ce28829f0c5850b854f7e34986910ad94f6e3a791bca7b31d2c91f86910cde1b029ebc4590c3a4f563a88640895f206c25753d3804210029e8cde9082a33c25e9c57f1072192c5e953cd86fe4b328eac3ab00be01e48ea4dd3878e374c89dc5a70e6d42f670f85c29ddf3bbc85e51398902123489d503f845208ec81f480b8c2e0eec364880b24e51dde280845f227104063bb8100a7973f4c2479100a78715742e146a78ac21a9a9a6c55126994f0628086651511018e1e6806308814ede02f807ea74b1cb4391863aa70b1cb4391863ea6ff16dc2de8206a6d3170499ac74b0c8104262c1848901ca4c9a081c1090006040a972c59f0b892fee11e8d8295f3173c14993348b232be45fd836d184501d62c892e507a242e2017c02f00e921762bc885ca663066c99853558da24dfa6a6c62b1a99208e36b8822a6870cc49c252a38dba4a8a939c61724e5360e2be8d82a21f1a6c88748798dae21e298ec6d12749467e3509368a22f16ac9a146818bba467a2cdc72d0e4e166c88b86810e1d2cde02f9354865f2cdc98e832f18314c76193833517c90cbe1978bd48d031a0498e53158862379288bc62b26293e3e88b84131f1d29ae53593c1276e30629e0c33506722a529ded3bd0826106c7b353bda19610547b653bb883210447b353b786662aaa9dac9a11352117c4cc52df96f24b7c5674f8f882a100c7c753a780be37929d1c04526f14e862d1843523254e7e1db939b8a261f9641987e49f13101c7c45383813e13bc0b7537d9e7e100c79e53798b1a030291ed38310b2007c909923c968f173c2e89056841f03fc1074b2996422ca41958b1e966f2d1c59f832b166d4dce5908a65066e2ca274ec48d076d3a5674a83d31d394cfe91e88589e3312342408f189f8b03cc9094a6b94d62d1c19b8b3e9d733f2c2438fc484970cd41978b62848b092c1318eb8845b0914116903e9f53126c7d450d1892612248685331808e127c7d453258c9219b298ec67b0b8d4c562cd85850b894c3e340930e8a8f1cb4393870f0a8e4c3e33a9228a4a70a7c92950f38cbe43ca986c57d03fd4b3e1ee90ec962b4b3c539444d962a114c2268b02962b2c242248b14a5e7075451852e983de080c01452e7a59e4ba453c52e587b21642971cc1918222bdc54a8c1717aa1cfc07f81d106624f7296fc36506de2dc24a7c36917f11e463c8894ea5bb121c7f752a5840a181a463c32b066e2a023c8c8c7066e1e4293ac5850c0d3e0e1ea8f82a40b3b341ed9064a0e7) (q (ReplayFast.packedGroup 6 0x260461d897f087a110425d83c30396081c39b44e991520f6404084871cc60f4490844738a6614bc9d98d4d0c3a356ca0e8c3a88e30b440408411090e105420184931c7633fc69993311c6d0b960f388a909920b441ec80810a66111c17287270a6e1d4427485c30b3e10f41d8941a85cb22a426484cb05a20f640f380810a6614bc0d78447115a25ec82482e5187a2aac4c289871616317407f850f0d621cc43968d7508e211cc3308c0505a61f3a358c43d088212d41e181c30daa13ea172c5330cca26245568c3f161a0b9407f8b490d620cc45f3839d02661a845e886d90c3e1cda4bdcc550cca315a456c3b1115325ec4568539098a22a488893f491531314456853712f60b4426489d103ce0e64297844708a61154454861d149e146c63b48a9898a14bc21e83ab09760f0c52288a90e6e1b5636a86d90ad927462998c3708aa28fa4bdc8ad0992132c26283d92852146c28e897b13a2292e38f81af154630446248a6b1609274626284c9115a0f64a14897b0a3a146c265871f035e115451489bd14962744535c33720d9293e1ec81e70e5a1cd430e93c7217a104c73e497b988e115452448ad898a132c26482d1149e14cc223845308aa28fc5e28541037a291c386c61d08810b461ec81e7088e0b4445684c52566132c264897b0e1a29aca148533088e114c22a8a3f075a50b41fa8bc50a8206e40df88a9148e50842db91cd09ed2f163a88a4694d70b4445684c5099613241d8870d888e079c0408a4f092629ac1d685330a5e2a9c5508aab119e0fd43328aad0e8e1b442a0870d037e4ad2535c44725660f640f38a6b1476111c9598c19056a2f12535c3ad0a6614bc3588331066e29ac6078c1517aa0fd4a154a4f888e4acc1ec8c471546304419b917500de28d24bdc3d9010225ec2748c11188e2a8c19b943092f70f642088e6c915b111c1ec943305a24acc4bd8a37075a079c040871f0a5e06bc298845308aa31d42a081b903c6077ca128a4f149a22b451589bf2386274c26793f307ea15b4528859f066e39b4358817716b931d638f852f035e14c43a687510e8e320463d8c2d18ea320c1fa84d10c062afc19b8b5d0dca50d251bc5311826310426784d1189e2a9419b917500de28da4bdd43305a20eb41ec80810a5e14c422384e928720ec44bd8c4b189e0fd43a686b70a8206fc51b8457189a18749fc86d50e6d50e623f84470d4a199426b81e30a821d443a3943798a2114c64154358dce39caa19c5330a62290661c85310a661154520543187b645d2a17c3370d6150861d684ed08e65082a16c5c90b8e167c9f9542b8d422f3a358c71f035e06d438c86b0a853132c262852f18f22ae4612833722ea01bc52242e580e60b92274c48d1cd90b9619c917485a30b44297853105ca10e621c8c4a85cb139c27184e905a213f40f380810a6614c422385190a6e146c28e82e528520ec462f542985a213a4271851903ce3224223808109fa139c29b851b0a3a0b9429883f528521874301942b08a631d2a15c413090e3992a14c531088e110c0e587370d6e5094a13c45514a61994528542588aa290a644c3d907a238a2172c3ad0a6614c461c897b1882314458383f50cca313c9ef84d5154a03fc1728d750886072c39b42e5835e14c433082d305ca1f3c60144e985a214bc2988c8909d2312a644d42509d313a427382d107b214e429b9427086e10d4a148a2f092232240e654298b3e169c64c8736a84f0f1c6e9859f19315096168885b8a5e14c421cc45514990b4621c82d10a72216ca0fc09f080145d638f81af036a1c648ba53e58e6210d4261485b88720b441fd885b096a111c9f281cb0e6a110a9f2c85b09720b440e6809b1cb9216e21c82d1010214bc42d84a5238a0fec9f284871886105464583d118c233ea9f2cc97284e318625e84370399216e040843905a2216a4bbc5330a5e1314630485b8a5e4714200809b10b634ec6838493082a1314621485b8afe121c2b7875d0fce216c20a8039076d216e64581cd097a0f4467d443985a20f6404084e309ce13a4a1283f7098a14e429b851b0996132428e89771cc6121c2b7875d0fce50a41ec8c99075a079ca0f942b025a073421b843909864f9442d542b87b2010ca11c3db19a525de1d681e712ee507ca0c94230086322485e861d0e6d32261ed8c88a847507ca0c812d0232130c076859f284525de04083ad03ce25dc209942b09261154a16860b193550b685e861d0e6e22a4a0c542b991a50ac85e4977875a079c040942d092645fc4bb87e307a25064406856f192e388421a8736a85b34ec6468487217a25dc30e94190e6d50ae6468413082a351c66f917d12e25062a14cd4322fe10541ed8d0f2496334aa13c3d11c41509604081e707b20b4427383ad07fe474ca0e8021082610546898d0f191650648be851b0c05508e330856ca843387c2b6541f8026009408c47cb801e1f2aa0cc59d0d3215b2168c0810bb20b441fa94190826507629984c50a36132461b941b987e199461e541987b239f41e883db1c5a2d0c66b42d18bba1764a0c81e707b239f42ad82d0a83317742f0855b2836188c1ec81e7010214bc26285370992170c64c8737082612dca0c8c42a837506c2ee85d90ab6079c168c4470a6e1324168541b8bba17642f083d9010214bc2238c99098a14dc31c873718ee) (ReplayFast.packedGroup 6 0x194485e89d11309072e29780250a62312c040847f08721a9452b86870c9e19442b185ed0c3a1cdc0e58471086a032420a8c8a8bdb14bc2988c4b010231ec9a385ed082a100c68991c51c8529ae51c836123d5295e0128a538102161c2a881e50922322250bcc1318a2109c55249cf8a622c1a4d3c6510ca6456a330c61d27c610ec34344e98b16182a0b6c16d0dba0d6a21cc0250a6213a421c86610762313a330c025010214c422384d50d7a2a942299191157d10e6012808108fe111c824813709ae1af464481e509221884330844701021ad440c91b30a620ec4628843918052066368851b0e6e06fc2a0478786e628e236cc59f092113a6012852f0a6231f429780250a62111c04086bd232204f663d845318950096297813d004a13243c3443b8b16161c31c4025887600940de84cb0d4a034404084e907b60f4465f8e271432467c67d8de32396036c4e144e9888e04f48c884e8887700940de84470a821a9409e81cb08fe0204297843b09764f8c39b8d9b0dea1a1c2c386390db107961ec9422827b00940e581bd08fe0204331871f0e3606cc0d781b50e32111c40c93e32092132c26485410a3613f46cd86870b0e18e44d3843d12f612ec8d981e50279269e21b8c88915b105468948a9908e4d3a40cc025010210ec40c86bd19112066012843b0102187440c456b8ab215ac34341e78822104c7394025804a11fc04084470992285c0f3843513a2110c25d89a7082222b4238c413193510d62238441082625ec30e93c71151079e0408a1703ce132c01284472092198c38f871b036606bc0da8719086a110421f861d096a11c416884fd03cb294c0f28b0908ae273a529caad151a2984554836d0b6247fc9c086ac886b132423f8a1703ce0094265844720921c7c4e88443097610d45298a57155a298454a850f0676231c1ce88ac94af0204331871f0e3606cc0d781b50e3207945868aef15ee0cdc1b38a55a6d60f7c5994a5387324acc273873683cb198c07f8b2d066e0cc45298be7183607948c14a5394720d841b691eb17f128e628792ad248d285e01284c9088e146c50b82e48f9f03fca0341e7804a1324223904903ce1f3c28d8a178a8206e48b584b5142d1f3e01284472092079c040847f09921f3c27e8541037e27449f186870b16161c31c841118b2115c51d47cf804a111c82481e709921f3c21a8a1793a2110a21ac4bb086a46ca3e7c025088e41240f3808108fe13244e88443097612d43e789a78b1628e434347cf88fe1f3c456c08127c61a1c39b858709ce0f6473647cf81020e6464b8c9b0912104c646921505fa32520f3c08108fe13242658447088210fc172861d096a4d1c23882d109fa22b409ecaab161631740f38c04804b111c50b852f0f9e0094220843f0c3e18741d584b50992270404084c91e4e132c297813d12f6114c4d3856c827b14bc09e85b118a504f604086630e3e14bc0d781b50e321ab473183db10ce12243c0813d154d03a62d88e0e804b0eb43e7844708fe0204074847b096a00942218d750b0e3222527c5870d0d07960f282f1074d285e31083c3088503a6264844713a2110c1e180e893a3020430e843510333c9c64440e987b2111c22184bb099611fc3e784c901020f6c4e887371032398c66984890902350c73680430a7231840748187023120662f083ad0b0e20624e8c1bf193215042c385c31b3645ba3e7c08113a219c404087cf142e28e651c93e2942f14bc30e89c1990a114c62a47cf8e3206d40d7852f0e3e020432986550cc61f3c2658a3927c6187421a84df142e2cb44e04a17949e0cc45fb8457142d28e632986550c8a14bc29887bd8016325c64880e708da205c64987bd19b11f3e04086530f9e04a49f293e30912325a3e7c52f0102195451c87ce949f460c543832b153606ac4e0c9c108ae2b0251cc52f01fe28e419b833123062f648de8ae894730204331871f035e06d438c89d38d5e219c3c083db028127462238441099205ea4c2c0810ca6195432284530c5214bc2988e3f1bae398c073846d10221ff4a0192d71a9639f46db92cb1a1d25fe1d6858b280925ee040858b115b104c454c4031c85059e0b3802889f7070c21b84fa90b70cc48b94819a7a615b23e7caa708aa27023c3cc5508aa295a36cc6d914aa114c51c46d988aa115c62944e989d214bc2298457147113a62978c5308aa2952239c43d087e1cc40e384c288e313cc27a872d255d10e628781e781fe079a168c16d24e1079e0d981af036a0db4238817c81030b4429881e70102133c21c84e908e61ac6a128c4089d3111c172853118a21154529447381021d3422384392092135426781e705a214cc2988473037206ec0de853903ca13e427a872b0e5a11e4220832315622c4460f8be906522062239c08109aa079c2988473154a11544df447383ce02043a684470872412433084e908e60d841d346618a622c1c22a89d289d3079c298847306e6304c22a8a2a88e703fc0d981af036a491c238c7870efe0f6c09e443983ce10e2172c7470d6102060f380810a620b9421c851b0a3211c4a1280810a62509a238cc4f18a2199462044398a5e14c442d8c4a85cb079c297853108720b4422382e5256235a2172d43303cf22a426484cb05a2079c040844705ca1d1c23884e908e61984358c51b22124d52330c5330a5e)))) (q (q (ReplayFast.packedGroup 6 0x30dc60787cf18790f7e087816b088e4acc01280810cc61c6c29981b3035e1c640f284cb07be079c1fa43df8b164d1c34387510ca2194c81641e5804a50ca0b5c0250a6614c42648a40821f0094040810f09921af46448b6903c9043e28c8533004a14740878b0307622c3a087c5190a3a146c1fb84cb010214cc38f802502d60f7c6af810f155e2adc55a8a9713a2460c541410f8102146c28c8719036a06bc0d985330e361c7c33180250a3a0fdc265816b07be1a1c27e845308e213844dc8373066e043a238c78714720d84951859088a7319463887cf184510e60128533087228fa0b5c3f70996020438c81af036614cc38d8663004a11c422986870ac605aa238caa1186e29ac61f416b8c1602f40b543f7810214c438c81af036614cc38d80250a7214dc5888c3908a61a1c1fb91cb183d0f7e01280810cc61c6c29981b3035e1c6428c83df08a702042c58553004a25ec8e9816a87ef31ac62f86630a1e1e1c1b98ab109aa31a4887810f06562fa21facb0307bf303c61f8aa10f0e30da0b5c4131159059e0b5816686ef0104425433b8fca14520bfce0b091e34aa09ec2f506b503a693286ec804b03a40128081088e1d443a3853725620fd481e81e7004a1d543a8874d0a6204f423f84c5146e313c2d88c4c827b03a401284470a6e4ac41fb853f0eaa1d1c3a8874d06761c8c04086630e3606cc0d787190d0e161c09e84cb02fe322425a92f707be11c41bb8c5b182e2c242138aa887bf31745558c19188e2bcc51c8b0a86ef16c42388e6d0902398a0bfc081004a1c8c394833b01d21d343a887470a6e14fc22392b107ee04f4343858702c63184644413d8d0e161c2988c4f189a310409e89cf02c6456c2f592131b0e068a09ec53118a2143c2d88e6c81d300941bb813d0eaa03a426284d102fd03a601287550e8e1d4409e83770d4a0cec040852f0d0e162c2c3853703ce294c26583df08a6460c84090f305e2305429783370a162b0c560836701d110ee04086630e3e1c64357413d804a14bc2988751027a10ec01287470ea20ddc352833b010213ec262868689f70204331871f0a5e06bc0da87190b0e0794265806d26d62b0221dc0250e8e0ddc352833b01021314343858b0b0e189c3148e7c86ef00943a6852f0ea2270219dc0250a5e10ec3a687511382020433180250caa10ec3a687470eaa0ddc265852f0676460c229c453066e0cac543445395360cc45ec433b804a1d1c3a680810cc6195421d875506ee13141ef87510aba15542e184cb0a6e14bc19d8c3108a6305219dc6530a5e0cec64384fb15850cee38f87190cc61abc43487df035e3fd41b086530a5e0cec1b883670a16208c569450b8a5e2a3c60584fb8b6250bc73184851cd90dde392871f0a5e06bc38c853118fe30ac63e84fb06ee14c42978c2b02fe0cac9368bf089f714bc298836106e60d9c58b91451811043e376810f1fe910ee01284470e461c9c040865309f610ec97b915b0a16155438f81af0e9a1d443a387551592079c2f684cb0c8a2c345848a6115de2bdc58585b1066e0d9c5ae4645810217b432a91830102198c0d7871925c619146248aad18ba2f9c07f833727b9191604086630e3606cc0d7871906e619143308c4714722aaa330c71f13a211c2322cbe117ca109c54045ed8e3e14c46208c51189e2c1c6098a1713a2443c5f1450b8cee020227dc43d09f6110221dc537004910d6981803b01c647d2012c081086a128c29880250d6210ec22b84550992132c0408435094600942978447188610e4622851b0732198221dc4350102128c012852f087629121efc52f099231e42658ab90102198c38f81af036a1c6461283df285110ee012843b146911c655180810cc61c7c0d781b50e32304452583df866e0f7c9b5443b810210d428d84c9004a111c22985ed148e10ec343850b08e24f8a2f6c4530c3a291a285c0810d0e158c3054435804a0204331871f035e06d438c84470a824acc0f18435098a132428589bd149228a419b89d28a17111c2a08435099213140f192b3004a10e604086630e3e06bc0da871908aa2a8c6088c4700de10e221ac4470a82078c95980250102198c38f852f035e06d438c8531086a29346158abd18e6133c037843918f910d6223854103c606e495980250102198c38f81af036a1c64298843508aa31046098aa500de133c6278439866e4daa21ac44725660204331871f035e06d438c8531148628ac4df84cf093229448b592f7066e288452a417f8a5e14c461583371579009621c8447004a1a9423f817f039715040f184d682ff05fc01280810a5e14c4223851b0e0a312c8b7845318f505fe21c86a5004a11fc040853114ae1a1c328864f02fe072c39b8399073a30bc5fa832b1925072e298817f004a1874a1b417f810211fc21c86a514ae1a1c3278651004a14c422381cb209205fc4e7850b086a18742298b18886b412438f87190a621cdc8d98399073a2bc457e8ae720020cac43a8863275505fe040847f08721a9452b86870c9e194c32886451abe14bc298817f0f7a1cda0bfc61d14ae143c040847f08721a9434380250cc61c7c38d81b3035e1c64298843509ae443c4c289d10bda47ac1b086ed10ee1e2420a817e93a30cac19d498588a62fca2f6c453185910d630e80250a62313439a808108fe10e43528a570d0e) (ReplayFast.packedGroup 6 0x1c860b88721182e26223dbc3ad10311c8660c84c5004e00740118015130e208c4be891d0e720744298811f0d1612544518935072e47ac1bc89550d92055c94387b70f9a25d43908b3f178a260a464c3ad075e232260cc171182f155c2b283ad0c164ea42f6493b87560ebc49684df12752c5e1d583af0d161a3458b47b78c2e1eda60ac1611569304e36486c712b930461dd9272981f031449a4c0b9316149c4774c099336149c47c4c07804e00740118015104530168f588a298070f948cd495b92b60b444cf4bf78752228a14ec03f0b06101c14e8cd097eb160c9b34bf38d2e0c825f8c16106ad2fbe2ba8625115321c420487a911512fa628d84cb228d1a96298852f08d90cfe352833e97cf160c5f74be3912a249c5f0c2b9121d0fde01b83f697b31d3c8f4490792120eec48345f78b9e10242fb48ad85be0c8418f872b11592f163098934842b166410a4b5585f60bfc0d44b4987aa3dfa59fc3ab075a187422c843c8a37146c5344b2d816e455a464c8d905a2232258cc4df12912c5e47284df11e529a61d683af14d12ba657488f0962b3e8406b8f1e96270eac1d692011efa18cc1e98f8c9623045c2554b0f85be0c0a560c51d15812c361b686ee9617136c78a4b09803a0054984807c960f0ebc867848721a92c160e081bb03492c0e1d583ad0c3a111257ec61d08792ba645e801d002a222c03e8ae895e3259c4998af095d301bc574848109123a9a578c3b111d92ba61d78ea5091e3c4a573c3b107560ebc4c0897512fa117c1dd93ca9583058c95d493383be4a4c48cca8f1147228c48c82ad12652a3e547889505562262547c2c12659259e4788ac103722a3c455929312ce2b4e1608920951f2b0c2ab8565075a2a3c4bc4ac195822b0e011801501752b060ef81a68cef0b7c33b4abf8d2e0c8c0dd91d0957b15442ae85b50c892ade3638e670e72199441393b882bb057408681a4956b07741c281a495674d841854ab1a3f640a2557c1db20f52ab639b84ed15412aae38186f90e6d0f8e1b683e2955310ac42c4a4394862ed41598a24954f020c552c2c915474c241544aa18cae11ea530ca6113c12a6e265849095330c9454bc5a70d421242547c60724012a3637d8c9e950f39ec20d8d0c95070d9c3774a818836102c7204a418b4e1a54248423f847e4d7c5204a7b8c3a4e9a535c5d50bae1cda530cb3f056a2cba52bcbab1d1129561b789d694a71a3c08f938d24dd294620490be949b026404d85e687f3033c1fc4a4b85020a8c2e88dcd000a09aa040c74b01010ac652582b3056228a2525cbb9058e281a523c27f0072036c8f94a45811602ba521c2c70562280a520c23f1ffe08d480a4a3f8c7a05ec30587450c8108fe11f903e8f4f0ea454c43458e4a1cc4320426d868a1e9c1364a37854628d61a28b4e87f30fe42204a21823e4e3497d47af80fa011412c47ab86c20a3c69c47a382aa18ea3adc75b13b201cc4d9475b80e201bc53245b389c643ca2cbc14f23c1084611a86250532165c2b889d105461eac3d1875b0f5e08442d9832b1c35139e2f084e70801285e21593ec8b7716ec9ef4a0d88560f2a4f2c4e308f5274e34b926093a30a8c146446b800e11aa4e7c5850c66180a4e0c48d17b926fe2ae85550b8d26e61bc91e8934f196417549858a6a068a4bdc58b0c0d25861a882ea91a3160453d48cf8902160c5ee48ad83820d6a3a9c75323d121a636b93ae885309c404c842890cb139423a484ba1a23ae2411c8d1119e00a240ed18309ad206635885ec85b7039c16d47df8aee07ea3e7c415081640923decfa30d563e9a2dfc5d9080116e62dc85bf0ad91e1e3c88961130e25e44c4894911a2076439c8a0c841b08346704757882a102c71947558ace1564305474d8e9a3d9c2018f648e9b105492b471f8ac215642e144fb882613ea38dc71b17260d9c5b8471b86e20d8c603450b8a162c52358c5650aae180a357c55b0aa6170a33bc697064519ae170831e8cc31d0408f917116a9195695081a08c8b48a431d462988b24a0a2f6cf8f0a6a48022c8c42b16851516944879e8a7f0e741cc851996ca2de41958b908a170e7c97344fb94da10542088f9e89c31af492644dd8c2e2792238c5d10bf507ae02591dc811307ac044875688d70a8c1fb4453812a39da226c5811a424c9221dc0e509161924235443988723efc2438fbc8873124c244909a87ef02241fb85450a86084e109826a87ef07f41fa87970a921ea413543f590ca07f21efc7530c750b96280888083cf140c26e41b38376472a0d8c8291039043e0d8813e810348a43204025888e14c438c81b5035e06cc29785330e361c7c0408663004a043c6338977099613245598c6d03ce2c4c9e4833718424acc53591eb0e1231ba0f3c533021e009429781e725e230820f3c5310a5e0094299810f18ce1324223925b18de31b42658ab3035e0cdc21d88690fbe19ac5cc41e585e2460a0b5c59f078d043e08784c503c9043e087816b004a020422381e703be496c8248163134e1c8c27c86870aa6474c80f82fd0345079e087816b088e4acc01280810cc61c7c29981af036a1c641ef87470da20b942a083ad0372078c27b865307ea0fdc0f3858b0e0e48f442c85d9096e008404b856d087220640bf861b089a143469f81731a150fde3e582fd10b21c4a1facb031542)) (q (ReplayFast.packedGroup 6 0xeb492d81d52566150445181bd03c602e421f820f02fa23c4477888b09fe0f94225911482fb4acc09f850702fa22ac4c580a908963e520bec8a306ca141c18a85690aae15942af817d03ce23541f488d283cf1d040f3420f862a1d0409f8027003a008c00a897911da208c281836503cf0cdc10741d5a4b6136c3a3831509fa079c308834d130623b459f8975126a185c06681d511461b0c0bd863e83ab056c365852f0726009c00e8023002a0eac1d7874103aa0d94152897d09be132c4a4925510450d360f384fd24b6136c1a6893f11c62cfc49b9131105e1e2c39d88a31a7a243a1a6c1e709fa496c26d8393062a0eb41a688f7162e2cfc477861721f61d0439088a2869b184427e84db062a1cec451836512da2cfc0be82a50e7e2632152c74102b61b2c29783930d16220441787d50fa2210c152834c82fb228c1b281d5062a1d040ad83ab075e137c265879107461f743c487d502fa44c407f88d28e7f1124402473ba4b60eb4390d3a90e4118460f384fd09b604fc4cc8979167e262c49c8805089622aa0f3c13f03ce24e415c88aa83cf0c5439f84fd24b6136c365852f07260eac1d683af03ce23b458b8611108643ec3ea88ef110211cc479461187560eb43078611087a23ba0f3d25b09b60c541d68ea111464ea40f387219f1e1b0e38591ea83cf1cfc27e815b0d9614bc1c98027003a008c00a83ab075a0ebc5e289350a3e1f5444081e712fa2fa426f8473104625244ba81d1279d147e39f83ab075e2f14421868b0d1a2c644be44db827e265c1d8898088c7117c9ca44258756121c7ed441f87560eb41d78fdf1fce107c7e943e9875a0ebc98343bd9dfe0f4c78d4315827e266c1d88986827f04fc45b8941062a264c59f82b9135d0c5609f88b709a223741de851f1356007400a83ab075a149426289a300fa01bc1dd84631df10506037889a827f04fc1de851f0ad200742ab85650abe00541d684d10a4a13144cf88d502822cfc457807d131a113c037897d07ca3c1c782841915862c4a0a0c5650abe04fc26885570ad2131446a89a10b6205040a9c01d002a01f20a0c3bd09a214942628e070a3e0eb445783e900de3c2209fc4d1027e136c45e83bd0a3e2364013801d0046157c00a83ab075a14944118507110e02e422a80a90bda4fbc2ca8f94827f136c1de851f075e047c341814111ea07440a9877d0a4a12ac07e86c3027d054e1de851f09b6050447a81d1023e14c43df881b084a24f41cb875f02a6055c4ae938715c2252c169833106291b0e19b8612884b0ef40a080c30d06147c2ab83ab075a1494259898f167e4d8c2224141877a1a0c08f84db0d1614c41d583ad0e76118430983910e820cdc9ae814114420d843be877f0f7e1d1c2928f570e221b0c36988410e421d7c0618425088a255c1b288ee8e430564390473b877a1cec3be878110ce206c97d868b0c261d0419b8b2a8e770ef408f86130d060ebc19b8db101fa1494255472182a6056c4748ae1270e0b4c9a188e48c272dcc451451f8a3e29a226dc3bd0a560ebc3418b1088c307440eb888a87cf008c00a80b722ae2f8a1dec4d107790efe9cc88a2877b1c843e683bd003a00541d583ad1c0e01f426d83bf117a222c47b8dc50b6201bc29a8f1b1e12101c47643bf89b6007400a807d098a1c843e683bd1c0e11841d583af1582045c293881910b612ac44283e70cc60efc30981d7116a22c45e085051149184e1d588db11b216c45e08cc90a0a2f1226dc4c50f9a1c841de846108fe0ebc60488dd11f222dc08b81d7077e12aa230c73b0e7226ba1dfcac1077e0eac1d684610386136c30784451322184c49b44db95822064442885b0cc6136c3b783e71992237c2d888b491bf03142d8893e8edf22dc062894089b72b0440c846102a6221442d84db11be06a405283e711ba268c45b89af023e01bc22b875f01bf1dbc06f43e7803a005403e8e070ad2155c2b2855f075a1a2c46a88af13420fa41f348df8aae15941d681890c0a17b44c3868b12f923261bf92b8910b0e441c9839711463054497485b8a6214bc4cf48198d861b243638c13278a232445889a91356252c2d8885a89b72b041df846102a6070c8d084db229e450c8de88a289b7234c08f898c88c32ad448c43bf803a005403e8e0707560ebc1df83e907761184231881900de22d426d88b690330eac1d788dd11b6136e2d88bc109b6440a231c3ab075e3bfc26d8efc88c322c44d488d9248626aa1f4c5690aae15942af83ab075e23544d188af1342267c03785b116162f021dfc5690aae15942af83ad077e0eec46a89a3115e26841f3c06f0b623c221dfc3ab075a43221dec3ab075a2cfc1de888b114e2b0429384c5116222941df88ae877b2cfc2b48027003a155c01185650abe00541d583ad077a22f446984c51582149c46a88d910460efe1dd83e50a0a43c21decb3f08fe007400a83ab075a0ebc03e84c51032302c477898d110a2b0408b806f12ea263c2828f071e263bfc75383e907ce118c23083bd077e00f41d991b0903311fc1d583ad00de237c1dd88191df2302477f8407130d237e26283ad11e62b04293899f12fa0f942828f06903301bc0eb938f066e2fda3e6c721003a00541d583ad11be23ec56089ad098a26943e689b1167e265445d807d13120eec03783e51df11f364a182b91175) (q (ReplayFast.packedGroup 6 0xad449b40c586fe09d41ab40c3821e0ca40f380cd018603a4011856507560eb406280c7126e19dc16f8392819b030c18a8b0311320334453431583ce030c07480230aca0eac1d688990cee0b7c18a839383821114396925e862b033415b8990854b1cb42ef835e83cf24b4062889a82b71a5c192413f86f64912087c8a306f22f64074c15b004e0074011801503ce132c41183ab075e079c26f839302b60c5409f80e90a5225e42758949114a1184476852f072a04741988c0f01fe043a074c1e70996007400a807d054a0e4c0ad80e9027e009c4aa8979114a0e0c037811907d2120407f8ea687d3009c00a811915d10a960f384cb0726056c074813f12aa25e427582a5070623b428183e887071b4c3a383830a524c640ef81610e220bdc0d242a583ce132c1c9815b07560eb41d7925b08e6107c4ba41e782b60eac1d781e712fa10841528975077643dc22788a4883f056c476813f12f2009c00e8023002a208c08c80ff083d0a960f3815b08422cfc4c188a5062a0ebc2d884571c0e44a20f3c15b03ce0a94210c15b027e112c4bc42a582b60a941dd897c854b10741c9815b027e0eac1d78535220225e4275850305490e4e0ad89890726114428084ea8727130c27985690aae04fc343842108a20c54332850d0726136c28284230e7214cc0ad83ab075e1bb4437883f0d161a3458c815b12f9146e1d683af12b5143673a85351cad14161d5910d0a6a43fa261c361180a14341b08451062a19942b48557027e1a1c1d583730986132c28d85350a09146e1cf831508a2199421085690aae04fc343815b075e44b4244878689870dcc1b08451062a1994261450d86c2114418a866507560ebc26f91eb11460dcc261c50d0a6a130a286c5690aae04fc34383ab0a0b2bc47038c1c89e71b1c275c15b01d20eb41d7895505a2260226dc4510ad2155c09f868702b60c541d584db131225d43328b3f1c0e374226dc4510ad2155c09f868702b603a418a83ab075a0ebc4aa898912ea0b443328b3f1302381c28085351839130e228815b062a130c22884210ad2155c09f868702b60ebc896844b8896451a228c15b027e25e2210c15b027e25e422584db004a111c2b48557027e1a1c0ad831507560eb41d7898913021ce433286c709d6117c4be84df08e6132c4a48975180e0e54346833108421142275c3ab075e0f4488344db8ad2155c09f8687075a136c1d583d121e9136e0ad8315098719944c4444b82b603a41d683af05a225521dfc4031f150e4e1d691190a6a448a172d1531ed1075624390e483a71cac388415b87620b9409f815b133a03a44ac88a306fa47aa0adc13f075e0eb4074895905a2265c1df81d311e2056c0ef81d505ca228c1bd929285cb04fc56988aa83ab23c428286e1075a1ac43db819f03aa24841b89365080643820eac8f10dc21edc0cf8c0483a71b8460c415b827e03a44ac88f106fe259a074c13f03a60b941c983bf05ca074c1c9813f01d20c5439c815b0aae008c2b28015075a075430580bb2401075647885570aca0eb40ea819f0c1617b20eac8f11582265c28286c903aa498c413886f150630120eac8f11582265c1f28c0b167e07521dfc5f112410e9e7c891de87270ec4172c31503a61ce436485690aae04fc0ad868707260eac1d783a7158225e44c086650a5e14041df84df12fa1a2c3bb82e51056209c3ea85350a6e218c437851f10861ab437589830c1e16bc2f48638877f04fc4bc81d3074e0c54560898112921a341a6897d0996140429787390d920e4c60383312756217c430883f10ae2f1480083bf13050e9e07488ec869b118c0d882e483a7056c09f817d933a0ec44c440e982e215a42ab813f02b61a1c18a8027002a0ebc0e980e90a5a0d341b6817d130225e49e08ab70232132c4be434d82b60d32074c15b01d21b241a6c17d1311074e0e985110a1a26720e9c9890a1e25e2074c3ad075e0d340e9872b01d213ca1a6c3ad075e1c8c29b84f283a70d3407492ba82fb05c40ad8c1681d305c42b48557027e056c3438315004600541d583ad017203a43db8b3f02fa22ac45d88a70cca14d4906840b082a44620bec15b0f6e2cfc29a80a909fa055c2b48557027e056c3438315075a3e3c2f4853902fa4c043c4887703a6267439c8b0c83a70eb47c785e907560ebc3788995089648342438f9281d313f40ab85690aae04fc0ad8687062a009c00e8023002a0eac4c48979114a1ce41b686650dda074c43a8a3901d2218c41184cb12fa14d406d868b21fe0f4c356434d82e215a42ab813f02b61a1c18a801d004600541d780b9069a0e9c4c48979114a143c3328b1525de2a221d3c023002a05c405c85570aca0eb43059200869b05c41d583af0382130c0e2815b09fa13ac39b860f182e056c18a813f131225e44be87390cca14c4504420f9b16438420390e882fb0d841b283a71145056e28d84db02fa056c107834d027e25e428183ab075e0fa4265897d08be0eec29a910087d322944bc8171004e0074011801500fa208c08c80ff237d0d36107841d02b605f4152c8ed08b60e2c499420f82b6079e4ba8b3f126a260c15c88a482b7056c09f83b103ab22ac49c82b91331056e0ea84db07522cfc09f88a306ca0ec4283815b131649a445541d5876204fc47885290716259a0bec4db0e8e04fc01180150756) (ReplayFast.packedGroup 6 0x1c7c33d8302857707740fa81ef02220c020eec2bb057a077447042bb83ea07cc132922d057a47ac15d88ea857b0d0c0fa81f304ca48b4010801323d6224c15e82d0868747ac1a14395856a082a1c9c1e30a810d0e10582b506850e463a3928a868707d40f98265245a254c0108013016e0d0c48b41dd92e207721a1c36903b90ace10582ab055a2282132c20b06860e4413282b303e61d541c9906887230e441a191eb04160aac4a9439383e607bc1a182b304160994149900487230e440fa81f306ae05844b84391856607741a142b387220d0c8f581f503e60dc41ba82b317e223aa1c8c343041647ac155897286870e441a1820b15ca0e4c2e082b712490e4e1ca88c112560e440fa81ef12520cdc1c9830106060dcc2b5811711c10e561a181f103de095c0fa814d06010e4e10581f103e633021c8d1eb122d0d360128e04868747ac48b8fb104150c5601c932e85a302dc0ee42c783de00840f9801316590af6450889d06ca222215dc2bb11c20d9448942bb86c60dbc47342b3922e25cc1b58952854b07bc2ac81f10ac2095c2e241b18362220213cc68f0699082e48683a912620b0444b41e79ea609ec7a041dd83de07cc0d98f3904fe40120d9c27b05223d320bec4bb07990566190831f0e4a06ca0a9c1df0a4e068a0a1c3bb0e3904862d08253243d046e25a8ae282030d6c1ab85e319f103fe35a86bb0e6d03a604b926a814f4bbc0a1805b00b2463203ac62d0c6a4f8a038c86b00760402013c5850c05008e76083d5208100761ea83d31de9005600a801d17c2225200ec015055e0b1444c4015802a0774493401581d2007400a8023004e1b84087873101d21d2c2ab8565239d008e074867f004626641d88982804703a435d80270dc2005400e8153014e155c01185650c164c143d1827517b60bec4fa402781d2009c33d867f02f9009e00a80e902a6029c1d58075088e009c4a189b112a21d2c59f93f7132a13744d24027951e184a00ac0e9003a1af40538027002a0ebc03880ff08fe212c8a68b07023609540a693488237029c1d58eef090e056207fc0e9003a170407f407181d200742e0807101ff133c4cc407181d200742e0847f09920ebc1d68153004e15a417582d105a6253405389a1276a1a3c0908da4803b054c038811b01fe00742af82231136079c15d889483cf029c07488a31132351410592211d7d03fe08d815301fe01c400a801d00fe079c08d81530abe088c05380e90aae008c1d583ad196e3afc7708ee304160f4c77586bd0b8a18bc3198eef0c863bb42bf82bd058e22a44518ecb258e1d4a0f3c0a70756079c770411b80e2054c4858903111e029c074811b117e075c2648b3f1212241c529407181d2135413c8071117d09e6039806f111d01c6038888682a72a3c0a942459df63b820adc3d507ba42e20a9c0e90d2e228c0a9815b124e17040878abf05ea2c24130415b81d2228c3a7815a83cf0f44772415381d2228c3a7815302b748e40d9815a82a703a445181e702a62afa0f3c0e90b82077649f82ad1169054e45180e902a61d3c34b846e82a7046c0a94159814e0eac1d790b507aa3b9a0a0c68f08c5029e05380e90ad2155c2b2855f0282228c6a28887118a0ab4461414181d2029c0a082c109aa221a0a0c0a701d215a42ab85650abe1354461411b89aa03a2087c74b0b821b02061c74320e5029e09b801d0aae157c00a807d014e48e491d80c306660cb4451810f0b8a0912087c0e90e96472c0dd815b113603fe159892c8187223c48082ad11fd029e05380ff0046030c2b2827901d21afc2e085570aca043c4b68b73237a18141f3410f81d21704128815b037647444b640ff81d2029c34b801d002a04dc03e826101fe2a3c360874f114503fe07486bb05f62a3c8f488a2819b1cb438840c587ba41c2053c0230186159413c801d002a04dc03e8569004e157c1d582eb044a031445180cd014e227c44c889504ca03fc087830f07aa40e2087c3ab07aa4132053c0c3018a228c06680e9003a157c11280270ad20bac00a813700fa008c08793db00de238c05b80a7121d043e06180c51146033400e855f044a009c2b482eb002a04dc03e806f01d21d3c011856504f203fc8de8023002a02dc08788e9122a029e0538e8b061e3a3a087c0e9075609941518ec307a63b1c2e082b9124d03fe764830f1d79033600e80230aca09e400a813700fa25140a0889b125a033447280b7122209940538e8c819b155c2b2838903ba254488889110c0a253413285ef1dad031619480c48187043c19480c3018b226c15a892c8187033408780c301d219dc0e3839f114e2c0c4b640c385be03a434b87d70cee070408780c3099e0eac1d784df01fe031420e81c1075e0eb41688137004e00540f381190a5a2b9a062c0230aca031447840ff82360ebc1d682d110b607641c880ff02b21e3440f83150a120a9218ac9a5133a117c8dc42a583b20e4408d81590f1e20a43af878506e6300c923897881ff009c09b801502e204641d783ad05a20d0c07483ab135a146c4cb850f01fe0eec7ea8fd30a6a10947e886bd07b23f5a0f3c0230aca0312066c0cd021e0ca40f382b51275079e07483af075a0b4409b801d002a0eac26782b5127a24e422f807d00de0eec77e40cd821e03a401183ab075a19dc16f81c1038e03341528444819b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6cc0208da30fad0e962eb9168851f13ac9c4410b84fa0a3c08582951e6a0afc1d288070b82402c130825900ba28641e984cd15c6401a403c3a5052a09f4147810b1e6a0a5c806817b100e18cc80483d1200e204c1ed8eb0902701045a1940d0175201e15f827d051e042c6a882951e6a098412c80410fe701743ebc07d029e1d260a38597975602ea1d2c29504fa0a3c0858f350586481c05e410b8216176c139929d013a026499d8021057e0e943a4817b0b2e14143a286d30c02096494b87ab8b4a14323a4c5c10a1e0982174c0210e5a0c5c2ab82e91415165e15f83a50ea6042c2ed8273253a027496582950fe60e84147817b268214147a186ab09d23d1a287c59723c2051c0e64505804216dc2c28631252e14321d2c10b0bb64b2c14a828f0fe60b0c8f487490e9e181428285850b163d0c3558f468217042c15f42e7804200a4112816505ce0402085c7ab012a39dc1d287ab012a09c467c855b052e0a3c6b887f30042095c75d880702160d6409d8fad24d6011c0c1810100ca1f5c9f8410b902602dc2878161243a01940854813801a011c4228224900f1eac04a827119f2156c14b828f1ae206e40dd81bd020246347d6813b06b2076c042800d100d0e963d5809504e233e42ad9207074a021496481b9001a095c080880785be089215fc2a90ea60afa3f9c7f3051e09f414b82952006405c9658f36900b196c0e6480381da00a23f9d01104f60a4c148905321624b2c7b047d9a6121d4c88891e110a11f5e173826f00511f5616089fc820b041498147d193da27a419589f88f9b1c94398863e8f7f006407d812314311ede2e78cb28f6b36cc94e93908f5f05543c788828f33160464747918afa16047fe478f8ea218fa3c6c037148905262e7814889e313c426d478b93a6171c2ce92608f1319dc27c47879e6e404c0ba8faa8f0b0ca419b8be48f030814305412b825603ea3bfc1bd24ed1df61ce88128eef1614972476f8b064dea00dc64900351d7e0c181cc8e7f1cfc240848d1fe51cfe96e8ff88e770ffc1fe85e109ed1946343873b0c9e194431786370e6d1cee9e1868683f715f40fd47218cae4a6238fc7450b8219ec061872b0d26185c387471d8d5a0f2a378c5db04e6028492846ed80ba094c92e46eba34e465236ac7ed10921ed2365c8690a191b1e18782148d8716842e246bf8b0232ba33ec575007a0eda333d17f007a199a338c2ad177119b600b807e88f7158c2aa8606856f0e2c0d2423f801a46120ebc47b0ca61b3438840c783ae031a0ecc1d9047e28c408e82090b5e4e4c15b4367951629741b38a5e827b0bec09e44eb8cfa19c42864469a6d217048c3855688a307643a09376858f1ebc04142b38c9615e437285d10cda214c3d487b304d9006e072848908d1004e0108013003622e41c382b28037004c10582ad056a0084275891680271144105801b05720ab415a89250026245a00dc02100360e14159401b8dc2224c3aa82c68027006c0f781f100264c2403e82568d63187422c81e324b10d26238916306910ace15988928d5b019c6f042758cb6068a050c0a10bca09d2347c0c908021784389468b83b62ce40d04545a6da485a0d6c29101ae00c42a28bfa823f011c08f41438e820774195868d0359047e04987d881bf143443e85c2818f031c08f806f0286037a2d1c5a104a617120d8c5a3227505062cc805705460f043f98a7e810306c40a04015802a020233fc015157916ee00a85ba8b7300542dc4377802a0dda33bc0150da919ae00a94188c8b00543224167802a059a32ac0150ca9196e00a92a08c7300549bf4617802a4f62309c01527bd184600a930e8a8f00542a3460f802a30ca2f7c01517a117a600a8bce8aef0054974456d802a200a2b5c0151ae915a600a8e088acf00546f64565802a4bb2085c0150215157e00a92a88ab3005491f4557802a48a228fc01523c5081e00a82068a3700548b0450f802a457a096c015025900a600a80288a1b00542b64505a4fa2962281c50304f649fa281d00904fe3cfa27dc6e30bf113ce325931a89d70e1c49544dd8016073226dc1c50e6d0a76240829c898710545234287888e13ea131c03f050d08b6116826283f300fc0fc44738cb6219207ac0f512c111be01b88d088c715fc4e044618aee39a222fc12b0cd5115e22c93f288a3223410543f98c3e0fe2012c0251a6d112e0128cc6884b00947294423804a393a210c0251b11107e0128dce87d300946f543e7804a36ba1f2c0251ac50ebe0128d02875b009472a43ab804a38d21cfc0251c950e560128e5a8687009470e42d1866e2cca15bc33726b909963298798845b0904116425b866223f211fc329177d07763a092788043082c15b8021047e077413282ab07120b42010c23f03ba099415e826503ba159c01083ff263a096c10581f103e6246c48f892307ca418c15190428577069c8a8920084b70aec1ca825b056e08fc168c26503ba082c010856724b611644af844707fe258c98e896b22ca201440384ff103e259426784d1098a25bc46584b312d10af622c925a8577096c15b88a106c6224a15bc1f503e60994916889d04b60e544a9423f83ba09941c4823e84b709941c481dc847f0af415b823f0576006c0f781f10026096a11fc90503de07c411f42b784160adc10582b511650af60fa826503de) (ReplayFast.packedGroup 6 0xd41018205004209bc433807505d2223c2e584dd07a60b9c02f92ef058e07840a781470586195454c863501561c7c5208a6b0c1502ae0858a0f0ee20bd43a7827f20960c3c16280ab015a27223a7cf4d1eb60a8c18787d51759172e67a827f1b45137601a826f00ea0ba43a783d904fe419203ac035021602dc1378867049e080c010827d052a33a47aa82af0586137431a83d31e9e017c97782c7029e1954421871f141e1aac7ac80750de606c42ac44dd87b23d42137c0b72676201a05bc035105600d405b85cb253a027405b810b253a176c139826f116a007205bc03504fa0a5426e82af058602dc085482b910e0a5c14a88ae8b9722341ee82e889bb3a341ee8f5485d33ddc13f906685cf3dbc13f9060816f0814174825e806b042c101802105ce13744508035037207040e188930126196c968805f04e2172a01ac4dd0216080c45080350586040405b8749a36a1d2403e41018e521cd431d40b79142053c08584dd0406228417391e1143202dc02f81950202172e44c85cb07a615b614090da8203228450c805f0216080c01a835923c213741618857049e0b9c9df827102024c1445682f5141e15b485790ed21ce43bc19b86e3110915b61e9882a89bb0b9c052810b04064b2c45188a1017a02ec16280930122478408881db0ada1df40a381cd09ba02346d18dc31bbe0ec418282a3061e128c5d748a185ce042c101801d017622844588bab145e22d62d5825e9163077c05e48a3a5e202f2450ccbb07ba38322f4c0171161172e83383d320c10b9e0858203040a008415782c305ce215c421886510f2191439191ad25990b9e08585e9055e0b0c0528203259618b431a80bd0176482c049809105ce478408881db0ada1df42e588650e0a0c1444dc08d134d219644d88a105560d8c4ff45cb86ba172c64f42e785ce097a2f4c2af058618f413e810b040a008496582af058617a423483a102f61904391874510864b34451473d88d205ec9ea45e9a0ba0f6482c42e7852e042c1018205049e219415782c30c7a22941888a1715c601a439e86a10bd20b9c31d87230bcd229679083dd07a63c0a30fcdc5040a0c4457193ed00d2460c35085e90c3e5034170857690cb0824005810b049e09f4101820500424b2c9ac82af058603141888ae30b564fb40348865230618740de88130c6a2292157d2f116e61d4c15740c5916a031476748b587a60f5476a48b18412002c10288b114d61cdc459c60b0d9a1432458c209001615dc112831d1755221e44392cf05320f747bb48af9f460f7474f48ab8ea218ea454c74b09d6229e30986c0905305140a581cc803b007441448a588824fb46e248a39136228650e836b1465227e388872b0b5a081a44eca6b1556182a44dc2c1055a2ecc1b58bc284df09bc3654899a0ce0a0487642af855e22641568bc906ea2b7244cc9d506ea296a44bcef705023b321aec35d0db61b2a443cef705323a4a43ec8871ee521a643482c48203025408082708ee31dc413f887c912b027c42c4893812602da447d03704fe3d22446cecd04fe3a4a445d3892609222614b82951e6204ec74f488781b6035c779488597be0cc454f466f8e8a18ec18b817b0aae19bc9c4485780421d142a3863a85d34a742ed8273002e027430582e90bfe4a741398017013a20549c385a90449210e42182c1055a2f0c1ba8ada9087215c42147bd852e0a543de486f90de0a5c14a8f6c8ee31dc47bb486790ce09f414a8f4a91030a04204906290fb419c355906a90eb270c19b8331055a2eb2409c2090016196418c8a6b0a190b1640982c1055a2ed2157c2c5055e271c1ba8a1090df3d8414c90b090d3251c05091e705323dc2433cf6104fe414a432c6a102662eac2b24863a0b6101c82b46cb8042081436548618e561c8c360485b832a062c0e6485786e22952421c9cd06ea28ca420d3e30cb20c22417c0e51c5d19ce2c586729057437435590a48f57162c3d5860a905343641ee8ef0904f076c3e447ab8c021d1403a86f30f55208e86b83d51de5181630285c30a3f184c28f481f8dfa4f8a40dc5510ab6157400a8a3e903312f41e44813944a0aac50145058c564a742ed9281013a14123a7cf7707b23dca0d9cc9f2325042e0d9810b057e204c13082570b42206440f8d3919f2154c3a781b30216204c15f826104ae207c40c8d39012a09c467c8eb511060f6c80d8637236e0f5440d9018903f20642d0829305223de477b8cf90aa6207c3a7c75323d21d3c2e1481f812a09c467c881911060f6c8718637236e0f5486d881b89762b8a40cc5a100424a742ed8585002e0274139850d22921b5c1ad48138366114c08588131ab206cc4038d38902706cc229810b03660a4c1488cf51ef2201e94e8099013a143a3f9c14713691dc63558f7a85cf33e404a855b05ce09c2266c6d909924f820d9c1b302164014140901d057e133413082570ee23ad2266c1b30216401413f8f390502407426687f303c2481c8bc47f3910618ac319901b10260f4480c44cd8366042c802827f1e7201046ac82bf0fe609620d9c10b04f60a4c83484cd057e06cc12b8ecd0ee316843b8875323d21f5e3a793e08ee3220c31983db0ee106ce2668293021609ec83481b300821f5c01ac1e1240e00d23ebc8830c5618cc3b8881307a24182266c10b057e098412c805d04f6)) (q (ReplayFast.packedGroup 6 0x16e636b86db0b71177e1cd8737097f46dc3c243b586420e1e395882486b73bb41ea90ba8533187c1e8850282031d4426a817b0c8102ae14c8aa70532008c9ad80ab06b604041c3435b804602ac694835a876702948f083b31a5a07a21d9c041262e47849ab4387808202f405d8193282a47821adc02305324d6c0d580ab00824d6494f93170176327c16291e101221fcc13f83d31536059213fce6b080e38f20b2ce23080e385a055d35b0156004c337935b0156004c14c80230df60594443875504fe05ec34c805f06a509fe9ad80ab0c02059444385ff00461bec3a280130c261cf439b416585324d6c05586010bfe008c38587070e8a004c12782f9070e0e0417682c52502229c3de8a0f026e489c1ad86b109a2132c5b4867f097e059413f8dc901c6192c1d983b50e3e1e0c99b867086a71d142b2873684ff3d7413f904e81574d6c14c8023015604043e09157115618645ac85df18520d4c28747c1a6b602ac01182fb111617a20b2c4bf0d5619fa055d35b0532008c0b287c10e7a190439487550a060f64055473da6b60a6401187350c3229ec34c929d00fe1cf23e0c29902ca008c44387550d320a6402f8023110e4d6c31a845909b91d5694e807f0bb61cf6614850e82cb05949ad858d00261cf20b2d35b03560a6401182ed049e1d543de8077029e0be4022801302ca0e3432d89848f7b0a648f082c7253a016c02f84bf063e05a23aac29926b6008c176858d05f6093c009810f17e6184c2ed84d505324d6c0878a41097e0b1426783b10f820b0433887c082cb327c3aa858d136e1ef40b24887a6760a42442cfc3218a43348bf91c700350a46148827b04fe0602148cd51052233a243ac6dd0a5921be92086c10d2e0892432c37904e10fc61f8841708323db21aac5e306a920962f382ae900f2d1425546dd8dba4d4a34cc0ab07a6187a33fc67f07a63e9413f90828cff3e1c13f9074897f12fc1e98f6304fe415230fc80704f60a447a742ab8556281a0b4c35910ea283a0b2c2ed06be05a40b28576817f2eac05f4299a6b60a64009861f062f1d2c33f863b062e18644544085810a02541bf82708c3f4d6c14c85e982f622aa14cc29913b515960d883cd0d3215621aac35504e511a632b9212879f28a454e8a00815702ac13d82911ea90a662f4801326b6008c12f8209001609842c682990e8a1bec2ff85a5115205ec39b82af10dd0a66130858d04be082400585e926b60f3c31a8781136e29ac43292a705320c421e7c26104061634011825f104a17a4009935b08d205ec32087250f0226dc1e7886487f30d7c1c643cf80d20c442b2918307f20f3a2f4c02304c20bec2f4938902f517a6011935b1a520984024825f0026187c31a80bd2416327c05d81930bd113761748a8d07950d6e26e835a91031ab41e6487980ca087214cc1ef00462094102825f0646460c10b8219055e0f34415829904fe176c062486f80460e0412f831110560a6413f9281018921a62d293f090cf28b414992f490cb031413f882a90af17fc3a286010df6210e157873685330a64415ce9507ba3e0a411c0bd070a008a14cc2991149088e2d28222900f3cec13f90068faf124c8a0473f891e1cfa3eac73f09262a223e0ca29137a0ca450a47bd8bae1e1636b850c8ee34a6c34e850c8e9f1314351471f945229241958a148e1f195c25546558db61432137c55b04dd191602491ac8a0b1e1428245cb88163f8a2b6cf3108123caa282c33117a913ae275848f09264352275d167091a3f1a26ec4dd1f6e09fc79744dd8f821aac13f8f32897f417413f8f6a87e3416c13f8f6886b73ca413f8fb485d306c41e542c385863aa41ea8fd685870f741e98ea2857f3f541ea8ea6855f1a7c34d850c852f19dc0b384f8852b22445b0427d8bc21cda137c5630d45083e27585d701fd042e2ed850c8157402c13f8f4280ff0d4c04e8cd480eb12fc09a402380460afa01ac01900fd008e1578753004601d4434810b006a008c03a886f128e0abc2db87531b66081401080ab10ca210c43c81610a1a178c1ad82f30d1622241ac40ab806a0abc011810b0ea617040bd80751b660a5414b8e9f015618dc688886f0b6e094401086390e1e1cdc17f82f50cea22241ac83d5244e3e1425d86a281570a5414b83db1f2d01d601a82af0b6e042c3a980231b66080c13782c313ea225c05583d500ea02f405d82c5002e024c0488097041e0f34440819503361f247e6813b06b109be01a82af0b8216dc0858753004609446d9827d052e0b0c4fa8ed704de28bc05e8cab06b201bc09d89c31f720bcc18f42e78c721c4a161c10b040646b2157d1eb110509be0858db304fa0a5c1f840ab9b460a0470840758ada4182011c10b006a36cc01180750c661414055888d240a0f6c13f8f728157042c01a80750a0a18cc0118db304fa0a5474683db1ea101d601a888316e647a49a687d68047042c01a82511b66080c05580750c5618cc3a985b72596481405d82c5002e50341e5802310460a8c22a8449140904f685483db1dbd02de2ad85d70c864f82055c10b006a080c03a86330ea616dc96580bd0176024c1ae925b10c901d64518882806b00d403a80ab23d621a2056c09901a502ae085803500ea21bc1028021055e0b0c42b884310ca058443c86450e461d2c09e87bd141d01d608580b7049e) (ReplayFast.packedGroup 6 0x146c5bf4335866a4dca39ed189231d100e201841314a1100e8618403219504b6009812c85630ac45a089e3056a2cc2336c00f0cd90b6e3e287bb05b51c7e1df911508163e521dfc411077d1c6e85b83d51dd11c3e88683d51e3d1bae20490c08db708c400546b18d62105c20c8d108d6339c420d8d088c8f191c005469d8e961b022f1c1e9108109ee2b185e305a21cda096c55704f501ae09684b500d50efe20a83be8ab318043a28559040e4a6a0f3c7450412002c0f881e68cdf1dc439b43338ea20cca333c23b1d6608cc7ff465d88121baa11dc229047a08ec75f46478452355a30bcc9f0c75179e44e8d0505a116963a5833380460554320432786660c9c538423986ca08e22a9c72d0e25146e56883731749141665e918e86731bcc305424b84962e141938b6c866b0cd45c2833314f10cd619a833914e5140e5908a6506522c7a061c6170d26030a147c6190c360a3a10fc209043e13ae00585a487f3156c2b186a3236d0fc60d8888086df0704051851a86c70d8c1b78aee879f162c343420d841a07a20b3c167283d00563a58345002a162c36043b3a7c61a1a1bec419082a39321bdc03d1e490dd634e85ac86e31f3c9be42e1a776431c20a8f6882570b84095436b891e1f5a1afc38d05be0d7a1b4c5510aba1a1a162cb491d3109ce2f1827285230a441628aed06d62c021acc6ad1032073219ec27304e2154c00780c085a3167435142c586c60dc457a42ad86ce298a14cc71b17f20dac60d429186de0dd41b48c0083cf08640b441938cba0c0a0b4c5ff0c02081c42140ab9afe02ac4638a94815714146bd407fa5fe4a041be888280472f1c1d4802280eb0abc9364023832601d401182a902d2079c17c888700ea008c17c80ab0b6e064c31586310c661614009807f0532053412b831110262b8c350926c80ff01fc2ed8c291051079e0b4819300ea02ac0f3933b052236cc14041e782d202ac03a802303ce158c31886330b0a078c323854084f3161430541e783ce02ac15485b7032601d431886330b0a004c28682c50bb229ac13c8299067a12ec36c427981560aa42db81690b8236cc59c877f04f10aae3ed838c84f3078c26586b083cf02ac15485b700ea18ac31885850026008c3aa85db253a4a0428680170bbe1a6c112825707021e020b4c0ab032601d43198585004605a417c82790556140c1628411082a079a155d281070226da13cc70b094a06743e582ef071a4a7443a4169855202ac2e082ad04f20e740b48075015618cc1558de8855b0ab415480ab0b82064c03a86331b66094c8f087b502d2467c36c829884f30aa405585c100ea18ac31886330026008c1688359010a135c941827886b3158c2c2864684f309e494d42d1855a0aa405585c10b6e064c03a86310c66161400980230ab2143416285d70bb229ac19e82510e9a0b440b482ed06ab3f0418f433d832601d405586330a06100c1ed84151d2d0b4615682a9015617040c980750c66008c3a681690d42135c89084a3071a0b7c1af83070382094418f42ad855202ac2e085b700ea18ac31885850026008c99d807f0bb64a749408c2906aa143400b801f0bbe4f8c32b929b0d36135c09a81cd0a7212aa155c3db196d064e05580750c6618c4011929f0a82064c05e407593b601d45e342958926199a042d3e30e1d01d6055808500ea36cc8ab80a10556008c98491e110c901d6042807526120a548ab80a105550a560558075010a17040bd802305f22ce414a81db03461d4429a863e852b01d401180ab05f20a0459c9309010a17040bd85b700261d440f184cb0c7e09e439b884508b214d435182c50ac6195c2f684f707f501d604280ab0b8205ec0118295055a455c1aa80a10ea2077c2f682c507324b4c1bd873704e210a400b801f00e90ab614a8085015617040bd802305f24e643a881df0c7e0b1422c85350bda475c0d14295852a02148ab80a103560aae2f682c4852b0ea405585c1010a0944011817b00261e0c31b827908b214d416285ed0bfa0fc40b482ed05f60c7c8d481c107f10216042802301560a540a380bd0332064c0208db3014a07a42cb42959b660eca13dc5e70a190216411808504f602ac01182950016082412b4295817a064c0cc81890efe1cf213cc5bd0b6e1cac31c85df0719021613d80ab0f0a18dc2e0817b0b7a16dc009802305f6094402482f905da1dfc59c9227010a0a040f184cb09a214d405e82c501760dfc1c580970f121c8414a82c1055a2ecc5d68bb917762f0c13c8bbc852b008c1b0829510c613ac15583ce852b0ec438f4281837e07240a8427b81561e1431b85c1141e02942de85b700460d6414086db10ce01bc22c8535017a0b140cc829503d204ec168883b04f50b4605e817b015616bc01183610e6e1a241688a27067a0e2c519433d815616bc011836105a21ce419e8a2b098a41f2140c0ab0b821e140bd85bd0026008c128804905da0214337816908b214d405d82c5002e025c431920f05011e1605585c10f0705ec3c7473d8efa19fe33f82568db7008c994837f01791b5e1aa91568d631df435146999db60f5484546558afe160c2bd9034828b0d7c36b8654817f051405f467f8b424fc2338ca6b0c0d0a4e09d810884f702d413d829320fe41da140c28106b519be18f83210a361cac15780970bcd187e7ec83d51d55))) (q (q (ReplayFast.packedGroup 6 0x143413e8427098e12dc32882c58e7e113a155c5890f16008c12542a78502095c9f482a70556161c183834f22ae0db412542ab8f16171c12586d71c3d0a9e011830b0496161c3c541dd818e04f49848633017a14d444c82c082871ab40e6871d019e00a209ec6850bbe031c98481430226044417982f9244e008c09e8145889e0ec428c413d910e04f44f689c506e60d944fd89eb03ba17fc58d41438d0a19ac2db85df0b12031c98485af16721dfc1408143028a076c09381a30d160e2c4138667004605ec3e8851908aa0b1406b91c10c62179a0a2c5af0bbe19ac2db86850286031c59c858926120a9c1769227004605ec1558631028a1c2c1c9414580260e344db814485574e1431f874507d20aaa153c5af0bbe19ac2db86850286031c1408b3926120a9c1ae836d83c621121aec0230fa21a341d08acd170e0db45b7835d0d96176c2a3468d90fa036c06e8e928a8f0d741f4c0a11f1e1462153c74503ba18ac45087b483bb1d142a3863e8287031c98483e9110e21940ed812725aa1a2c1c583610046279c4f689f913d227ac4fd83970e821a340ee81430d92217c153883e90cb221c0638b39261221941b082ed244e008c4f689f9138a4bcc4f44865910e008c0bd89ed138a04f41b9836513f627ac3a2835d0d96176c31f47af8e8a054a342c0c710ea18c443285df10ea162433580c70f5e1a12444cb5106562d3243ac0c72612100a432d29f07251ebe08880bc8d0b18c431585b700262ce43bf82811142143405e8a6b024e209c168466b9546031a2fcc2af24c1177e06382571545113e5b38ba106562df2213c28111422222193d29710c907ee2fc91a703f50b9e34b8023064d0b865bc8a75159e2e4c5c5842717210b661e383c90ab60b62122c4c90791031e06383a902d3097c154415b82b60912063c2e1018e276c12b85b70b820ea42c2862b0c661d4400982e70046142c451839d233e05a443a860b1a0a22bc2ec806f0ad605ac58e8ed11d8a3a6478282a308162d4a170c0c713b6095c2db85c10b0a18ac319875100260b9c443802313de0b843a685d904f2149426b93d10cd62272173c5850c5618cc3a880a5017a482c17386452242496c941819f0336158c52784d70bbe0c148cf889a81a305ac1e6801701a216fc22042e7817a496c13c40c78752031c2e082a882a7004c17340c782a6031c1d484d7233e22d2201c0230f5d0ca65f68329184d0ed6198833717ad054e227815308060ed42018049017614d404b86ea82a7095c0a983b52779054e3a880bd02a641248b78890889f031c1d485af09ae467c0118b7913de29d45c88b6500de113a160c0230d090a5e25b8aac82a711649f4853523a61baa063c8b108b20ea41548257052e0b041da80c70a4e077c90091d702a60be496d40c788b2008c28588a3233e22bc06382b5066e2d7a063cb7f16f6225c06348af804629ba1dac53511310b0645883a908b2111c2d783b50156467c45782c100de008c5c68b9124662e22160ca7505822a52457ca3b144a0cdc4dd43b5898a008c5c689ef14ea2e449ce8b88852f22c41d482a904ae16dc2de862f08fe1d440098623017a01243228527098a077c08b80bb002e024c0488097052e069417d82ed09560ed439088af0dd622d6011850a915f02ac01188ae892b2b3c5bc8a75172212545c948b18ea2055431f488d8946223a2b5c4410ad603441e64269936609a44f641938326223243ac0130bb621d494048af9bee32dc0198b4715d5229604d84008a4314848e2436f86420c7c15781c70bb20dba451c9ed13f20cdc4d948a18cb24f8c18248999132106420d90d291333db420b8f68912f2b3405489ec85330a648f246eb912e105c3754897a1a6101c86145df8026177c39592cc91271294251830a88074ef4201804926b122469de91d90805223e9f18a4e911b0c0c999830a86cf48ac3c5406380c605aa156c367055a2a7c1b28a928fab2bcc3ea488b80964de2125c24b16510cf61bc833c864b4fb419248898a1a0b4413e46678b3e220211dc66704763aba443ce91249d169e70f850c864b467c1e38dff0b4e0c9243ac2af0bbd219e1e680171ca20f32432d28d0a1915ae2b5843c8fab219c5ff836d18691c7e43283cc850f0a1c53643bf877e1f5438f486795e62bfa432c6df03611f5620c8f888f7b07043de46f78dee387a1c3c731070d1cfe39f87d48b971ccc39486c085cb454c17284071ec915b62b6841b0b95218e13e83fa8e8709f420045dd8e861b0213ec5dd04f9140e631850288ef138c23b4843a232102c7cc483d82aa2aaa414c2a30509088e9fe8222904b0e7434b8a6a904733c420d8df6903710ac6be919290331d0c38847db873a210a281c83b0e6d0cb69a882ea864f140c1938b63065a29ca1bdc03906f51f5e02f931482db20f40b682768f9f2dcc30446718b161bf433847cb89d614323e0c7c1080e102c7a047c19e7a106481347bd837606822b0c561103511462e0888a889f0cdc22840c7889e031a1fbc02317dd0a1614283f68f77008c70d47a380461e8a330c3370cc11b6e2498bd2859f008c16746478db6191a093c1271955098e01182628f6b18042ff80130a1913ae10484ea8f1f076c8ea478586da45622a3c0210a8d1e0e24c933882ab008c0aa477180460cd2171c2e306011d565218a608a37) (ReplayFast.packedGroup 6 0xd601a8747237a0aa201ac1a70a5200d43a3838b02a61e8a0e9cb53171e0ae44f741a78e8e46f444141a589760fc20d0c6f727cd031634180c4833314f40208748806b0e2c01a415d90d2031a01ac03524b614f429481a9160a06940e2815f1cee05742ff859700920c2c0f880c682fb008c45c415da4b6116c08ac03524b614f4294838b034a07140e181a9160a0af408a817d0b2e01241854115806a496c29e85290bb2454415b4035806a496c0ae85d922a214f429481152302066208ac15d057a11ec01a925b085e0af40ae87470a5221d408a872f1799045601a925b02ba17648a881170a7a14a40e6884b22ba04540ccc38b034d05763a3815d033212841c591c8833300d43a3852922ba06840cc868a8343457401a925b0a7a1d1c294838b034e1f84426815f0e8506163f283b682bb14a49fd41158192066438a40a784b2020a01ac52902220e2c08b8035014e1c54062c67b09ad029e0888117006a0e2c92d852909ae19ec40c88610d9e4d2a01ac38911064c741c5925b0a7a14a40ae81d7057a012c1c4803480970c9426f403589924c741c5925b0a7a14a40ae81d7022e04440258747030a045438987e10da61b3c0d0850b10f602ac0a982bb016a09cc053823b050600d406241a18e261f842a9884d0e2a1bac01093a50c721d5208ac38b0042045492d853d0a52044402587470c5a17fc3008633054e0e0c0d081a7038a136c45e81928343047c05d91e104c2031c0b48878830b22d4448404ba63a045c02580ef0716075a025c38b00960bfc92d853d0e8e14a40d387150e221cbc36791bd014e4d2c0d0404b80960bfc0f7925b0e8e14a40e281850cb61c54066871103a629ac445858d040e4d2c952821b113e0af406383c516d1075e3a38529093612840eb40b3806e02cc22248bd894e1bcc33780ff09ad22ee997876d08e122e6285815a916f1c1434248b18e8a161c37985ff0c56207c2d346398b0e1cdc31c83b29137011412a93b69123429c8558a672159221e22c916e855f17fc30082ae90fb271456382b915aa0ad40d58acc9013202460848758bb225ea1bdc03f06f50e969e383a5004d099e540826719f91c9e5f381808427166410945538e4e154a28fc5850a3e4f82338c59f1419194602193ac8bdf12043b7427f84fe01f224ac5c10b6e18c431980210b161ed4343897f092a16dc3da85c10b1618cc8908686892b170424a84bd84a209540634495817a008c8f4889309a213141df84951719111601b81fc826b1af43284035897a04d2008c01100690c9e1ae86c885630b041d886c884b7096c961934282fb08fc2c5845b0c124d1433893b102fa11120e4c1c9056107664f689e913f207644d941f583ea1562184c30910820bac1939209193d068636485ef07ba0682432c06f0bdd16c65cf85b1174104d6033813490bf1314879484b89723f1241fcbfd170d20f60118b7926162e3a109c2a300ae084a413c57d24a6360a409c1b107990d8e82f8362900f3c8c1ea91128cff19fc13040bf808e02fa040c3a10101200e104800b108a2ce49f847e18e524aaa3d5c41717cd1c86403830484df057c8a8826f0e8511f639089df08f91cc61fc850c89df13bc1fe472597020ad45ad471d9db6105c76c46f7882e10247f046d780464be21bec37d1a121044680408196fe2d8c5c0808116dd1b260118ba2847702f4023823a8d1f20f439f46858b160eca2b2c5650bf1110e15a84428c7b1e843f045e189d6089207dc5e101f5109e34284268acb1a3403a436d8c261a720d0d13906d9028e0d080a2846b08d452543758e8e2ec2159c28b056507d6310837483e707d4401410b83e6042a035c7250ac90036006806a83e307c43d54015802a18f2346c1f5102519462c386508d17025c347468581ba036c74d4145828a4b7a153c725054d17be78c91f0855f0abc2f7466ba34a272c511836513ad028e0af80a2887f110421f86210799199e3a382071761183e008932a84ff2cdc26b416584fe0f4c0b245e7a23e0f4c87842cd859a42ca2f0c49d2671177e26292bc8a8f1bcc37e90bc8a5b3cb42058fdc88872b140548b2e884f3e5406b8f0c86bb14d439f4187830e0d720d0c1c3037a06821f4c09b10b1033e22180cf0b7d033639380cc83a71c940e943c3a67e2dd21bac3c306e90646848840b1ebd061e0c8818703990dce32b921886db44fc243913483ab075487541d7a46a075a1b1cf9d0816447a1aec00d23f10d3e07b9382858b2bec29642a78e561cc4399866e84f717848e9423b831e165a0eec28f266907261d8875482530ec415840c782521354063416987320aa20a2c363129e2bda094c129018e4c240b4413d8dee1382094c145018e04f4984862f0c6e32ac09381110392048c09481dd004608ec125825705f6134429a8469058908ee0118145018e04f431b862f022232ac09481dd07160724091930909a211a4447884b1745077665581110a6a2c120a2c02304f6031c08981dd2612051491382f30476095c59283b116450a0622c83c684f704f4063828103ba4c24319862f0c6e02f4153827b05f60bb491384cb03c6134429a8151024611a4155c73f0046113a13dc0c7027a18dc319930903ba02f41538589050218bc00988a1055616dc101850d0046132c0f18535108a05440a9834f04f6183a1a7c2811142)) (q (ReplayFast.packedGroup 6 0x4dc46dc40878016390471c8a91010e02546d482a31cc10a66052818103f21e6c424879d109e05a432a808d0c460a647418dd910421afc39386e7080e38446b38e40853317dc20b84fb269e39146c08dbc82d30bfc0b482990d7a129c2c3800b04121ccc0238257029a0aec13f803526710b3604b881a8577011c08cc60f02310a66362800a8527143410c85f8814f286402e80a684e3162c458854684d705343078a192622016c02c918a805f4cc40cd802e845716149a683a484533c9c2c386530aad084e28582e484231c1425186731a0a327c2ea820f1b3503461cc82b0819f03440678b748417175c45941ff8c621614009917d1c3e16ec2e341a78b6e09820c8c3a116c5061e12886c2819b090414940af8b9248ac063407b8b0200c412081fe801f2a5c190400d801a01ec76e400d801e010c006909707a25004846400f801e0c1a03dc00d07b6425a01bc22b191d003603d903b001e403c006879704c500360069091015e003c8078037214615f403d903b0452008c3d48131101a29fc84680cb0856414401f85d1051a09ac7af8005001247641fa84d905b2152c256846d096a426a006c03721461024007900f00f640ec13181871ebe02bc1058037214601ec81d800f201e08a40118ddd0f2e1e7c3cd87a902621fa4424887114fe2be4828908d214202542cf8191019a483c29a83c7213e17bc84d8a7d0019033601b90a3001e403c3cd8849004601ec81d82290f2e2f9c2be85cf0bf61fb420e83eb0a0203320c8c0950082349436c8b43154e017c219878f00f9061e01b90a3001e403c2be807b207608a40118d830f2e1b543cd40af801e403c01b90a30afa01ec81d8229004602bc7af841b1b061e7c3cd876b1092061c84887b70f19061e03d903b05460e0a0a5c57d0046197413140af80f640ec1519051012a02bc73b8edc815f02bc1ea908c815f003c807807b2076098c3cd88490546414401b90a30afa008c06590910bee102415c802313dd00de03d903b006e02bc15192cb20a102be03d903b029602bc319800f201e098c3cb8131045229fc84682570eed052e057800f201e01ec81d82630f2e04c43d480370452008c02091ad20a20a8c53f8871211a164484840af801e01ec85083dd1dba09645534037806e3d7c20c80cc806f003c8078f5f006e01ec81d82290046052c2c18263181a1e7c828876b015e021c94e414b801e403c03d903b01ae3b74131879f0fd208a40118be708fe37740a5909b0872233c0a692ef213e016402d81868297003c807807b2076098c3cf876b0b0608a4011814b062a4a440599051010e42442ed85bf1cba1bc20a5c00f201e01ec81d80d71dba08a40118be702e202fc7df848f019b14d484f40bf808605347d4408f817a069c304407b80f642841e9908d011e2b8a03dc07b1ebe1bb476e80d7001e403c11e802303f21e7c3b580bf07b6425c1ea908d00d219c205fcf5f001e403c84881910f1901ee03d83d5211a01a42d083cd011f460c188407b9dba01d6129805d105900be0a580be801f00bc03d8edd001e428c03a8f5f0836421406b824713c101ee03d8db3214101ee00790a300f600bc047908480f736cc03d802f001e428c03a8f5f083642140f780cd01060c5c97e926d065d033600790a3214215c41828623008a00bc03a8f5f0836030419e855120a21cf41e2407b90da00be03a8f5f005e003c851841b210a12f403d824f08a24bf4011815506420f7c28c402f80ea3d7c0668db31dba035c01682512076008c00790a3210a084438b802f0ec61d943d4876913a21e941c442118046421484383a123d627b2066c023001e428c84290a10c4a033484383a123d62e0a066c0751ebe421400790a32142189401189f701ae3b74127903b04224144066922716d60ea45c1832b175103368f0827106f2220a03ac075017a033418283851105033605e8075001e428c17c819b210e427c38a86e925e20b32047c249057501ee03d8edc80eb01d41828049001e428c94f80bb017a427c04b83852122103416040758092003c85182f9210e02ec05e87930c8a025c94a93fb213e2fc4848840d0531003e0078f5f009201d418281590ea64d64848808f210e377408f920b017a1e4c8d68357022e427c14c8745019a48bc5508a67213505663e78882811f101c3c9909e80eb003c7af9249044e012403a8edd049e40ec965905102b2008c9ac90910ba6023c109928f211905660078f5f249201d476e824f20764b2c82882a300464a7c84f8717210a489c5e387d9088a123c26986c880eb003c7af924900ea182403dc4bd07ba428203ac00f1a523d7a007c023178e003c052858d03de0db403a80452746093c1b7407582aa01ec1b6800f0b1a42140f78ddd1dba035c4f683a1210e0be438b8857093601d40938b390bae0d7a03dc36d210a4c243a981590e2e01ec24d8edc86db0ea41b6449b81ae2b2a1b6c49b0b1a07bc15485c106da1764848840b0581126e0079051210a092c3e880d71dba093c81d82a3088b222436b400f8bb6003c3c0929d013a2b84940400fa6f2003c94e43c59f7e19f421c83d30c2a42321c4d0910707028482842bd813e143a15dc0231e010ade3378812854f4b84154428381161e543b692908477106c708421b8dfe1bd49f185a682571a8c23a812a83af48ac0a9c083018d) (q (ReplayFast.packedGroup 6 0xb02067c20900161c2c37d80850f9502c601a80bc80a7033c029804d0a4e02f2029c04d014a033c25e879303d24a7c2e085b70b0a18ac3188013116e014c26b8559113a02f4905860b0d42062c2ed830880a7013405280cf097a1e4c0f485b70b0a18c40098053032a062c058809104161df4287815c8163033c0268053032a029425e879303d217042db85850c5618c4058889d0176010442293ea816302943c9929f0bc5014e05e804d819e013425280d1019e013425284bd0b8216dc2c2862b0c62004c029865901da042c3da889d041602c417593cd05de0b12058c6a106324c8c26b40538b8218ac31880cf009a129445b84bd0b6e161400980530a1a042c3da80b1060606740c640b181d61b748cb40538b8218ac31880cf009a129445b84bd020a0c0a026c4bd0c5618c402680531082014c25e84950615014e318862b019e12f402685c10e16223418386310b82033c2c2862b009a041431980130b6e14342ec8053113a008c0dd91bd0e9a02c40ec86a28163033c00986310c6618ac2c285b7097a01340298023020a14342ec83710e1606ec0cb85c1111a082c44e8121034a10f4354879f0ef205c418d8319039a087402c8b3b00fa04dc0588455089227c20ddc0cf0e1618cc3188013020a16dc2c285c1097a18ac026888d0a1a1764090818d00a6008c4dc82df03761d340ecc4cb0a1506360d5838c824306e40c6830706a2472c1c64105967a033a058c843093e14b2029c04d019e12f431586310046014c59e884080a7013406784bd0b8216dc31586330c62014c2c2802301621c2c4468013113a27bc3058d051726176418382d317221ce4344810502420b7c2b58b8d16a62dc45c48531072e202a082cb9116ca1a8c12d84ad096e29d444291af0a3102c600982110615014e06785b70b0a18ac31986310026143444e89ef0bb22c742b584bb15f9013625e85b70b0a18cc00981e9009a14342ec87570379013606784bd004607a439984fd0b8218cc113804d020a198c3298705094602c420a80531a6a3584724827f026e0422058c39b03b22f9c0588d3509123922058c1f90f3e1dac2c180db098628ec51e8a1f0f0a02c20eccd611a32359406d9284820b1704082405380160e6c20a87571ac2331413b805303b104161bd81e900160e6c1ce8399044e0ab428581370a7e10543ab8d351ac2396413b84931b5a11ac082404d897a008c1ce83990b8218cc02680790522142c156cd271aae4f445938dfa8523033c2b1867283b320a46d641bd87320b02067c5c10b6e161431586330c62004c1c98541037e033c26b85590ec206f20e7c06f115d06f63199283017a18cc31586310a82004c2db9283037e17041c980cf09ae156495983bf00460b820a2c5850415033e31986310a8206fc0dc92b3250616dc31584c5028a06ec06781bd039d06ee2e085b70b0a18c4009850d0f6a0c4453541458c6618c42a081bf0b6e16143158013028a4f8c3338d04828b18cc0dd8063098a18c42a081bf25664a0c2db8585002614343da80bd14d605147ba8415058106ee00985c10c6618c42a081bf05e61cac0dd81d91a0a004c31992b3250616dc2c2850d017a17640e7c3bf0581051631986310a8206fc0dc81cf25664a0c1c985c10b6e161431580130522143408580bd0bb24a341df8144852316bc34d929711420a443ea866b055a03f428d850b00de19848bb8739170d07661388374837716dc0dd80cf898a18cc31885410372161431580130bb214348e180ce83770bcc26286330c6215040dc92b3250617042db858503760c420decce5010906ee26282f303b218cc31586310a8206f4220872b037213e41b086890376073c9599283072617042d78013055e0c54011850b170a2dfc539939d16f50c56011887d0a162d745c88507174d076631986310a8206e41b081bb25664a0c1c985c10b6e16140098311055e12f401181d886231cac68289b706be1a8a179c0130c6218cc2a081bf0c561cdc2c282f28243460c346919e80c7008c2c2862b0c62004c0908063062a16d4412856506210c560318121218e0ea4011858506ce0cd2031c121250639342c2862b0c62004c11385b7062a41148cf83550cb2143408580bd097a176483c8f952056018c151828500ae43e218ac5850d1a094c10b91831e1a0f341ea90f88243431c011862b062a4da409082b58752142a090c3150b6e18ac9b49283218e18c48d780230fa239342c28445056a2d8c0909045061e0a8c84990790cb2042a090c121044a4b6421343159546008c188c0830eb63c32179c5b7041508762ce86b704ae48c20d3c21d034e089215dcf1d07aa442a110d06f07aa3b4a0f5c0bd05f208840f584bd240e220a110c047044202ea097c12f063d088617c91eb010e0bfc179819b0306063c08881170576220c00b80c70622154410282208623005c06383111756024400980350ea218a426b83590972137c2b4861704490c463a5886e8577060c088818f010e011c95f4087810e05a61cc8882810f021c0b4800b0412097c14cc23f25dd05a639a8729010e18ec0058209249235e40634087810e002c104886d018d021e25e822702d2011c05282bb0046060432a81f90f2e1e6c05d87930f52212404b8299010d0aee2db85c10e5206fc2ca87930a81021e311800b010e17dc7388a91012a) (ReplayFast.packedGroup 6 0x6b417c8d6c835b008c0058209073a0e640fb82591be6172c1254197801608241cc8197034b096415441979a82008c1ce83991be60bec73f85cb0926142c268844e8327002c42a8dd8831b083404381e8830f106c8c782b9051905f63ee8313036d055e25a8ad8811312d4044405580aa16641198bca8113125c23b801f282d01460ab86ef24ce0f8c43b808900a206da0aec4930afe038c325834a82971b942bc85d108e2211c3d487b30c9609b20a4c049246d04f68f782bb08363a6a094c809096504562be8817101a1e8442982010be24c92087c52b0a4643ca017c087005d03c62bd85f681bb014c3d740db8ea2221a056c09f09dd018603080ac81af063c043875e80d71ccc03540cb852e11a205bc7010279027632080530c7d0266982808b8b820a3a03fc85f16ed01360ed827480632f1c310843d0b3e1582016c2c704bd0036094804d1ffa003420b85351ff100360188faf001a3ab41ee8ffb0b1201fc0f7802d1a920f547ed859f0b8a170c2cf815522d216e4139407f9f76022c0188faf001a3ab401683dd1ff616240c3403180623f940068ead006601347fe83dd07aa3fec7ed859f0a6a3fe4011807f04823f2a03fc5cf0af607f45f387970f361fb442487950e7e140425a83eb083a0f1a018c00d1d5a00b41ea8d931fb500360188f33008200349ac8fe4801b00c47998041002614d47fc80991f5e35240a58fdb00be28640a78147175600a404e843301e603c47f9829d001900c604c8faf009a3ff42bd85351ff205740188fe50a6a01347fe80991f5e0a7c03f8ffb17ce0f4c39f8fdb096a10ac5b4404d816e01fc2c28155009a00b46a482a50456032c2d082570591032e1039168816f013405b8259005a3fec0aa80231a920f4c7ed8ae3023612ec30485dd15561a3c25585b0816f2a9c0c68ffa8167182422d81150179022e7d9802308b90136045802d0099022e045802d1a9202cc7999249254a055405b40b3811600b4205810e81173fec04c818c809b18245b9883c8063103c0458d830292173c207829f01661424413402d82fa3ab406d817d1d5a00c479980d7005a008c0268ffd0c46064c7dd80dd1f5e06b41ed83d51fca3fb40658fda81bb008c0188f3302fa3ab406b84bd01ba27620c9c41b0af61412018c19300623ebc060c0490b1212f4060403182fa3ab411e8023009a1e4401881fd0f3621247fe862307b617dc7f68fe507ba0f547fd8fdb047e19c2026c04d01bb05f475682471f9501360be8ead009a3ccc011819713b203747f68635054d065e02981939ff605f40c6c3dd1d5901360be8ead009a036e1ee8ffa809b029402686331fda008c06d89d882fb05f40a58fda82fb05f4094c1291fd905f6553817d08b24fb20bec07f013209620aec07f1ff602649cb414b80fe0f4c7fd412987b60f64756807f1ff5027603f8ffb09962da49c54099978e01fc7fd8d3101320b1c02f938a81332a9c98480771a623ecc6a481290aee052c1518fbb013a02643f9414b9f963ecc0118b5107423f3c38b82ed061e489c5a641299f9634c47d98023003e117c094929d1f760a8c5a88b4d07420c3c38b8fce82530554455807f80fe36cc7d7407f954e094c7d982630f2e04c43d48023044e004c6a4814b1ffa014c03f8f3325963eec1518a7f10e23f6c7f293a10b3e17640c6407f82963ff4029858504a63ecc131879f0ed607dc0948fed098601fa0a5c2531f66098c3cd88490046160c0948fed0c4e104c0a5934f1fca02847dd412982ba089c12a82531f5e3ecc7e582630f2e04c40be860f23c204a47ed80570b3208545e5830d061e3eec0068ab3065904a60be815d04aa3ebc1298fb304c61e5c3f681290026352402f87d70b222d0c2cf8a191fca1074799808b0cd2102c1f78ffd0b9a06362c2860482fb057412a8faf04a63ecc13187970262089c09484d502fa3ff42c285950b26167c7ed8057179601fe7dd807f061505f60a7814702ba01dc03c82551f5e094c7d982630f3e1fa43cb81311f96089c0098d4902fa3ccc29a8bab1ff200a420b85ef1fe64c7c07c8fdb0d8e00320bec15d04aa3ebc1298fb304c61e7c3f4887f099611fc0ae82551f5e094c7d982630f2e04c47e582270db23f6c1ae821508f20c3c006415d8252172426a808282531bb431b862f0c663ff40ae8fdb1f6604a42cc80570046188c6a4822704aa16dc2de8faf1f9607e40a587971fca04c410a8bcb061e3eec0068659243505763198ffd0c46226c55385911f5e094c7f2814b1f6504a63198ffd010619b498487550252102420d841709a63f947998ff927d2010429080b8824301049ac411388564602087d1bb1fc9018e3198062820b28648bc805900b6216a076c1c322a210fa067c525019d02a644b80a906ca27aa075c01303e9033e02981050c5a033c37d86f30da603ac12c81e7032503ae06786cd0da61bcc37d86010026081c39581050c5a17fc02980eb049e16b402f82c70526044c39040eb819e1bec00986010bfe041431686d30de6081c0d580ed00a6031c0f385ab0e42044c0be40cf8d06043c00987450bfe1804082862d0e220be4067805304be1f6c0d580ed016213448f080eb08b22162087c1050c5a1d14029826104b20824275800b0f6a333404241058bfe18040768053147d03b600986130cf2043a075c0230426))))) (q (q (q (ReplayFast.packedGroup 6 0x1346f781db0346035459c818115490136026818902be009c29a81111cee4892026c0d5004e14d4026811103b6116c29d803504961df40d680c7024a23240fb40d58222009c29a81db0386068c0e381992439013601381110a6a2abc02684d102c614ec265920b050a13dc27a827b08b24bc4441404d8e5a1a048fe40278222076c0138147009a147406a8aae809b009c0a381db01aa040497882cb020200d40138079022201dc3048013009a14dc0a381810386134426584d501da156c2b1817d0bda09f404d812b005103b630488a502a1009e08084d501da1abc01a802724f6100a076c0ed1b89040607681011b8a0404984811109a2076c0e485b7024504063a884d503b604041638e15250600d433682d327d2100413c81508247200c06340ed83b6132c093825b006a03b429a851d0a6e048c09f8437006104fe0ed84cb024e03b429b80350a3a08d41448ae30496031c09f8882824f03b4265851d006a14dc26a81610512017c100812704dd08060ed80ed0a6e132c01a851d0a6a048c0c581c30e1a18240a8c5ed02f9048e16483c70402058436f40ed8996076c0768123038610cc1644123899603b40b2853b0222134401a81db02a206b41328235024610c414284f511920a220a8c1110382076c076853b099600d40b081630512017c0a840ed8222132c0ed82a5028e017c2488b690ab603b40d180d580820352152c1db0a821c8c08884cb09a205443bf8b39024a28bc6f78dff0ab6157421f82a509ee47120fbc1f70dbe1782169c041031607d2038c56d156201c41d34181802601e403b8180859308d41e442c782f60272162c02316ad0b06900817c857b106c0be4275836e1b4413a42718e0e008413842b98a7a0992005c00b0a1d09ae005826a8457002c1154271801609c2075c00b01d504160058104856f002c15e421b8016086a159c00b056d0846005821083ff002c0ff42af801618e20ccc00b03310ab6005851e826b002c09a42a78016204a152c00b10950a5e005867e84df002c1374293801611f2148c00b0d090a3e00583728197002c06540b7801602da146c00b111d050e00581428513002c38f4285801611a213fc00b0a0509f6005827c84eb002c43142238016088a139c00b0cdd09b600583b284cf002c1f8426580160d6212dc00b110102160058084849f002c26e424b80161fca124c00b06a5091e00582e88477002c40f41f1801607c2032c00b00c908e6005889c846b002c35641b1801606c206fc00b01bd03fe00580fe8467002c52b422f801629aa10ec00b154108560058aaa8427002c214420f8016269a106c00b1755082e0058656840f002c9f142018016374a0fbc00b27e107d600591f683d3002c3e441e78016387a0ecc00b04c9074e005865881e7002c07941cd8016157a0e2c00b236906fe0059202837b002c35941bb801645a20dbc00b0e6d06b600581cc834b0f841dd84af0fed067600587450da2387a0cbc9bf149d018e247806283272bec1c8901f10fa08e441f41918016190a0c6c72b097d061e005820f0d39060600581db100905f616081ab0046074a0b4c00b0d0210ac0b2827b06b212ec29d84da82cb10ac16c40d98016053c8fb40d58016165a068c227154e0344124933c81a30344763823126790346123933c8153125c4f2408d8f5204c411a408784a2445a031c48d0019013e324848b01ca153a021c043076a2a1419587a680870ca455d400b809e029404381e90092023414480430b5e002c10487350e520e64154888304be18ec9ac82c1017602a406a8063253e34a464f91e101a20594263886681ab008c1ce8399096102a6011800b073a0e640c08d9f1b420c3c0c840638016377c1878dc2809f010c2d7839b0e6a1ca41cc804f04ee4cec31d82671079013e0278043001616bc10483990349013e02185af00160e64027836105f60bb42e586d700c60a8c6d086ab1b79018e1cc86d70046002c1cd838f073a2d445a78b4d13ce11143a0806301aa03646d08c931b820e8c1a3817c809f008c02185af00160e741cc804f1b46377c1518445169a172c18782f51b85013e1cc804f0582008c1cd81bf038a0e6406892db015221f2027c023011a06046744043837a010c0278e0d02d233d40c6823a82d30294043816903d1013e0278187031b0e6415480531105061e1cd804f250236d41a08df2809f002c1cd804f014a021c994808d03d2008c0b48db5146e37520c0c00b07360d041518a351b81013e0de839b150e099c13b81690762013c0468ced1a2233a40c682b31a29013e1cd826704ee106c6dc83411045010e0de8043032e002c1cd87350e520e640c081e9014a106c1548883044e027402982671ae209dc1318db90f2e0a8c098828514fe013c3388e2a8303065c0b4c399055212f444140438086065a08cc583007207f420d879b10921e5c3d481871819010e17c8169010e010c27e81bd0d6218cc1be40438732220c0de82ef010e002c10480c70086018c20d819300a621b2031c00b045e33b2021c00b0412031c1778087037a046413187970262191c10a80631a12067402140638e6a1ca420d841500c618fc54085911c55018e1ce839900c6014c0ce8b350886277208cc00b073a0e640c08d531aae106c20a830f1ae235843198a128087010c252814d0231065e0cb82fd032e) (ReplayFast.packedGroup 6 0x5220c2c41702f9059e20b876682b338ec0958e248297015c2bf80890002344c6858149882e06143b34115999e105c66b410f8fde023a082cde70742380a054c105004e492a04fc1270ff24dba04ac535005f022402b83af013e0254243839f092600bc0124095813e015c00083ad0af202241d7852f012a0f9401f8115073e02a41db87e30fda049c1d584e3092e310a054c115073e043c20483ab0f86158c56b80a8822b00fc2b781150809025604f8089075e00041d680570a5e012404a8149073e15bc0ac8ca7004a365c1d54149889600cc2bc810f02960edc3f187ed024e05220a5c409029305241d5410f82e2066c0cf8025069a1b9436d841f021e125c2d98c4908120eaa04ac089075e01240f7809f00ae00041d685790a5e052c0128159073e059c0b881950316067c0e2834d0dca1b6c20f80f900520ddc04a83ab07ce1024145834882cf05f4204924b07550566024852f0ade203465388530756217404b91ab0699052e04481eb075d027e02b8001075a02241d78423013e105c3b388350fce1dbc8bf83e503d6009204fc48d00ad0226044805700020eb404f84230dc606b204fc08900ae00041d6809f073e125c0a583e502ce00940778159075611dc25a834323321e5c1ea87590896023c0a692c100ba10820a5c08900ae00041d6814b02cf027c1cf84970af202942978531083645fc24981c90fc61f9c27185b30eb21ecc4278c73083e12d42658ca326260d0c0b38ab88297022402b8001075a027c1cf84970af214cc01282f9069a0a8437282d7075616cc20f841b029602841f3409f8072027a044c2bd0111059e19881af036a1c64047916d25d60f5c96241598a6619a46c78800813f106c202408f8a6614c450d408980ae15fc00080891c5a027c732812b1c86059c246808e813f000404f80568113015c00080891cca027e243856f0eba1f9c231808e811300041ea8cd70112023e29a8e728113000402b852f08c6106424687e7106a14540b88175017e351a000c0890312023c1d780570112056466f8001091a0012000c3af0002001629a8d0a800314cc2978531080e00043f187e70eb21fb4406883507da0fac2b78513000a152468386e10782066467d4001880e15fc299852f0ede0edc671800105f20fb467b87ff0dce20d404f408981120eac02b808f19fe056469981b1037714d471d41b18a5e118c20c848d0fc61f9c40688350ade145471b8171036238641ea80bf198506c60d6848d08c61f8c406856f1c6e1b840cccd0521bd0566044808f00ae14bc0e4819902b2124c29a8e3b08c610640f4415980ae023c0448199037615cc0ac41998376072467f81990f3a1ffc96b8ceb0bb6008c0e3886b0b1a338a0ccc3d319f614bc3ae843b1a0e07dc3168635004605f40cc84071a1613940db81b109820a020fbc52f0eba10ec68388350f721ae4427849307a633ec304847b0dc2027c68591a319ee057467780f9092e12d490941bb839207dc0dd8d0e83ef124c0fb81bb1c7d07a60f487e6837718cc2c2934b268a4ec42eb81ba83ef15fc0b341e982ea503a0e4c3af075615fc0acc49302cd050671f92d71b6d0226047805702b20ebc2ec8141084a072437081ad08461be4381870b00420d34044848703d20e7c23d84e3041618741fd40898bb20f4c1a180890f3a11bc1ee83e5089616349d0805f056507262ec81c90846182c682858d07ca07a41e9834301121e7466e41e98926121c01282d5073d02263ae856f011107262978463083212340d687eb0fce1b9c3d08835069a14540ba802505f233741f241418bb209e42ec86e1035a108c37c814124e906b62978463083212349cd415982b2176401185330a62116429a853d13e22e5c44a83ff07d207a40d684c5020229dc25c88651729071e0aa80230a6614c4303860b0c6a004c0cc86d104e611645cb41998a6614bc22c8b98811302241cf41678816352c3fc8ade82bf0f4c1ee8e25024a333a0a8c3af0832108a0a0c05303fd04ae25a816481930324654824d1add0326121824119a5027e29784070a25023e04f808e816712342498d3e813f008c04f84592302015c299852f0a6202f45cc8b97263a13142648b9d172a19945cd409fa596015c1f380230afe1d440aa809f013a19041d5924925ae0f94400803f0f42098c0fe8421047a1bb4225409f8192385405e4057872a04ac742805719b6027c3198140813f0e540958e85013e02cc68b409f8312391c02b8cdb013e05420a0c3dd1d01015e0cc839502563a1402b81671d02057c72381411aee00fc2298dbf25ae18f440041999a2e057c7238189881605f20b3c59f0c6613320afc057013f04ac742839501372aa4215809b013e0ae20a0c05700be0e540958e8503de01140af8e470bb22aa4215816701360ae202bce3100ae35dc6fe815f1c8e34c429985311b3a08c40a080a11b7d057e0be840b080e345c73c8105004e02f202bce3102563a141ca85330a62057c74085850c66168c6ce80570b320f043fa87a104c5057e1e98e3082a30f54718413f8812500c8b180f082570e540be84170a6a39e2093c4092805049640d810181360ada076d3e9137e008452785870b36086a026c6330b0a1764564845b085e10b43a382b7055a16fc36881e6804f4bc4026802708b2220a06ac2e502f9013608880270a6a)) (q (ReplayFast.packedGroup 6 0x840008d2f08561a9c05f8ca507ba350c2c386bd0b3e05ac2e185c7098a12ec31782ae80730014044802100f600041e980391a861af40398d4710fe04343f14039800a106401c85330a5e14c40ba8515106220dc41a87590ef61f9c5ee85430782001c083404d812a022403d8005015e02fc71283d31cda04640098759009a1f8c43f8e72817f01ec29d8089000210ac02f931516d246741228247040e13144bb86d10d0d02be66780af07ba39b2057c001199e02fc6b5858f0d7a02bc25e85c30b3e062205fc0211a7e160c05f8df10482323a05fc0211a7e0254044807b0f2e20341ea94091c4a04ac72f4095817e123c2448e5f01d2389404a83d31cd9025605f848f0912397c0748e250002194c03d853b08fe022400286bd026a00d4138809502321fd43d091991ad60f540f782fb05ea333c1148545008a0954065834f01b2183a08cc00107aa023c6678e271b2102fe01080011a7e120469d80e91a5e0f4c6a180bf106204363ac83d5011e32947138d1e81d30224095807a817f00040108d3f000a106423f808900f614bc35e81350dc209c428b8095017e05fc17d80b70702346c1138277053e046469140e78d7a18cc138822a81af1224a0440bf804200140b981791a7d02560108d47091e39ca010c021011301ec002817d081610640dd4021812a0084044817c804300042538020816714cc297853108b2319a010c00100f6176405f858b0166194c90c84a105fa13b401082730aae4ec205fc58b0dfa18d430140b38002025405985d90b160f0c30540b380f6000422c8874812b14d403d4089800a106c20c8e7280f7001403d82bd075901ee03d80d7073d01ee0448095017e008400087050b1600942548653094202cc99c84e500f6109206bc089017e0d34000802505ee107c002852f0a62039c326846d102e1e8417f83e505361aa205fc00105fa009204ac15102f9022600280390a5e02241d6841b012a108c24781e903d9025605f842507a60d0c0008095073e12740ab84b501ee11cc29b853904cd02fe0008095073e12740028089075a106c2bd86530072161c35e93390dc21bd437f870903ce00841a6850d02e60a8445d828307ce17941d54089817e1094000858b012a0e7c04482710f0502fe04a839f000a14bc2ba80b302a2108c247817506762f72059c0010b161c1424e933907a60f741a1844b0d76017c25a8473054d02560028001091250243ae87e710fe0eb42c580950e0a05f420583ab1592176400980b3084a0f741e9844b068604049d0805f09ce14dc15940b38e0a128c318862b0d7a0a4204ac4892812204441980050a5e0544a05842281131af40004087a6720e7a03dc5670379016e242940880b31c1425180ff079d00de28e816303be068a019c2ff000100be32680e70d4900160be80051a26105c0178d0a800b05f41d8800500b200dc66f80010bd612d467d84a7075e04d40194059800a00dc66f80010bd612d467d8035017e0f54650400582fa00042c5803719be129c1d78531000a33fc2ec853500b21bcc38386fd0786008421687db04e608ec0db8beb05ee25fc2d48cef19ce0c3c67940598bb213a40004005875e101c0024037806e11fc00080590fc62034a0484991a0d016601b847f007a016c68581ed1a26000402c8cff0bb2162c0e383ae80e7176413889ce80b700dc251800080b300dc00080e90946342a01bc3af000200bc68580371a1e04d435e86e104e2344c02bc52f091e00f42bd8417273d00de01b83d319f500de01b83dd194100de0178d0b0a62123c01b867d0fc62034a048d07096a310201bc3af080e049467f403387a6343a017c535075d00060198037012a00bc044800100ae123424380b31ce6342c72f81eb1ad601643cb87ed07aa049c0ac405980f637c2019c037012a000402b857f0066052c02c81eb00e6021c0a480d71c86101c1db805b0fd61e8403d40d7808e4d62043c095006e00cc0a58059008e0004739809f26b238ea02dc057000205246fc4059812a00dc019805700b2016c1ea880d01ae15bc017800100ae021c0a48e650256390c074c40702f9021e01780011ce6397c04f812b1c75016e04a80370066052c02b857f00da00bc00087730f2e1f8c1ee83b707aa016c03980d7021a39cc736809f010e03a471d410d806e00cc036802f0002015c0a484071cfa390c04380e9818e364a06bc00100ae38940a48e2c80e7000402b8d6b029235ca02dc79900e61f4c08140598002015c69f81491a8d00de04a8057031600dc24684870166333c72f92ef017e016c02c80d6806f062c0098095000200dc7398ccf02ce34fc0f58d6b007e027c71d809701d2060c0c7810d0399059e00080951ce600f404f81211c7500de0c5800100ae059c01e814919ae000402b803d0292065473e80751b3201042bf8df9033238b404787f50f4200dc6d98d728333017ca0886d8832b010402b803d0292004c017800107a638b402f807d026e051c0a7820d1bf200a411b80e11cca0a54095819482cf062c000819902ce07ac0c28d4682cf000402b8d731a3632a40b392ef199a20c402f8d4f0eb2023c6ae41998002015c01f81491a8e0a6466b4195880e390a0c5c057012a02240008d131a16328420b848d09061d9c0a58831007a00fc3ac8ce31a62339c0478c9c83130f5471241498afe) (q (ReplayFast.packedGroup 6 0x1af40bd804d05fa3f22026c0230d7a013402880578ea20a32028c03510f90136869817102ea02f47b6403d89461af407686ff0a6a0272019c57f1d3900c618c8256805f44ac81790cb1fd60334788400180020142016c259199a0982012c1db034637bc0e181811671008644c817c801f008400780130d7a0772010c62d001e162c07f85d70671003e010823f0c6618b4007803910c21d2c1308223018d00862d2862b0322004c2da8144801f1d2c0248013249212f436080bd10c21a5c11f80bb0bc2196c048825f049600b2004d123223634747f04005896a0a02001c587040e1432000c0010a6a0012000c00f0012000c00085870b3e1af42e184e1084614dc163400f801e0024001859f0002138411385870d7a170c02984fd000a0eb401182c70f561d1423f8481010d001600480030002161c2cf86bd0026001401e80210cee456c05e40218012000c00085870b3e1af42e184e10c5e18dc00980b309761314157400f8012000c00085870b3e1af42e184e1097a014c1f28d730a6a06146b54003800200240018343004238b40078d5d05f600cc7008d2f009a01d2007c003068601d400180090686003c0398e20801f000c0048343004238b420b80010bde1f8c40680d7005e34bc17b8dc68013000c00480311c51002600480310849002602b802500da003c00085330a6a016c0188e6d1bea398c06480cd0902350c25380091c7e10ac50b825d169500260128df5019a350c000829d0011016e012800f00b5015e012800f00ae016e1ee8d6e80af00940368057023608b202bc02500ae0f746fa40578002015c24c815680af009407780f917ea1e741ee87c71a86375c08d803d02760cfc6ca403d8a6a00043298499096a055c0958475003203dc9178369079900c61ee8025800600140128cb9007a378a012c00f000600040128cbf089632a40648535199e2fd43cf87e900ae1dbc2f7847f091e332c0188ca480af112c0018cbf0a6a333c0028115080e044c66140318ca64c82012c0050082015c00780030002016c1a183e500be4bbc01284610f2e203406b839f0932185425a815716d203dc0188437049601f202dc003000a000402d806700ba34ba033c057001e000c02d8d5d000a002c230879f0ef2019c24780758a6a3892033c00f000a010405c8171020604dc053405b807a001202bc00f00060014714842519a635bc29a805f0082160c9db8e6d25de01f4009800b044e350c09b8029091e504a007c00f07ba003c002800105f6000c71484251c1e37d40198d43027614d4736848f02ee01340818e7d0ee6044c96587ed028101363748056801f000c002800f1c5200f4669400f80060004007804d197e32b42d5806915c628bc25d82f5037d003e0028209001e492412f804d800a0124041400f841200042c7800505f60124011804d23b60bd412f800f00ea05b4033400f804608240018e2d1bf2384c6ed800f00be0e8402d40758046189409f40678412000c70c8de7020a372c007805f00b70c3c03e81e116c501360018005004601341f38da71b7632c41668625027e36aa026c003000a01347168cd7007b002c01e404d8546008c10480d10aea000417d808d0c4a0fdc3d688470f764d3c08283b1082e0b14251815f084500f601e8027259100f602f8a18800f005c009926b00ce00640238183031e050a001c001000e000c24c804d00ea008409a86e107aa14d401e805b022a330c2bd812700f61fec0878cac8107002c05d407b80021af42c38e270b42330c2e186230be501d6002803900e901360018007009a01cc03ac3d307aa334a039c001093204d4058800480b7001c1e983d519a6008466b404d82420012001c0070006001400083d307aa398c66580211c4e01047328d8d011e1fc43fe812726b238da01ec005007339dc005c0910126002a003c001000e161c1e98424800f000c1cf83d50896001c3f887fd07a610940008499000a1af499c8271075a049c09083aa800f000404783d30079000e0018481091211fc003802f102e203c3d087ef0099001e1ea805b00721e5c3f683d3000d00e602687f10ffa0f4c01c405b800a32943c98cce807300040398007800a001c0128d431a7e00840548d47024e34ca004c2f71bad001e13580048007000c3f187eb0eb220343d094090099000e00085330a5e14c401c9409005e119c23280090006001c2a6854b07820f4c1ea87f50fe21e843fe83f300b601ce65282f71969016e002805b004a350c69980210152351c0f68d3e80b700040a6808305fe0bdc1138bf51aa900e640b880f0f421fbc01c804d87a6023c0028001009a016c7138d1f00bb129c135405b9a8633346ca404d811e0f546568ca5009a0f4c669404d8002112c2c386bd00420bfc9158cd71952089c01f930c8073203c3f7808f07aa205c3d0800107a600e42258cd3195a161c35e80210b4248ac66b85c3044e12f42bd8c8f195100e61e9880f0fde023c0008039007b10847138424807300f41e9880f0fde023c40b87a1000a00e46ca8d3100ba35bc4168583044e323a01cc08f000a01d40108d99013e07b46c280a9023100860738000800b01ec29a8095011201ec00280010a5e013420c8039004205d428a8831106a20343f3805b10fe19f4057809b1c521af403940af811201ec716812b1cc9008603d853b0112) (ReplayFast.packedGroup 6 0x1e000804d097a16f402985b70ea2036c0be80b5000e4084004c017078d001e25e804d00160f5475b400587aa4082000c22703f21e7c3f48001001a001c014887f001204dc1138be7009a002c2de85c100a616dc009875101b6009c1c984cb03c60f1c3178845057e001421a8ad70062074c39882ea8013089c0148be703f21e7c3f4800110fe003400386230f3621240788797101a04c4026800b0b7a170402985b7003e12ac26b875101b612b400485fd002e0afc38780050442006c02390471e26015488040178976483c00b827e803f1704021822700522f9c0fc879f0fd2000443f800d000e014c026800b0b6e007c06d803b00560012018c71d07aa422200fc0130b6e16f43178637009a014c02580db0a7a007c00c80d301e500a61d8817c800f018c3d540059f020f5409e400180a6013400585bd0b6e00040028ff71e3a0f6c89782bb0c6e001c160867102ca10ac00b8066800f014c2db800701b6483a002c001044e07e43cf87e9007e0014019846308220034010c04d001616f402985b71e62068430f806d1fd50036005803d018d00160008053097a1954026800b0b7a17042db8227002600340bd800508fe120489e875100b5001679181f90f3e1fa45f38bdd07b6201c2038fa72266001c33891248003089c0fc879d109e1e7c3bc804d0016014c2db836b17ce001400084110832101c010880722663e9c892842b0256025c39d81b900c100862038411004200a48479095213204ac34c40299072144435f400183f21e74427879f0ef21e5c3d9803f1e3a39bc8a0909d02ba20e427986bf19460b74071843503a21ce408e8000800b089c0fc879d109e1e7c3bc8797101a00fc02984bd0caa01342de85b700621d4401480052282013c89b4029802603e495b8619009500161138053009a0dac5f3840708321704018800501b61d4407e84bd001616dc01482c70a7a01840108f1700de27ca030c807224a29f40b440058062089c029804d06d62f9c07e81f90f3e1de425e8655001616f42db8005082210642038061005201944039133224a01b6140842b0c6e025c033c4bb04fd0196010849f1e2e05c41ea92d901b60f2c8824061a56e1864030400585763c748a083db10e644bc0029136806303f42de85b7009a12ac95b86190cbe03e425e800b0b82004c3a884c50bbe19dc0db803105a10186009932701c21d44025405d80261e0c24c803515ae012a02bc5c100ad016e077804a8077036c819402180760082025c0cb050a08743c484b709e100a67a28f311f4e3a1c7cd80218f321e7c3bc8797101a113421d850922f5002e00585c10085002e01c8021099616dc02985bd0c6e18bc010807900ee002c12a814d060e094c0e98029061603d4125804b01c204dc01180130a1a4c242e0805b05a205c413e807102f900a60a3814f00ee01e4009926108be0b7c395821300520404096405b802616dc2de850d0b820fe416880df0719012e00981d30a1a00a4107818d149900860d5803904a600848cf85c1116a012a010d1e10c6e111c03685bd0b82014c2db85af0752036c29a80390042008c45182c104fe1a2436b88af066e2dfc9118b7a8097014c29a8020808f1704129802b00871d44163402b82fa17040bd8023018e4fb401e84bd0b7a014c2db80130c6e14d4021804b0416011c015850c8097089c02985c10b7a031c01e802302f618dc9f6853502fa16dc25e80430752111c00985af00b6012c26b847f010a143401581a100764c0c3cf877900b9011e029863f0a7a082c023405d8dae228c05e88af02e204ec09c8337020e2dfc5bd80e50349016e02985c104a6008c9f6853502fa0ad402140478b820ea40bd80230a1616f42db8013008e06dc33b807f23060a4a023c03d04a216f40298013070e12dc18c806103b20c1a015c5630a7a4fb41138097107609fc8ec802b096e02b43518065063a08ca015c4d9012e456c96c80b9034e00ac18686a10632135c23f80470d320b6c028cf1707aa4412023c4d90afa07f43cb880d082e0afc022871d0f8a3c4a022c3d5019a4402021c71b082e0d6a020c04327da170412980530a6a0ea40204043807a094c2db853d024500f601e930909a20ac201ec2510b82094c0218ce509ae1d44163853d007a047c14b40438b82094c02983a90ea2036c9f682c70a6a01060be8899004605f445181cf027900f602382170266460c10681f280231d4404e400b807a002c3a980530022128c01c8023058205f408080a101b60ff40c9914a801700f40298011094e126425186bd00160ea42688021116a0044251803d00a61264253800b1c4e134406d91e105e20c7c0e0873b0581002e009804100164c5c42881c500520bc43df403d8d7a161c00884d103ad004671386bd0b0e00f443684e1137e075c3368011032e186c2ce819d0f16053c05b881505d60c04013804502de07d201ec6bd0ea200f4028828c807b013402980db1686389c35e80dd05e2017432787cd00b6031425b8043007901762db80130d7a161c33a80de809b1d4429a8051013900f601e804c80871af4319884d05e22dcc713845700b603140258043076202aa02dd22709960b42028c5c102f500f600986110e8a014c01e805101b900f6384803c80a31af42c3826d05fa0e2c05e88990dc212f41138623119a01440fd8786809b)))) (q (q (ReplayFast.packedGroup 5 0x341400683cf000644840068035193e341430586350e9e08ba001c003022e0bdc006881c8007002c00788ab002a001c17881e50012002c00182590432004c01a8d0512fe005c10884470016002400682272732188c9eb817d06c61f0401186d70fbe228c3cd88af0f620cdc1678b7f02522dea00bc013068a0c8c1088dee802b002c00191550011001e004800b0006098405381a90006002c171800f1156003401a8893079d000e00680090016004c01a82f505f6163c10180070cb6005497e869f0d3625fc085801716aa1ef405180030aed005e00482030176005c0ef820c802f002c00a92fd0d361cac00782fb00b22c1200ac2f50b1e0bec005800f06462c143a882390c75003e0bd800d801a004c00585550ac61574454400d801e003401a8c9e801f133c005800d0026005431681870012003c34b86b50d2a4e6400d825f002e00641124017802600549cc80168037183c00bd213064d003e08b800b001200343a593990026003c34e93f710c24e2434986970d220d14147802d0b1a0be4453810b259a17643ba853500461b240be82690e4a13fc04081d4801f002c00482ff04b21944130400d8016004c18b40098016004c004831700121d2c0a9800d104a175c10f400d8012002c9cc800d05ce1a72006c00b001216940f88152801700049cc82a880134e643b84007842e04ba002c00f000a004c04c4005847e0014416925d018d00163a5800f0f45000e07d83048003014c005804d0002031c0be828701b60102000c17d0002014c25e80030016013481880c7082202d48178a170c19000e000800b018e013425e8053030a3adc0be8413016a40ac50b800480031704011817b000216dc113858303f21e6c424800700121eac001847f00ad002600385c1001a008c0bd80a5000201342de80530b6e002400b8ff10f061d1402e4017801a4ffc20880208013001c00580c7001a008c02684bd00a63c3c20884070012046c9f6802f08561bac78580cd2239002600380231e1e104411385c102f6002c0638001009a16f402985b721fa18dc02e8051021204dc06d8046800f003400580c7009a014c0038ff71e3a434c066913702360aea003c00d0046089c0fc879b1092160c2e0817b0016031c000804d0b6e188c078800300ae11fc5f38413000e0afc7f48a171fc1001e113800d004617040bd80010b6e160c0fc879b1092000c02b847f00160134063862301e216f43c1882f22363fbc78990cf07b6449c50b80448007004c31186e10e8a000c2e685f48003008c029800b097a0004003800902fa0ee420b860c8013014c06d8751009a12f42de85b702fa105c05a80092045) (ReplayFast.packedGroup 3 0x93c0678009048e37941928b690ea61be43798275096a0aac06a400f82220092006c10110b1002e5e389db00261d44008808b058d001e9828006800b002c00280c10092276c05e8035047e02ec013800708b2000c8f08c9f0796056a005c0c106650026395806a800f00042f44003801a0024021800d001617a400593d70c6a008c01a9399001a0024005800700061b5c45188af066e4dd40bd8b7b001e2dfc350919f230606dc10c868d23da0814130802d007200da007c4470251000e003800b00064e949e2400382c2001c001800906fe4f144568b0f0bae08643654007a732003445a40038016003c45580350b16)) (q (ReplayFast.packedGroup 2 0xbe400e4013877a0f745db400f8012276c0008dc48007003c001400980224fb40638011001206ca008c9db00024f5a004c0130c02004430e8009018e01a446b82488013004430e87450c02004c02f89db0002033c00482490186085446b80eb08b2072a008c74500264fb40638b4300be276c01c80c325de) (q (ReplayFast.packedGroup 1 0xe4004817d06c6000c1e985e708163e02001c3630832101c1e98f7c800300244ed8001001e0984002882b02b6008c29a800310fa004c0ba81790586) (ReplayFast.packedGroup 0 0x1d4888313b605540038011001600043198535001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32806 : (runProg 6 (evenMask 217) (s32806,get4 s32806 0) p32806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h36 h72 h86 h87 h88 h90 h92 h98 h100 h102 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s32806 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,Z7185,(R u1 Z4 1)⟩,⟨(R Z889 u26 26),(R (R Z4802 u72 72) u87 87),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1922 u102 102),Z5662,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2790,Z6499,Z2790,Z2790⟩⟩,⟨⟨(R Z191 u100 100),Z3883,Z7486,(R Z191 u100 100)⟩,⟨(R u24 Z1080 24),(R Z4982 u102 102),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u34 Z2141 34),Z5860,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u90 Z3009 90),Z6707,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4196 u87 87),Z7783,(R Z480 u26 26)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5147,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2354,Z6074,Z2354,Z2354⟩,⟨Z3216,Z6853,Z3216,Z3216⟩⟩,⟨⟨Z696,(R Z4604 u102 102),Z696,Z696⟩,⟨(R u90 Z1533 90),(R Z5368 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2550 49),Z6258,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3437,Z7005,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,Z7261,(R u65 Z29 65)⟩,⟨(R Z966 u87 87),(R Z4843 u72 72),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1980,Z5727,Z1980,Z1980⟩,⟨(R u127 Z2849 127),Z6579,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4006 u72 72),Z7631,(R u65 Z239 65)⟩,⟨Z1096,(R Z5021 u102 102),Z1096,Z1096⟩,⟨Z2172,Z5955,Z2172,Z2172⟩,⟨(R u127 Z3063 127),Z6731,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4288 u86 86),Z7813,(R u15 Z531 15)⟩,⟨(R Z1389 u92 92),(R Z5197 u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2381,Z6110,Z2381,Z2381⟩,⟨(R u63 Z3247 63),Z6881,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z718,Z4684,Z718,Z718⟩,⟨(R u24 Z1617 24),(R Z5401 u86 86),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2624 113),(R Z6302 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3496,Z7033,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,Z7344,(R u65 Z62 65)⟩,⟨Z984,(R Z4877 u72 72),Z984,Z984⟩,⟨(R Z2027 u111 111),(R Z5796 u102 102),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2910 u88 88),Z6622,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4058 u86 86),(R Z7663 u92 92),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1196 24),Z5048,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2229,Z5998,Z2229,Z2229⟩,⟨(R Z3119 u92 92),Z6768,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4364 u87 87),Z7851,(R Z590 u44 44)⟩,⟨(R Z1420 u26 26),Z5261,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6158,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u63 Z3271 63),Z6913,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4746 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1791 u33 33),(R Z5462 u87 87),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2691,(R Z6402 u92 92),Z2691,Z2691⟩,⟨Z3575,(R Z7107 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,Z7435,(R u65 Z126 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z4912 u102 102),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2095,Z5818,Z2095,Z2095⟩,⟨Z2961,Z6662,Z2961,Z2961⟩⟩,⟨⟨Z406,(R Z4126 u86 86),Z7710,Z406⟩,⟨(R u90 Z1264 90),Z5116,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2321,Z6034,Z2321,Z2321⟩,⟨Z3177,(R Z6820 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),(R Z4520 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1500,(R (R Z5326 u86 86) u87 87),Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z6206,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3328,(R Z6971 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z4775 u72 72) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5618 u102 102),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2743 113),(R Z6458 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,Z7148,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,Z7195,(R u1 Z12 1)⟩,⟨Z917,(R (R Z4807 u72 72) u87 87),Z917,Z917⟩,⟨(R u34 Z1930 34),Z5693,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6518,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3978 u72 72),Z7601,(R u1 Z200 1)⟩,⟨Z1084,Z4989,Z1084,Z1084⟩,⟨(R u34 Z2145 34),Z5875,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3018,Z6714,Z3018,Z3018⟩⟩,⟨⟨(R Z485 u26 26),Z4232,Z7791,(R Z485 u26 26)⟩,⟨(R u90 Z1339 90),(R Z5162 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2358,Z6086,Z2358,Z2358⟩,⟨Z3222,Z6860,Z3222,Z3222⟩⟩,⟨⟨Z705,(R Z4620 u102 102),Z705,Z705⟩,⟨Z1542,(R (R Z5382 u86 86) u102 102),Z1542,Z1542⟩,⟨(R u113 Z2571 113),Z6267,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3456,Z7009,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,Z7270,(R u65 Z34 65)⟩,⟨(R u24 Z971 24),(R Z4852 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2002,Z5737,Z2002,Z2002⟩,⟨(R u24 Z2878 24),Z6591,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z262,(R Z4022 u72 72),(R Z7636 u92 92),Z262⟩,⟨(R u24 Z1183 24),(R Z5026 u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2181,Z5963,Z2181,Z2181⟩,⟨Z3084,Z6745,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z545 79),(R Z4306 u86 86),Z7820,(R u79 Z545 79)⟩,⟨Z1400,(R Z5206 u86 86),Z1400,Z1400⟩,⟨(R u112 Z2390 112),Z6126,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3252 127),(R Z6889 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z722,Z4700,Z722,Z722⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5415 u86 86),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2635 113),Z6318,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,Z7038,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,Z7387,(R u65 Z67 65)⟩,⟨(R u24 Z988 24),(R Z4887 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u36 Z2031 36),(R Z5801 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u49 Z2920 49),Z6630,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z314 15),Z4076,(R Z7670 u92 92),(R u15 Z314 15)⟩,⟨(R u24 Z1200 24),(R Z5075 u86 86),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6006,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u63 Z3128 63),Z6780,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z602,(R Z4436 u102 102),Z602,Z602⟩,⟨Z1465,(R Z5284 u102 102),Z1465,Z1465⟩,⟨(R u49 Z2514 49),Z6166,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),Z6921,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4755 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),(R Z5507 u87 87),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2698 u100 100),Z6418,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3587,(R Z7116 u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,Z7442,(R u65 Z130 65)⟩,⟨Z1038,Z4926,Z1038,Z1038⟩,⟨(R Z2107 u33 33),Z5826,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2987 u26 26),Z6671,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4144,Z7728,(R u65 Z434 65)⟩,⟨Z1274,Z5122,Z1274,Z1274⟩,⟨Z2330,Z6042,Z2330,Z2330⟩,⟨Z3197,(R Z6825 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z658 79),Z4530,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1508,(R Z5347 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2537 113),Z6218,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R Z6978 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4786 u72 72) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1880,Z5626,Z1880,Z1880⟩,⟨Z2753,(R Z6466 u92 92),Z2753,Z2753⟩,⟨Z3639,Z7154,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R Z7227 u92 92),(R u65 Z21 65)⟩,⟨Z939,(R (R Z4812 u72 72) u87 87),Z939,Z939⟩,⟨(R u34 Z1935 34),(R Z5718 u102 102),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u63 Z2814 63),Z6526,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3985 u72 72) u86 86),Z7611,(R u65 Z221 65)⟩,⟨(R u24 Z1088 24),Z5000,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2155,Z5903,Z2155,Z2155⟩,⟨(R u127 Z3045 127),(R Z6719 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4264 u86 86),Z7795,(R u90 Z497 90)⟩,⟨Z1345,Z5166,Z1345,Z1345⟩,⟨Z2368,Z6094,Z2368,Z2368⟩,⟨Z3226,Z6867,Z3226,Z3226⟩⟩,⟨⟨Z710,Z4640,Z710,Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5388 u86 86) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2593 u98 98),Z6279,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3463,Z7015,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3742,Z7288,(R u1 Z38 1)⟩,⟨(R u24 Z975 24),(R Z4857 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2009,Z5744,Z2009,Z2009⟩,⟨Z2896,Z6599,Z2896,Z2896⟩⟩,⟨⟨Z271,(R Z4032 u72 72),(R Z7641 u92 92),Z271⟩,⟨(R u24 Z1187 24),Z5030,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2212 u44 44),Z5971,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3096 u44 44),Z6749,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4326 u87 87),Z7831,(R u79 Z556 79)⟩,⟨Z1404,(R Z5215 u87 87),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6138,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z6899,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4728,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 (R u34 Z1723 34) 36),(R Z5440 u87 87),(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨(R u36 Z2664 36),Z6326,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3547,Z7062,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,Z7422,(R u1 Z89 1)⟩,⟨Z1000,(R Z4892 u72 72),Z1000,Z1000⟩,⟨Z2040,(R Z5806 u102 102),Z2040,Z2040⟩,⟨(R u113 Z2943 113),Z6642,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4088 u102 102),(R Z7677 u92 92),(R u79 Z344 79)⟩,⟨(R u24 Z1208 24),(R Z5082 u86 86),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6018,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨(R u127 Z3153 127),Z6786,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4468,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1479,(R (R Z5316 u86 86) u87 87),Z1479,Z1479⟩,⟨(R u113 Z2525 113),Z6174,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6939,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4761 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 (R u34 Z1819 34) 36),Z5596,(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R u49 Z2707 49),Z6426,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3596,Z7138,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3874,Z7458,(R u36 Z160 36)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4939 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2115,Z5837,Z2115,Z2115⟩,⟨(R u90 Z2995 90),Z6694,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4164,Z7772,(R u65 Z446 65)⟩,⟨(R u90 Z1321 90),Z5132,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2340,(R Z6054 u92 92),Z2340,Z2340⟩,⟨Z3203,Z6830,Z3203,Z3203⟩⟩,⟨⟨Z671,Z4548,Z671,Z671⟩,⟨Z1515,(R (R Z5354 u86 86) u102 102),Z1515,Z1515⟩,⟨(R u49 Z2542 49),Z6226,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3394,Z6984,Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4791 u72 72) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u33 33),Z5638,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2773,(R Z6479 u92 92),Z2773,Z2773⟩,⟨Z3645,Z7161,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7239,(R u65 Z25 65)⟩,⟨Z952,(R Z4835 u72 72),Z952,Z952⟩,⟨(R u34 Z1942 34),(R Z5723 u102 102),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u127 Z2834 127),Z6571,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3992 u72 72) u87 87),Z7621,(R u65 Z232 65)⟩,⟨(R u24 Z1092 24),Z5005,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u108 Z2165 108),Z5943,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3056 127),Z6724,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z507,(R Z4272 u86 86),Z7802,Z507⟩,⟨Z1382,Z5180,Z1382,Z1382⟩,⟨(R u112 Z2375 112),Z6102,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3235 63),Z6873,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z714,Z4664,Z714,Z714⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5392 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6287,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,Z7021,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3756,Z7298,(R u34 (R u1 Z42 1) 34)⟩,⟨Z979,(R (R Z4871 u72 72) u102 102),Z979,Z979⟩,⟨Z2019,(R Z5790 u102 102),Z2019,Z2019⟩,⟨Z2906,Z6614,Z2906,Z2906⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4046 u72 72),(R Z7657 u92 92),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1192 24),Z5037,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u108 Z2219 108),(R Z5983 u92 92),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3108,Z6761,Z3108,Z3108⟩⟩,⟨⟨Z568,(R Z4344 u87 87),Z7839,Z568⟩,⟨Z1414,Z5245,Z1414,Z1414⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6146,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨(R u63 Z3265 63),Z6906,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4740 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5457 u87 87),Z1765,Z1765⟩,⟨Z2682,Z6342,Z2682,Z2682⟩,⟨Z3559,Z7080,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R Z7427 u92 92),(R u65 Z115 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4901 u72 72),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u112 Z2064 112),(R Z5814 u102 102),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2953 113),Z6650,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z367 24),Z4104,Z7702,(R u24 Z367 24)⟩,⟨(R Z1257 u26 26),(R Z5087 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2295,Z6026,Z2295,Z2295⟩,⟨(R u127 Z3164 127),Z6814,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4488,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1495,(R (R Z5321 u86 86) u87 87),Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6190,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z6945,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4768 u72 72) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 (R u34 Z1830 34) 36),Z5603,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R u113 Z2732 113),Z6442,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3615,Z7143,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z181,Z3879,Z7470,Z181⟩,⟨(R Z1075 u87 87),(R Z4950 u86 86),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2133,Z5845,Z2133,Z2133⟩,⟨Z3003,Z6699,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z452 65),Z4184,Z7778,(R u65 Z452 65)⟩,⟨(R u90 Z1331 90),Z5140,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2345 u111 111),Z6066,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3211,Z6848,Z3211,Z3211⟩⟩,⟨⟨Z691,(R Z4596 u102 102),Z691,Z691⟩,⟨(R u90 Z1527 90),(R (R Z5364 u86 86) u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2546 49),Z6234,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,Z6990,Z3418,Z3418⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4797 u72 72) u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1913,(R Z5654 u102 102),Z1913,Z1913⟩,⟨Z2777,(R Z6487 u92 92),Z2777,Z2777⟩,⟨Z3661,Z7169,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R Z7190 u92 92),(R u1 Z5 1)⟩,⟨(R u90 Z904 90),(R (R (R Z4804 u72 72) u87 87) u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u34 Z1925 34),(R Z5674 u102 102),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R Z2800 u102 102),Z6503,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3885,Z7487,(R (R Z192 u72 72) u100 100)⟩,⟨Z1081,Z4983,Z1081,Z1081⟩,⟨Z2142,Z5861,Z2142,Z2142⟩,⟨(R u90 Z3010 90),Z6710,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z482 u26 26),Z4204,Z7784,(R Z482 u26 26)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z5157 u102 102),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2355,Z6075,Z2355,Z2355⟩,⟨Z3217,Z6854,Z3217,Z3217⟩⟩,⟨⟨Z702,(R Z4612 u102 102),Z702,Z702⟩,⟨Z1536,(R Z5370 u86 86),Z1536,Z1536⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6262,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3439,Z7006,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,Z7263,(R u65 Z30 65)⟩,⟨Z967,(R Z4848 u72 72),Z967,Z967⟩,⟨Z1989,Z5731,Z1989,Z1989⟩,⟨Z2859,Z6586,Z2859,Z2859⟩⟩,⟨⟨Z244,(R Z4008 u72 72),Z7632,Z244⟩,⟨(R u24 Z1130 24),(R Z5022 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2174 108),Z5958,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3068,Z6739,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z539 79),(R Z4294 u86 86),Z7814,(R u79 Z539 79)⟩,⟨(R Z1390 u92 92),(R (R Z5199 u86 86) u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2384,Z6111,Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z6883,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,Z4688,Z719,Z719⟩,⟨Z1629,(R Z5405 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z6306,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,Z7034,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,Z7345,(R u65 Z63 65)⟩,⟨Z985,(R Z4883 u72 72),Z985,Z985⟩,⟨(R Z2028 u111 111),(R Z5797 u102 102),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2911 u88 88),Z6623,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z300,(R Z4060 u86 86),(R Z7665 u92 92),Z300⟩,⟨(R u24 Z1197 24),Z5050,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2241 u111 111),Z5999,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3124,Z6770,Z3124,Z3124⟩⟩,⟨⟨Z593,(R Z4368 u87 87),Z593,Z593⟩,⟨Z1447,Z5265,Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6159,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z6914,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4749 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,(R Z5463 u87 87),Z1808,Z1808⟩,⟨(R Z2694 u100 100),Z6406,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3578,(R Z7111 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,Z7436,(R u65 Z127 65)⟩,⟨Z1023,Z4920,Z1023,Z1023⟩,⟨Z2096,Z5821,Z2096,Z2096⟩,⟨Z2965,Z6663,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),(R Z4132 u87 87),Z7716,(R u1 Z414 1)⟩,⟨(R u90 Z1265 90),(R Z5118 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2326,Z6035,Z2326,Z2326⟩,⟨Z3194,(R Z6821 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),Z4522,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1502,(R Z5341 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2534 113),Z6207,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,(R Z6973 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4777 u72 72),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1871,(R Z5619 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R Z6459 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,Z7150,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3686,Z7199,(R (R u1 Z18 1) u33 33)⟩,⟨Z922,(R (R Z4808 u72 72) u87 87),Z922,Z922⟩,⟨(R u34 Z1931 34),Z5699,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6519,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3980 u72 72),Z7603,(R u1 Z201 1)⟩,⟨Z1085,Z4991,Z1085,Z1085⟩,⟨Z2146,Z5879,Z2146,Z2146⟩,⟨(R u63 Z3024 63),Z6715,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z486,Z4244,Z7792,Z486⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z5163 u102 102),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2365,Z6087,Z2365,Z2365⟩,⟨Z3223,Z6861,Z3223,Z3223⟩⟩,⟨⟨Z706,Z4624,Z706,Z706⟩,⟨(R u90 Z1545 90),(R (R Z5383 u86 86) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2572 113),Z6270,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3458,Z7012,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z7274,Z35⟩,⟨Z972,(R Z4853 u72 72),Z972,Z972⟩,⟨Z2004,Z5738,Z2004,Z2004⟩,⟨Z2886,Z6594,Z2886,Z2886⟩⟩,⟨⟨Z263,(R Z4024 u72 72),(R Z7637 u92 92),Z263⟩,⟨(R u24 Z1184 24),(R Z5027 u102 102),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2187 u98 98),Z5966,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3086,Z6746,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R Z4310 u86 86),Z7821,(R u79 Z550 79)⟩,⟨Z1401,(R Z5209 u87 87),Z1401,Z1401⟩,⟨Z2393,Z6127,Z2393,Z2393⟩,⟨(R u127 Z3253 127),Z6893,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z723,Z4704,Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5416 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6319,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3519,(R Z7041 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,Z7412,(R u65 Z69 65)⟩,⟨(R u24 Z989 24),(R Z4888 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2034,(R Z5802 u102 102),Z2034,Z2034⟩,⟨(R u49 Z2921 49),Z6631,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z317 15),Z4078,(R Z7671 u92 92),(R u15 Z317 15)⟩,⟨(R u24 Z1201 24),(R Z5076 u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6007,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u63 Z3140 63),(R Z6781 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4452,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1470,Z5285,Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z6167,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),(R Z6934 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4756 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),Z5587,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2699 u100 100),Z6419,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3589,(R Z7117 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z7443,Z139⟩,⟨Z1046,(R Z4928 u102 102),Z1046,Z1046⟩,⟨(R Z2108 u33 33),Z5827,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z2989 u26 26),Z6690,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4146,Z7729,(R u65 Z437 65)⟩,⟨Z1287,Z5125,Z1287,Z1287⟩,⟨Z2331,Z6043,Z2331,Z2331⟩,⟨Z3198,(R Z6826 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z659 79),Z4534,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1509,(R Z5349 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2538 113),Z6219,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R Z6979 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4787 u72 72) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u33 33),Z5632,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2761,(R Z6467 u92 92),Z2761,Z2761⟩,⟨Z3641,Z7156,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R Z7234 u92 92),(R u65 Z22 65)⟩,⟨Z940,(R Z4827 u72 72),Z940,Z940⟩,⟨(R u34 Z1936 34),(R Z5719 u102 102),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u63 Z2815 63),Z6527,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3986 u72 72) u86 86),Z7614,(R u65 Z225 65)⟩,⟨(R u24 Z1089 24),Z5001,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u34 Z2156 34),(R Z5907 u92 92),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u127 Z3049 127),Z6720,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4266 u86 86),Z7796,(R u90 Z501 90)⟩,⟨Z1355,Z5167,Z1355,Z1355⟩,⟨(R Z2369 u48 48),Z6095,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3227,Z6870,Z3227,Z3227⟩⟩,⟨⟨Z711,Z4644,Z711,Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5389 u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6282,Z2594,Z2594⟩,⟨Z3465,Z7016,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3745,Z7290,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u24 Z976 24),(R Z4858 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2010,Z5751,Z2010,Z2010⟩,⟨Z2897,Z6602,Z2897,Z2897⟩⟩,⟨⟨Z272,(R Z4038 u72 72),(R Z7653 u92 92),Z272⟩,⟨(R u24 Z1188 24),Z5031,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2214 u44 44),Z5978,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3099,(R Z6752 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z557 79),(R Z4328 u87 87),Z7832,(R u79 Z557 79)⟩,⟨Z1411,(R Z5219 u87 87),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6139,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z6900,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4735 u72 72) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 (R u34 Z1724 34) 36),(R Z5443 u87 87),(R u36 (R u34 Z1724 34) 36),(R u36 (R u34 Z1724 34) 36)⟩,⟨Z2669,Z6334,Z2669,Z2669⟩,⟨Z3553,Z7067,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R Z7423 u92 92),(R u1 Z91 1)⟩,⟨Z1006,(R Z4893 u72 72),Z1006,Z1006⟩,⟨(R u36 Z2042 36),(R Z5808 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2946 113),Z6643,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4092,(R Z7683 u92 92),(R (R Z349 u72 72) u87 87)⟩,⟨Z1235,(R Z5083 u86 86),Z1235,Z1235⟩,⟨(R u108 Z2284 108),Z6019,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3154 127),Z6789,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,Z4470,Z618,Z618⟩,⟨Z1481,(R (R (R Z5318 u86 86) u87 87) u102 102),Z1481,Z1481⟩,⟨(R u113 Z2526 113),Z6182,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),Z6942,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4762 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 (R u34 Z1821 34) 36),Z5597,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R u49 Z2719 49),Z6434,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3602,Z7139,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3875,Z7459,(R u36 Z161 36)⟩,⟨(R (R Z1071 u86 86) u87 87),(R Z4941 u86 86),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2121,Z5838,Z2121,Z2121⟩,⟨Z2997,Z6695,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z447 65),Z4168,Z7773,(R u65 Z447 65)⟩,⟨(R u90 Z1322 90),Z5136,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2342 u111 111),(R Z6055 u92 92),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3208,Z6832,Z3208,Z3208⟩⟩,⟨⟨Z688,Z4550,Z688,Z688⟩,⟨Z1516,(R Z5360 u86 86),Z1516,Z1516⟩,⟨(R u49 Z2543 49),Z6227,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,Z6985,Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4792 u72 72) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1897 u33 33),Z5640,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2774,(R Z6482 u92 92),Z2774,Z2774⟩,⟨Z3649,Z7162,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,Z7241,(R u65 Z26 65)⟩,⟨Z953,(R Z4836 u72 72),Z953,Z953⟩,⟨(R u34 Z1943 34),(R Z5724 u102 102),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u127 Z2837 127),Z6574,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4000 u72 72),Z7622,(R u65 Z233 65)⟩,⟨Z1093,Z5007,Z1093,Z1093⟩,⟨(R u108 Z2166 108),Z5947,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3057 127),Z6727,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R (R Z4278 u86 86) u102 102),Z7804,Z512⟩,⟨Z1383,Z5192,Z1383,Z1383⟩,⟨(R u112 Z2377 112),Z6103,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3239 63),Z6878,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z715,Z4668,Z715,Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5395 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),Z6290,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3491,Z7025,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,Z7331,(R u1 Z43 1)⟩,⟨(R u24 Z981 24),(R (R Z4874 u72 72) u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2022,(R Z5791 u102 102),Z2022,Z2022⟩,⟨(R Z2907 u88 88),Z6615,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4048 u72 72),(R Z7658 u92 92),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1193 24),Z5040,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u108 Z2223 108),Z5986,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3109 108),Z6762,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z579,(R Z4348 u87 87),Z7841,Z579⟩,⟨(R Z1415 u26 26),Z5247,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6147,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨(R u63 Z3266 63),Z6908,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4742 u72 72) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1770 36),(R Z5458 u87 87),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2684,Z6343,Z2684,Z2684⟩,⟨Z3560,Z7081,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R Z7430 u92 92),(R u65 Z116 65)⟩,⟨(R Z1019 u88 88),(R Z4902 u72 72),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5815 u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2955 113),Z6651,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4112,Z7703,(R u24 Z369 24)⟩,⟨(R Z1259 u26 26),(R Z5091 u87 87),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2300,Z6027,Z2300,Z2300⟩,⟨(R u127 Z3165 127),Z6816,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4492,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1496,(R (R Z5322 u86 86) u87 87),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6198,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,Z6960,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4769 u72 72) u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u36 (R u34 Z1831 34) 36),Z5605,(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R u113 Z2733 113),Z6443,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3616,Z7144,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3880,Z7471,(R Z188 u72 72)⟩,⟨(R u24 Z1077 24),(R Z4953 u87 87),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2134,Z5854,Z2134,Z2134⟩,⟨(R u90 Z3004 90),Z6702,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z455,Z4188,Z7779,Z455⟩,⟨(R u90 Z1332 90),Z5141,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2347 u111 111),Z6067,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3212,Z6849,Z3212,Z3212⟩⟩,⟨⟨Z692,(R Z4598 u102 102),Z692,Z692⟩,⟨Z1529,(R Z5365 u86 86),Z1529,Z1529⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6242,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3420,Z6991,Z3420,Z3420⟩⟩,⟨⟨(R Z886 u26 26),(R (R Z4798 u72 72) u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1918 u102 102),Z5655,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2778,(R Z6490 u92 92),Z2778,Z2778⟩,⟨Z3663,Z7171,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,Z7191,(R u1 Z8 1)⟩,⟨(R u90 Z905 90),(R (R Z4805 u72 72) u87 87),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1927,(R Z5678 u102 102),Z1927,Z1927⟩,⟨(R Z2801 u86 86),Z6507,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3942,(R Z7577 u92 92),(R (R Z193 u72 72) u100 100)⟩,⟨Z1082,Z4984,Z1082,Z1082⟩,⟨Z2143,Z5866,Z2143,Z2143⟩,⟨(R u90 Z3011 90),Z6711,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z483 u26 26),Z4210,Z7785,(R Z483 u26 26)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5158 u102 102),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2356,Z6078,Z2356,Z2356⟩,⟨Z3220,Z6856,Z3220,Z3220⟩⟩,⟨⟨Z703,(R Z4614 u102 102),Z703,Z703⟩,⟨(R u90 Z1538 90),(R Z5371 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2568 113),Z6263,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,Z7007,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,Z7265,(R u65 Z31 65)⟩,⟨(R Z969 u87 87),(R (R Z4850 u72 72) u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1996,Z5733,Z1996,Z1996⟩,⟨(R u24 Z2872 24),Z6587,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z247,(R (R Z4016 u72 72) u102 102),(R Z7634 u92 92),Z247⟩,⟨(R u24 Z1133 24),(R Z5023 u102 102),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u108 Z2175 108),Z5959,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3071,Z6742,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z543 79),(R Z4302 u86 86),Z7817,(R u79 Z543 79)⟩,⟨(R Z1392 u92 92),(R Z5201 u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u112 Z2386 112),Z6118,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3249 127),Z6884,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z720,Z4692,Z720,Z720⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5407 u86 86),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2633 113),Z6314,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,Z7035,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,Z7379,(R u65 Z64 65)⟩,⟨Z986,(R Z4884 u72 72),Z986,Z986⟩,⟨(R Z2029 u111 111),(R Z5799 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2912,Z6626,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),(R Z4064 u87 87),(R Z7667 u92 92),(R u15 Z308 15)⟩,⟨(R u24 Z1198 24),(R Z5058 u87 87),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6002,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u63 Z3126 63),Z6772,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4424,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1452,Z5266,Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z6162,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),Z6915,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4752 u72 72) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1811,(R (R Z5479 u87 87) u102 102),Z1811,Z1811⟩,⟨(R Z2696 u100 100),Z6414,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3582,(R Z7112 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z7437,(R u65 Z128 65)⟩,⟨Z1025,(R Z4921 u86 86),Z1025,Z1025⟩,⟨(R Z2104 u33 33),Z5822,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2977,Z6667,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z415 1),Z4140,Z7719,(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),Z5120,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2327,Z6038,Z2327,Z2327⟩,⟨Z3195,(R Z6822 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),Z4526,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1503,(R (R Z5343 u86 86) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z6210,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3353,(R Z6974 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4781 u72 72),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1873,(R Z5623 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2745 113),(R Z6462 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,Z7151,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,Z7200,(R u65 Z19 65)⟩,⟨Z934,(R (R Z4810 u72 72) u87 87),Z934,Z934⟩,⟨Z1932,Z5707,Z1932,Z1932⟩,⟨(R (R Z2805 u86 86) u102 102),Z6522,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3982 u72 72),Z7604,(R u1 Z207 1)⟩,⟨Z1086,(R Z4993 u102 102),Z1086,Z1086⟩,⟨(R u34 Z2153 34),Z5883,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u63 Z3025 63),Z6716,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4254 u86 86) u87 87),Z7793,(R u90 Z491 90)⟩,⟨Z1341,(R Z5164 u102 102),Z1341,Z1341⟩,⟨Z2366,Z6090,Z2366,Z2366⟩,⟨Z3224,Z6865,Z3224,Z3224⟩⟩,⟨⟨Z707,Z4628,Z707,Z707⟩,⟨(R Z1550 u86 86),(R (R Z5384 u86 86) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2574 113),Z6271,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3460,Z7013,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,Z7275,(R u1 Z36 1)⟩,⟨Z973,(R Z4854 u72 72),Z973,Z973⟩,⟨Z2006,Z5740,Z2006,Z2006⟩,⟨Z2888,Z6595,Z2888,Z2888⟩⟩,⟨⟨Z267,(R Z4026 u72 72),(R Z7639 u92 92),Z267⟩,⟨(R u24 Z1185 24),(R Z5028 u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2189,Z5967,Z2189,Z2189⟩,⟨(R Z3092 u44 44),Z6747,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4320 u87 87),Z7822,(R u79 Z551 79)⟩,⟨Z1402,(R Z5211 u87 87),Z1402,Z1402⟩,⟨(R Z2399 u102 102),Z6134,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3254 127),Z6894,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4708,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5432 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,Z6322,Z2645,Z2645⟩,⟨Z3545,Z7051,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3817,Z7414,(R Z87 u98 98)⟩,⟨Z990,(R Z4889 u72 72),Z990,Z990⟩,⟨(R u36 Z2036 36),(R Z5804 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2932 49),Z6638,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4080,(R Z7672 u92 92),(R u15 Z320 15)⟩,⟨(R u24 Z1202 24),(R Z5077 u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2278 108),Z6014,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3151 127),Z6782,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4460,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1471,(R (R Z5314 u86 86) u87 87),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6170,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6935,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4757 u72 72),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1815 u100 100),(R Z5589 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,Z6422,Z2700,Z2700⟩,⟨Z3591,Z7126,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z7454,Z141⟩,⟨Z1048,Z4935,Z1048,Z1048⟩,⟨(R Z2109 u33 33),Z5830,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z2990 u26 26),Z6691,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4156 u102 102),Z7730,(R u65 Z440 65)⟩,⟨(R u90 Z1319 90),Z5127,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2338,Z6050,Z2338,Z2338⟩,⟨Z3200,(R Z6827 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),Z4544,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,(R Z5350 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2540 113),Z6222,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R Z6980 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4788 u72 72) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u33 33),Z5636,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2767,(R Z6470 u92 92),Z2767,Z2767⟩,⟨Z3642,Z7157,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,(R Z7235 u92 92),(R u65 Z23 65)⟩,⟨Z941,(R Z4831 u72 72),Z941,Z941⟩,⟨(R u34 Z1937 34),(R Z5720 u102 102),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u63 Z2824 63),Z6530,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3988 u72 72) u86 86),Z7616,(R u65 Z226 65)⟩,⟨(R u24 Z1090 24),(R Z5003 u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2159 u44 44),Z5911,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3050 127),Z6722,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4268 u86 86),Z7799,(R u90 Z502 90)⟩,⟨Z1364,Z5169,Z1364,Z1364⟩,⟨(R Z2370 u48 48),Z6098,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3228,Z6871,Z3228,Z3228⟩⟩,⟨⟨Z712,Z4648,Z712,Z712⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5390 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6283,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,Z7018,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,Z7292,(R u1 Z40 1)⟩,⟨(R u24 Z977 24),(R (R Z4869 u72 72) u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2015,Z5752,Z2015,Z2015⟩,⟨Z2899,Z6603,Z2899,Z2899⟩⟩,⟨⟨Z273,(R Z4040 u72 72),(R Z7654 u92 92),Z273⟩,⟨(R u24 Z1190 24),Z5034,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u108 Z2217 108),Z5979,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3100 108),Z6753,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z562,(R (R Z4336 u87 87) u102 102),Z7837,Z562⟩,⟨Z1412,Z5236,Z1412,Z1412⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6142,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨(R u127 Z3261 127),Z6902,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4736 u72 72) u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 (R u34 Z1725 34) 36),(R (R Z5455 u87 87) u102 102),(R u36 (R u34 Z1725 34) 36),(R u36 (R u34 Z1725 34) 36)⟩,⟨Z2678,Z6338,Z2678,Z2678⟩,⟨Z3555,(R Z7070 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3845,(R Z7425 u92 92),(R u1 Z92 1)⟩,⟨Z1012,(R Z4895 u72 72),Z1012,Z1012⟩,⟨(R u36 Z2043 36),(R Z5809 u102 102),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u113 Z2947 113),Z6647,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4098,(R Z7684 u92 92),(R u24 Z356 24)⟩,⟨Z1248,(R Z5085 u86 86),Z1248,Z1248⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6022,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u127 Z3162 127),Z6790,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4480 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1482,(R (R Z5319 u86 86) u87 87),Z1482,Z1482⟩,⟨(R u113 Z2527 113),Z6183,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6943,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4765 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 (R u34 Z1822 34) 36),(R Z5599 u102 102),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R u113 Z2727 113),Z6438,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3613,Z7141,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z162,Z3876,Z7460,Z162⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R Z4943 u86 86) u102 102),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2130,Z5840,Z2130,Z2130⟩,⟨(R u90 Z2998 90),Z6697,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4172,Z7775,(R u65 Z449 65)⟩,⟨(R u90 Z1323 90),Z5137,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2343 u111 111),Z6058,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3209,Z6836,Z3209,Z3209⟩⟩,⟨⟨Z689,(R Z4592 u102 102),Z689,Z689⟩,⟨Z1520,(R Z5361 u86 86),Z1520,Z1520⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6230,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3413,Z6988,Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4793 u72 72) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,Z5642,Z1911,Z1911⟩,⟨Z2775,(R Z6483 u92 92),Z2775,Z2775⟩,⟨Z3651,Z7167,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,Z7246,(R u65 Z27 65)⟩,⟨(R Z964 u87 87),(R Z4838 u72 72),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1977,Z5725,Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6575,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4002 u72 72),Z7628,(R u65 Z237 65)⟩,⟨Z1094,Z5010,Z1094,Z1094⟩,⟨Z2168,Z5951,Z2168,Z2168⟩,⟨(R u127 Z3061 127),Z6728,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4280 u86 86) u102 102),Z7806,(R u15 Z518 15)⟩,⟨Z1387,(R (R Z5193 u86 86) u87 87),Z1387,Z1387⟩,⟨(R u112 Z2378 112),Z6106,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3241 63),Z6879,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z716,Z4672,Z716,Z716⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5396 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),Z6291,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3493,Z7031,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3765,(R Z7332 u92 92),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u24 Z982 24),(R (R Z4875 u72 72) u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2024 u111 111),(R Z5794 u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2908 u88 88),Z6618,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4052,(R Z7659 u92 92),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1194 24),Z5042,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u108 Z2224 108),Z5994,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3111 108),Z6764,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4352 u87 87),Z7842,(R Z587 u44 44)⟩,⟨(R Z1416 u26 26),Z5251,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6154,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨(R u63 Z3268 63),Z6909,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4744 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1773 36),(R Z5459 u87 87),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2686,Z6346,Z2686,Z2686⟩,⟨Z3561,Z7101,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R Z7431 u92 92),(R u65 Z117 65)⟩,⟨(R Z1020 u92 92),Z4909,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2083,(R Z5816 u102 102),Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6658,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4116,Z7704,(R u24 Z372 24)⟩,⟨(R Z1260 u26 26),(R Z5099 u87 87),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2318,Z6030,Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z6817,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4496,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1497,(R (R Z5324 u86 86) u87 87),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6199,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z6968,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z787 79),(R Z4771 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 (R u34 Z1834 34) 36),Z5606,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R u113 Z2738 113),Z6446,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,Z7145,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3881,Z7472,(R (R Z189 u72 72) u100 100)⟩,⟨(R u24 Z1078 24),(R Z4955 u87 87),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2135,Z5855,Z2135,Z2135⟩,⟨(R u90 Z3006 90),Z6703,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z459,(R Z4190 u86 86),Z7780,Z459⟩,⟨(R u90 Z1333 90),Z5142,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2348,Z6070,Z2348,Z2348⟩,⟨Z3214,Z6850,Z3214,Z3214⟩⟩,⟨⟨Z694,(R Z4600 u102 102),Z694,Z694⟩,⟨Z1530,(R Z5366 u86 86),Z1530,Z1530⟩,⟨(R u49 Z2548 49),(R Z6246 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,Z7001,Z3432,Z3432⟩⟩,⟨⟨Z887,(R (R Z4800 u72 72) u87 87),Z887,Z887⟩,⟨(R Z1919 u102 102),Z5656,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2779,(R Z6491 u92 92),Z2779,Z2779⟩,⟨Z3665,Z7172,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3683,Z7193,(R u1 Z9 1)⟩,⟨(R Z913 u86 86),(R (R Z4806 u72 72) u87 87),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u34 Z1929 34),(R Z5679 u102 102),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6510,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z194,(R Z3976 u72 72),Z7587,Z194⟩,⟨Z1083,Z4986,Z1083,Z1083⟩,⟨(R u34 Z2144 34),Z5867,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3012,Z6713,Z3012,Z3012⟩⟩,⟨⟨(R Z484 u26 26),Z4224,Z7786,(R Z484 u26 26)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5159 u102 102),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2357,Z6079,Z2357,Z2357⟩,⟨Z3221,Z6859,Z3221,Z3221⟩⟩,⟨⟨Z704,(R Z4616 u102 102),Z704,Z704⟩,⟨(R u90 Z1539 90),(R Z5372 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2569 113),Z6266,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3454,Z7008,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,Z7268,(R u65 Z32 65)⟩,⟨Z970,(R Z4851 u72 72),Z970,Z970⟩,⟨Z2001,Z5736,Z2001,Z2001⟩,⟨(R u24 Z2875 24),Z6590,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z261,(R Z4020 u72 72),(R Z7635 u92 92),Z261⟩,⟨(R u24 Z1136 24),(R Z5024 u102 102),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u108 Z2178 108),Z5962,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3075,Z6744,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z544 79),(R Z4304 u86 86),Z7819,(R u79 Z544 79)⟩,⟨Z1399,(R Z5205 u86 86),Z1399,Z1399⟩,⟨(R u112 Z2387 112),(R Z6122 u92 92),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3250 127),Z6886,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z721,Z4698,Z721,Z721⟩,⟨(R Z1656 u88 88),(R Z5410 u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2634 113),Z6315,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,Z7036,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,Z7384,(R u65 Z66 65)⟩,⟨(R u24 Z987 24),(R Z4886 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2030,(R Z5800 u102 102),Z2030,Z2030⟩,⟨(R u49 Z2917 49),Z6627,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4072,(R Z7669 u92 92),(R u15 Z309 15)⟩,⟨(R u24 Z1199 24),(R (R Z5073 u86 86) u87 87),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u108 Z2272 108),Z6003,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3127 63),Z6776,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4428,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1464,(R Z5283 u102 102),Z1464,Z1464⟩,⟨(R u49 Z2511 49),Z6163,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6916,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4753 u72 72) u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),(R Z5506 u87 87),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2697 u100 100),Z6415,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3585,(R Z7114 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,Z7441,(R u65 Z129 65)⟩,⟨Z1037,Z4924,Z1037,Z1037⟩,⟨(R Z2105 u33 33),Z5823,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2986,Z6670,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z426 1),Z4142,Z7727,(R u1 Z426 1)⟩,⟨Z1273,Z5121,Z1273,Z1273⟩,⟨Z2329,Z6039,Z2329,Z2329⟩,⟨Z3196,(R Z6823 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z657 79),Z4528,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,(R Z5345 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z6211,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R Z6975 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4784 u72 72) u86 86) u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1879,(R Z5624 u102 102),Z1879,Z1879⟩,⟨Z2750,(R Z6463 u92 92),Z2750,Z2750⟩,⟨Z3637,Z7152,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,Z7226,(R u65 Z20 65)⟩,⟨Z935,(R (R Z4811 u72 72) u87 87),Z935,Z935⟩,⟨Z1934,(R Z5717 u102 102),Z1934,Z1934⟩,⟨Z2806,Z6523,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),(R Z3984 u72 72),Z7610,(R u1 Z213 1)⟩,⟨(R u24 Z1087 24),Z4997,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u34 Z2154 34),Z5891,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u63 Z3037 63),Z6718,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z496,(R (R Z4256 u86 86) u87 87),Z7794,Z496⟩,⟨Z1343,Z5165,Z1343,Z1343⟩,⟨Z2367,Z6091,Z2367,Z2367⟩,⟨Z3225,Z6866,Z3225,Z3225⟩⟩,⟨⟨Z708,Z4632,Z708,Z708⟩,⟨Z1553,(R (R Z5387 u86 86) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2576 113),Z6278,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3462,Z7014,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,Z7276,(R u1 Z37 1)⟩,⟨Z974,(R Z4856 u72 72),Z974,Z974⟩,⟨Z2007,Z5742,Z2007,Z2007⟩,⟨Z2891,Z6598,Z2891,Z2891⟩⟩,⟨⟨Z270,(R Z4028 u72 72),(R Z7640 u92 92),Z270⟩,⟨(R u24 Z1186 24),Z5029,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2211 u44 44),Z5970,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3094 u44 44),Z6748,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4324 u87 87),Z7828,(R u79 Z555 79)⟩,⟨Z1403,(R (R Z5213 u87 87) u102 102),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6135,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z6898,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4724,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5436 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6323,Z2647,Z2647⟩,⟨Z3546,Z7052,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7420,Z88⟩,⟨Z999,(R Z4891 u72 72),Z999,Z999⟩,⟨(R u36 Z2037 36),(R Z5805 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2940 113),Z6639,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4086 u102 102),(R Z7674 u92 92),(R u79 Z341 79)⟩,⟨(R u24 Z1204 24),(R (R Z5079 u86 86) u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6015,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u127 Z3152 127),Z6784,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4464,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1478,(R (R Z5315 u86 86) u87 87),Z1478,Z1478⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6171,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3297 127),Z6937,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z758,(R (R Z4759 u72 72) u102 102),Z758,Z758⟩,⟨Z1817,Z5591,Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6423,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,Z7127,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3873,Z7457,(R u36 Z159 36)⟩,⟨Z1069,(R (R Z4937 u86 86) u87 87),Z1069,Z1069⟩,⟨Z2112,Z5831,Z2112,Z2112⟩,⟨Z2992,Z6693,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),Z4160,Z7731,(R u65 Z441 65)⟩,⟨(R u90 Z1320 90),(R Z5129 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2339,Z6051,Z2339,Z2339⟩,⟨Z3201,(R Z6828 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z669,Z4546,Z669,Z669⟩,⟨Z1514,(R Z5352 u86 86),Z1514,Z1514⟩,⟨Z2541,Z6223,Z2541,Z2541⟩,⟨Z3392,Z6983,Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4790 u72 72) u86 86) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1894 u33 33),Z5637,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2768,(R Z6478 u92 92),Z2768,Z2768⟩,⟨Z3644,Z7159,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,(R Z7236 u92 92),(R u65 Z24 65)⟩,⟨Z951,(R Z4833 u72 72),Z951,Z951⟩,⟨(R u34 Z1941 34),(R Z5722 u102 102),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u63 Z2826 63),Z6570,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3990 u72 72) u87 87),Z7617,(R u65 Z227 65)⟩,⟨(R u24 Z1091 24),Z5004,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u108 Z2163 108),Z5931,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3051 127),Z6723,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4270 u86 86),Z7801,(R u90 Z504 90)⟩,⟨Z1366,Z5178,Z1366,Z1366⟩,⟨(R Z2372 u48 48),Z6099,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3229,Z6872,Z3229,Z3229⟩⟩,⟨⟨Z713,Z4656,Z713,Z713⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5391 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6286,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,Z7020,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3749,Z7296,(R u1 Z41 1)⟩,⟨Z978,(R (R Z4870 u72 72) u102 102),Z978,Z978⟩,⟨Z2016,(R Z5789 u102 102),Z2016,Z2016⟩,⟨Z2902,Z6607,Z2902,Z2902⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4044 u72 72),(R Z7656 u92 92),(R (R Z294 u72 72) u86 86)⟩,⟨(R u24 Z1191 24),Z5035,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u108 Z2218 108),(R Z5982 u92 92),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3105 108),Z6760,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z565,(R Z4340 u87 87),Z7838,Z565⟩,⟨Z1413,(R Z5238 u102 102),Z1413,Z1413⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6143,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6905 u92 92),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4738 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5456 u87 87),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2680,Z6339,Z2680,Z2680⟩,⟨Z3557,Z7079,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R Z7426 u92 92),(R u1 Z104 1)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4896 u72 72),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u36 Z2049 36),(R Z5810 u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2952 113),Z6649,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4100,Z7698,(R u24 Z365 24)⟩,⟨(R Z1256 u26 26),(R Z5086 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6023,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3163 127),Z6791,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4484,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1494,(R (R Z5320 u86 86) u87 87),Z1494,Z1494⟩,⟨(R u113 Z2528 113),(R Z6186 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z6944,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z763 15),(R Z4767 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1828 36),Z5601,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2731 113),Z6439,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3614,Z7142,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z175,Z3878,Z7466,Z175⟩,⟨(R Z1074 u86 86),(R Z4944 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2131,Z5844,Z2131,Z2131⟩,⟨(R u90 Z3001 90),Z6698,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4180,Z7776,(R u65 Z450 65)⟩,⟨(R u90 Z1324 90),(R Z5139 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2344 u111 111),Z6059,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3210,Z6837,Z3210,Z3210⟩⟩,⟨⟨Z690,(R Z4594 u102 102),Z690,Z690⟩,⟨(R Z1526 u26 26),(R Z5362 u86 86),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2545 49),Z6231,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,Z6989,Z3417,Z3417⟩⟩,⟨⟨Z864,(R (R Z4796 u72 72) u86 86),Z864,Z864⟩,⟨Z1912,Z5644,Z1912,Z1912⟩,⟨Z2776,(R Z6486 u92 92),Z2776,Z2776⟩,⟨Z3652,Z7168,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,Z7258,(R u65 Z28 65)⟩,⟨(R Z965 u87 87),(R (R Z4840 u72 72) u102 102),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1978,Z5726,Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z6578,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4004 u72 72),Z7629,(R u65 Z238 65)⟩,⟨Z1095,Z5011,Z1095,Z1095⟩,⟨Z2169,Z5954,Z2169,Z2169⟩,⟨(R u127 Z3062 127),Z6729,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4282 u86 86),Z7812,(R u15 Z519 15)⟩,⟨(R Z1388 u92 92),(R Z5195 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2380,Z6107,Z2380,Z2380⟩,⟨(R u63 Z3242 63),Z6880,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z717,Z4676,Z717,Z717⟩,⟨Z1606,(R Z5400 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2623 113),Z6298,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3495,Z7032,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3771,(R Z7340 u92 92),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u24 Z983 24),(R Z4876 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2025 u111 111),(R Z5795 u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2909 u88 88),Z6619,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4056,(R Z7660 u92 92),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1195 24),Z5044,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 Z2225 108),Z5995,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3114 108),(R Z6767 u92 92),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4360 u87 87),Z7850,(R Z588 u44 44)⟩,⟨(R Z1418 u26 26),(R Z5259 u102 102),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u112 (R u108 Z2499 108) 112),Z6155,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨(R u63 Z3269 63),Z6910,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4745 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1774 36),(R Z5461 u87 87),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2688,Z6347,Z2688,Z2688⟩,⟨Z3572,Z7106,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R Z7432 u92 92),(R u65 Z118 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4910,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2084,Z5817,Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z6659,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z375,Z4120,Z7708,Z375⟩,⟨(R u90 Z1262 90),Z5115,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2319,Z6031,Z2319,Z2319⟩,⟨Z3175,(R Z6818 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),(R Z4518 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,(R (R Z5325 u86 86) u87 87),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6202,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,Z6970,Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4773 u72 72),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u36 Z1837 36),Z5607,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2739 113),(R Z6450 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,Z7146,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3882,Z7484,(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1079 24),Z4980,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2136,Z5856,Z2136,Z2136⟩,⟨(R u90 Z3007 90),Z6706,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z472,(R Z4192 u86 86),Z7781,Z472⟩,⟨(R u90 Z1334 90),Z5146,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2353,Z6071,Z2353,Z2353⟩,⟨Z3215,Z6852,Z3215,Z3215⟩⟩,⟨⟨Z695,(R Z4602 u102 102),Z695,Z695⟩,⟨(R u90 Z1532 90),(R Z5367 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6250,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3434,Z7002,Z3434,Z3434⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4801 u72 72) u87 87),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1920 u102 102),Z5661,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2781,Z6498,Z2781,Z2781⟩,⟨Z3666,(R Z7176 u92 92),Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32806 ok32806)
