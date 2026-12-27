import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s10424 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 139103322218715) (lf 778288) (lf 9518817198302440800262)) (node (lf 4362346521) (lf 2039929) (lf 101166479147050) (lf 4362346521)) (node (lf 4094058517) (lf 3522847) (lf 4094058517) (lf 4094058517)) (node (lf 21743837250) (lf 1080947480969150488) (lf 21743837250) (lf 21743837250))) (node (node (lf 3288440841) (lf 106390194929471084095537232) (lf 11945787400) (lf 3288440841)) (node (lf 26940786663433) (lf 16846119099) (lf 114361558171728) (lf 26940786663433)) (node (lf 33539064487979) (lf 3440961) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510223439) (lf 1116978477548273692) (lf 6510223439) (lf 6510223439))) (node (node (lf 14429659287) (lf 1621361843598311464) (lf 846770192460890124) (lf 14429659287)) (node (lf 59926672416781) (lf 2056383) (lf 59926672416781) (lf 59926672416781)) (node (lf 68723570860061) (lf 3359067) (lf 68723570860061) (lf 68723570860061)) (node (lf 103367511432038939215052822) (lf 1080963973643681832) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 120957017759898) (lf 62129722695729) (lf 114356457701388) (lf 120957017759898)) (node (lf 62125695688745) (lf 3178765) (lf 62125695688745) (lf 62125695688745)) (node (lf 516143) (lf 3424633) (lf 516143) (lf 516143)) (node (lf 136903762043033) (lf 1080977167783411756) (lf 136903762043033) (lf 136903762043033)))) (node (node (node (lf 2751537159) (lf 16980386013) (lf 1826884) (lf 2751537159)) (node (lf 6510092321) (lf 13872528070710259417176) (lf 1507376) (lf 6510092321)) (node (lf 11437512784544503578646) (lf 3309867) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14362984647) (lf 85764860084252) (lf 14362984647) (lf 14362984647))) (node (node (lf 10035389090458612383752) (lf 106390194929471083827036192) (lf 12616957960) (lf 10035389090458612383752)) (node (lf 1400875) (lf 14020102025499227553852) (lf 1507432) (lf 1400875)) (node (lf 138001394393267) (lf 3178821) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101206735) (lf 95660598984744) (lf 15101206735) (lf 15101206735))) (node (node (lf 10330573015638421454868) (lf 1639378441399517228) (lf 393228) (lf 10330573015638421454868)) (node (lf 91277957943850287122137102) (lf 1958079) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 4094009373) (lf 3440993) (lf 4094009373) (lf 4094009373)) (node (lf 6510288983) (lf 1080981565829988392) (lf 6510288983) (lf 6510288983))) (node (node (lf 86441664369572614215221262) (lf 111225898279995991998988336) (lf 97863783038996) (lf 86441664369572614215221262)) (node (lf 4362477613) (lf 3375377) (lf 4362477613) (lf 4362477613)) (node (lf 1564847) (lf 3187075) (lf 1564847) (lf 1564847)) (node (lf 104576584825608357357961242) (lf 1117015860944044076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)))) (node (node (node (lf 5033271307) (lf 778331) (lf 1826924) (lf 5033271307)) (node (lf 15100813465) (lf 16712122552) (lf 14764703792) (lf 15100813465)) (node (lf 9076653869361651925142) (lf 3359031) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1769680) (lf 819740897712635932) (lf 1769680) (lf 1769680))) (node (node (lf 204821) (lf 1013431976446263456) (lf 97859890479116) (lf 204821)) (node (lf 1523883) (lf 16980590812) (lf 12617351228) (lf 1523883)) (node (lf 9224227824150620029082) (lf 3293511) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16175079633) (lf 117653515894824) (lf 16175079633) (lf 16175079633))) (node (node (lf 118759605141657) (lf 7449731119) (lf 12348915724) (lf 118759605141657)) (node (lf 855780147877691534) (lf 8658034801) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 106115557187741) (lf 3539297) (lf 106115557187741) (lf 106115557187741)) (node (lf 66526426882073) (lf 864786790262095916) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 1564833) (lf 1974480) (lf 118754504278036) (lf 1564833)) (node (lf 62126769446953) (lf 3424537) (lf 62126769446953) (lf 62126769446953)) (node (lf 11806492703664705503264) (lf 3539325) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 68725987057755) (lf 8855301942174068244526) (lf 68725987057755) (lf 68725987057755)))) (node (node (node (lf 385039) (lf 1827035) (lf 91266713174024) (lf 385039)) (node (lf 88859811084653856798556166) (lf 8389615675) (lf 936846586276347954) (lf 88859811084653856798556166)) (node (lf 136902151184537) (lf 3506491) (lf 136902151184537) (lf 136902151184537)) (node (lf 1802442) (lf 963856087935975452) (lf 1802442) (lf 1802442))) (node (node (lf 5838675991) (lf 6912794663) (lf 91266713174028) (lf 5838675991)) (node (lf 59927477723179) (lf 974959) (lf 59927477723179) (lf 59927477723179)) (node (lf 68723839311931) (lf 3359063) (lf 68723839311931) (lf 68723839311931)) (node (lf 1786067) (lf 136347495268392) (lf 1786067) (lf 1786067))) (node (node (lf 6107389979) (lf 131957436039342) (lf 103361072824332) (lf 6107389979)) (node (lf 3288719405) (lf 8657969217) (lf 3288719405) (lf 3288719405)) (node (lf 138551150198940) (lf 3457393) (lf 138551150198940) (lf 138551150198940)) (node (lf 66526963769369) (lf 1080966172666970156) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 2214830105) (lf 7986667575) (lf 114360350015526) (lf 2214830105)) (node (lf 3959873587) (lf 3490077) (lf 3959873587) (lf 3959873587)) (node (lf 106115624304800) (lf 85764860043292) (lf 106115624304800) (lf 106115624304800)) (node (lf 6510321693) (lf 1826824) (lf 6510321693) (lf 6510321693))))) (node (node (node (node (lf 2617319431) (lf 123709890977949) (lf 1826864) (lf 2617319431)) (node (lf 6509830169) (lf 13872528070710259417176) (lf 7674692304856976687146) (lf 6509830169)) (node (lf 20670021682) (lf 3162407) (lf 20670021682) (lf 20670021682)) (node (lf 1630279) (lf 1008889885857513496) (lf 1630279) (lf 1630279))) (node (node (lf 5436219405) (lf 106389051217826615441096736) (lf 12348915720) (lf 5436219405)) (node (lf 57727649128487) (lf 138555311210682) (lf 114361558204496) (lf 57727649128487)) (node (lf 94902964506261946789871642) (lf 3506497) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7583965263) (lf 1134992876326191132) (lf 7583965263) (lf 7583965263))) (node (node (lf 14429905047) (lf 7315742763) (lf 93465736462348) (lf 14429905047)) (node (lf 59927477723149) (lf 2023663) (lf 59927477723149) (lf 59927477723149)) (node (lf 4362575917) (lf 3318163) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061571222) (lf 1080966172666970152) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 221207) (lf 62129722499121) (lf 851980) (lf 221207)) (node (lf 7583703087) (lf 3195149) (lf 7583703087) (lf 7583703087)) (node (lf 1581247) (lf 3449251) (lf 1581247) (lf 1581247)) (node (lf 16711950553) (lf 1080981565829988396) (lf 16711950553) (lf 16711950553)))) (node (node (node (lf 2751668233) (lf 15101304989) (lf 14966898758) (lf 2751668233)) (node (lf 12953329821) (lf 1693423836756508760) (lf 12616958000) (lf 12953329821)) (node (lf 101717107957927) (lf 3359023) (lf 101717107957927) (lf 101717107957927)) (node (lf 14497218758) (lf 837755296490520604) (lf 14497218758) (lf 14497218758))) (node (node (lf 3422724115) (lf 1013431976714764496) (lf 14496235528) (lf 3422724115)) (node (lf 90068884532266470469812234) (lf 14020102025499227422780) (lf 1507436) (lf 90068884532266470469812234)) (node (lf 103916399583387) (lf 3195205) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843409) (lf 100059182366760) (lf 1843409) (lf 1843409))) (node (node (lf 10330573015638421454856) (lf 1957999) (lf 103366441533452) (lf 10330573015638421454856)) (node (lf 131403384971431) (lf 1126035162746568894) (lf 131403384971431) (lf 131403384971431)) (node (lf 8389107757) (lf 3473761) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 1080987063388209192) (lf 8120901719) (lf 8120901719))) (node (node (lf 1319067) (lf 111225898279995991730552880) (lf 557076) (lf 1319067)) (node (lf 62126769446957) (lf 3457297) (lf 62126769446957) (lf 62126769446957)) (node (lf 1581121) (lf 3219847) (lf 1581121) (lf 1581121)) (node (lf 9224371956382669815962) (lf 1135030259721961516) (lf 9224371956382669815962) (lf 9224371956382669815962)))) (node (node (node (lf 2885902347) (lf 778327) (lf 103358119641096) (lf 2885902347)) (node (lf 15101075617) (lf 16711876792) (lf 852016) (lf 15101075617)) (node (lf 9076653869361651826838) (lf 3424567) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663051) (lf 837755296490553372) (lf 1663051) (lf 1663051))) (node (node (lf 237589) (lf 876647) (lf 163852) (lf 237589)) (node (lf 33538393350187) (lf 16980590780) (lf 13959528528) (lf 33538393350187)) (node (lf 9224227823600260169882) (lf 3359055) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728595) (lf 119852807585832) (lf 1728595) (lf 1728595))) (node (node (lf 3959660571) (lf 16175194319) (lf 1507340) (lf 3959660571)) (node (lf 1071961176664260774) (lf 8658034785) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 139101174472891) (lf 3178857) (lf 139101174472891) (lf 139101174472891)) (node (lf 8120967257) (lf 1080959575597105196) (lf 8120967257) (lf 8120967257))) (node (node (lf 1269903) (lf 2023543) (lf 851988) (lf 1269903)) (node (lf 7583703081) (lf 3490073) (lf 7583703081) (lf 7583703081)) (node (lf 106115557171361) (lf 3359103) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332555816989) (lf 9298239982621621616704) (lf 53332555816989) (lf 53332555816989)))) (node (node (node (lf 647183) (lf 1827031) (lf 11140382728) (lf 647183)) (node (lf 88859811120682653817520134) (lf 8255135803) (lf 11946229810) (lf 88859811120682653817520134)) (node (lf 1116998273120780440) (lf 3522875) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 100949364644900102929465358) (lf 981870486713892892) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 3691175955) (lf 66528037642343) (lf 11140382732) (lf 3691175955)) (node (lf 59926403964941) (lf 115457138689183988937637950) (lf 59926403964941) (lf 59926403964941)) (node (lf 4094124077) (lf 3424599) (lf 4094124077) (lf 4094124077)) (node (lf 6241804309) (lf 138546786959400) (lf 6241804309) (lf 6241804309))) (node (node (lf 14698373275) (lf 1974385) (lf 103361341259788) (lf 14698373275)) (node (lf 62125695688749) (lf 3162371) (lf 62125695688749) (lf 62125695688749)) (node (lf 532543) (lf 3482023) (lf 532543) (lf 532543)) (node (lf 15101272279) (lf 1080969471201902636) (lf 15101272279) (lf 15101272279))) (node (node (lf 270365) (lf 16712130775) (lf 11140923430) (lf 270365)) (node (lf 32439284424723) (lf 3522845) (lf 32439284424723) (lf 32439284424723)) (node (lf 106115624272032) (lf 85766403620892) (lf 106115624272032) (lf 106115624272032)) (node (lf 68725987057693) (lf 12819152934) (lf 68725987057693) (lf 68725987057693))))) (node (node (node (node (lf 4764803079) (lf 14832853149) (lf 860290894866645042) (lf 4764803079)) (node (lf 532513) (lf 1693423836756623448) (lf 936842188229836842) (lf 532513)) (node (lf 20670021652) (lf 3309863) (lf 20670021652) (lf 20670021652)) (node (lf 12027736550504384708614) (lf 1080947480969183256) (lf 12027736550504384708614) (lf 12027736550504384708614))) (node (node (lf 5436219401) (lf 106390194929471084095537184) (lf 1507336) (lf 5436219401)) (node (lf 57727112241161) (lf 2072701) (lf 14497022040) (lf 57727112241161)) (node (lf 94905178124558541550665754) (lf 3522881) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7584096337) (lf 9298023790048298139676) (lf 7584096337) (lf 7584096337))) (node (node (lf 117659959230615) (lf 7181262891) (lf 103358119936012) (lf 117659959230615)) (node (lf 1433647) (lf 2023615) (lf 1433647) (lf 1433647)) (node (lf 4362575901) (lf 3375457) (lf 4362575901) (lf 4362575901)) (node (lf 9076798002144061472918) (lf 1080969471201902632) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 221199) (lf 62129454063665) (lf 884748) (lf 221199)) (node (lf 3288703017) (lf 3293453) (lf 3288703017) (lf 3288703017)) (node (lf 1564859) (lf 3506553) (lf 1564859) (lf 1564859)) (node (lf 15101272217) (lf 1080983764853276716) (lf 15101272217) (lf 15101272217)))) (node (node (node (lf 1188972293469052934) (lf 16980353181) (lf 13959422032) (lf 1188972293469052934)) (node (lf 15100813469) (lf 136905775325369) (lf 557104) (lf 15100813469)) (node (lf 135802102669479) (lf 3375413) (lf 135802102669479) (lf 135802102669479)) (node (lf 1704134) (lf 1080949679992406044) (lf 1704134) (lf 1704134))) (node (node (lf 1946361877) (lf 1013431976714764448) (lf 851976) (lf 1946361877)) (node (lf 12483674283) (lf 114852675792889672121417788) (lf 936852083834486844) (lf 12483674283)) (node (lf 138001394393259) (lf 3227973) (lf 138001394393259) (lf 138001394393259)) (node (lf 1974481) (lf 102258474057768) (lf 1974481) (lf 1974481))) (node (node (lf 10330573015638421438472) (lf 7584211023) (lf 12348588044) (lf 10330573015638421438472)) (node (lf 131403384971407) (lf 8658067577) (lf 131403384971407) (lf 131403384971407)) (node (lf 8389107741) (lf 3490145) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 1117024657037197352) (lf 5973401625) (lf 5973401625))) (node (node (lf 1319063) (lf 1974510) (lf 13959299092) (lf 1319063)) (node (lf 7583703085) (lf 3375385) (lf 7583703085) (lf 7583703085)) (node (lf 11806492703664705601584) (lf 3391869) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1810525) (lf 1117024657037197356) (lf 1810525) (lf 1810525)))) (node (node (node (lf 1206988891270258698) (lf 778319) (lf 98312) (lf 1206988891270258698)) (node (lf 319523) (lf 2056315) (lf 884784) (lf 319523)) (node (lf 106115288719513) (lf 3506487) (lf 106115288719513) (lf 106115288719513)) (node (lf 14698537163) (lf 864776894657429532) (lf 14698537163) (lf 14698537163))) (node (node (lf 1237015) (lf 7047274567) (lf 101166210138124) (lf 1237015)) (node (lf 26941055131661) (lf 1056887) (lf 884840) (lf 26941055131661)) (node (lf 1548349) (lf 3457359) (lf 1548349) (lf 1548349)) (node (lf 6107619411) (lf 123151745122344) (lf 6107619411) (lf 6107619411))) (node (node (lf 6107144219) (lf 16175194287) (lf 103358656905228) (lf 6107144219)) (node (lf 1071961176664260750) (lf 8658034753) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 139101174472861) (lf 3211625) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510288921) (lf 1080963973643681836) (lf 6510288921) (lf 6510288921))) (node (node (lf 1237135) (lf 8121147479) (lf 884756) (lf 1237135)) (node (lf 7583834161) (lf 3522841) (lf 7583834161) (lf 7583834161)) (node (lf 869299194305118368) (lf 3383707) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 68725718605853) (lf 12818186248) (lf 68725718605853) (lf 68725718605853)))) (node (node (node (lf 5301985295) (lf 1827023) (lf 118753161773064) (lf 5301985295)) (node (lf 1491111) (lf 16980599003) (lf 11946262578) (lf 1491111)) (node (lf 136351858475160) (lf 3350935) (lf 136351858475160) (lf 136351858475160)) (node (lf 100949364644900102929432590) (lf 1008892084880769052) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 5838659603) (lf 66528037642281) (lf 93461709930508) (lf 5838659603)) (node (lf 33538393350157) (lf 2056439) (lf 33538393350157) (lf 33538393350157)) (node (lf 4094124061) (lf 3490135) (lf 4094124061) (lf 4094124061)) (node (lf 6241689621) (lf 864786790262095912) (lf 6241689621) (lf 6241689621))) (node (node (lf 1286173) (lf 62129856946225) (lf 12616957964) (lf 1286173)) (node (lf 35737416622121) (lf 3219847) (lf 35737416622121) (lf 35737416622121)) (node (lf 516155) (lf 3506545) (lf 516155) (lf 516155)) (node (lf 16711885015) (lf 1135012667535654956) (lf 16711885015) (lf 16711885015))) (node (node (lf 6509830173) (lf 16712130743) (lf 11140956198) (lf 6509830173)) (node (lf 12483739827) (lf 3359007) (lf 12483739827) (lf 12483739827)) (node (lf 565315) (lf 702645107706527768) (lf 565315) (lf 565315)) (node (lf 8389369885) (lf 12819300400) (lf 8389369885) (lf 8389369885))))) (node (node (node (node (lf 4765048839) (lf 139103053766813) (lf 1564740) (lf 4765048839)) (node (lf 794657) (lf 1693419988264484952) (lf 11945787440) (lf 794657)) (node (lf 11437512784544503578662) (lf 3162411) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430101703) (lf 1116976278525018136) (lf 14430101703) (lf 14430101703))) (node (node (lf 10035389090458612383756) (lf 106390194929471084095471648) (lf 936852081955274760) (lf 10035389090458612383756)) (node (lf 57727649128457) (lf 14020102025499227553884) (lf 12348915816) (lf 57727649128457)) (node (lf 94905178124558541550600218) (lf 3547567) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1712335) (lf 9298239962830412316700) (lf 1712335) (lf 1712335))) (node (node (lf 1253401) (lf 1639371844329750572) (lf 7248150540) (lf 1253401)) (node (lf 91277957943850287122169870) (lf 1958111) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8389140541) (lf 3408225) (lf 8389140541) (lf 8389140541)) (node (lf 1777753) (lf 1080977167783411752) (lf 1777753) (lf 1777753))) (node (node (lf 188431) (lf 111225898279995991999184976) (lf 393236) (lf 188431)) (node (lf 62125695672361) (lf 3326221) (lf 62125695672361) (lf 62125695672361)) (node (lf 1564855) (lf 3539321) (lf 1564855) (lf 1564855)) (node (lf 16711884953) (lf 1080987063388209196) (lf 16711884953) (lf 16711884953)))) (node (node (node (lf 2885787659) (lf 794719) (lf 1826920) (lf 2885787659)) (node (lf 12953329817) (lf 16712122584) (lf 14093533232) (lf 12953329817)) (node (lf 135801968418983) (lf 3424565) (lf 135801968418983) (lf 135801968418983)) (node (lf 1769670) (lf 783712100156801052) (lf 1769670) (lf 1769670))) (node (node (lf 1946361877) (lf 1013431976714698912) (lf 884744) (lf 1946361877)) (node (lf 1425579) (lf 139105067049149) (lf 12617318460) (lf 1425579)) (node (lf 9224227824150620029098) (lf 3342661) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16175079633) (lf 105557411594280) (lf 16175079633) (lf 16175079633))) (node (node (lf 118759605084310) (lf 7584210991) (lf 12348882956) (lf 118759605084310)) (node (lf 131403384938639) (lf 8658067553) (lf 131403384938639) (lf 131403384938639)) (node (lf 68723570745373) (lf 3514795) (lf 68723570745373) (lf 68723570745373)) (node (lf 66526963769431) (lf 1135039055815114792) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 1319055) (lf 16175186128) (lf 118754235842580) (lf 1319055)) (node (lf 4362477609) (lf 3408153) (lf 4362477609) (lf 4362477609)) (node (lf 11806492703664705601568) (lf 3416479) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6510321755) (lf 1135039055815114796) (lf 6510321755) (lf 6510321755)))) (node (node (node (lf 1171471) (lf 1843423) (lf 163848) (lf 1171471)) (node (lf 352291) (lf 8389615707) (lf 11945934898) (lf 352291)) (node (lf 136902151184567) (lf 3359035) (lf 136902151184567) (lf 136902151184567)) (node (lf 14631420107) (lf 927827290380140572) (lf 14631420107) (lf 14631420107))) (node (node (lf 3691192343) (lf 7047274535) (lf 846767993437601804) (lf 3691192343)) (node (lf 59926672416811) (lf 1007735) (lf 59926672416811) (lf 59926672416811)) (node (lf 4362575931) (lf 3490127) (lf 4362575931) (lf 4362575931)) (node (lf 5839151123) (lf 131948911886376) (lf 5839151123) (lf 5839151123))) (node (node (lf 3959644179) (lf 16040714415) (lf 936852081955274764) (lf 3959644179)) (node (lf 1071961176664227982) (lf 8657969249) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 105565801365660) (lf 3244397) (lf 105565801365660) (lf 105565801365660)) (node (lf 8120901657) (lf 864793387331960876) (lf 8120901657) (lf 8120901657))) (node (node (lf 8191210140627507527822) (lf 8121147447) (lf 11140464678) (lf 8191210140627507527822)) (node (lf 1466419) (lf 3391773) (lf 1466419) (lf 1466419)) (node (lf 106115624304824) (lf 3506559) (lf 106115624304824) (lf 106115624304824)) (node (lf 8389402717) (lf 778248) (lf 8389402717) (lf 8389402717)))) (node (node (node (lf 13892968591) (lf 1843297) (lf 393224) (lf 13892968591)) (node (lf 12215238823) (lf 16980598971) (lf 12617973820) (lf 12215238823)) (node (lf 1531963) (lf 3408193) (lf 1531963) (lf 1531963)) (node (lf 1712209) (lf 1080949679992438812) (lf 1712209) (lf 1712209))) (node (node (lf 5838921751) (lf 1621357445551800360) (lf 101166478606348) (lf 5838921751)) (node (lf 59927477755949) (lf 2056431) (lf 59927477755949) (lf 59927477755949)) (node (lf 8389107771) (lf 3539287) (lf 8389107771) (lf 8389107771)) (node (lf 103367511432038939215151126) (lf 1080959575597105192) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 85837127663781805736280084) (lf 62129856913457) (lf 7248314380) (lf 85837127663781805736280084)) (node (lf 3288719401) (lf 3211529) (lf 3288719401) (lf 3288719401)) (node (lf 516151) (lf 3252619) (lf 516151) (lf 516151)) (node (lf 14564384921) (lf 1008919572671741996) (lf 14564384921) (lf 14564384921))) (node (node (lf 270361) (lf 16577650871) (lf 11408900138) (lf 270361)) (node (lf 1491123) (lf 3440927) (lf 1491123) (lf 1491123)) (node (lf 581699) (lf 83565836828696) (lf 581699) (lf 581699)) (node (lf 15101305051) (lf 12818645040) (lf 15101305051) (lf 15101305051))))))
set_option maxRecDepth 524288 in
private def p10424 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4e4097c3fb025d0a6e1dd814d0712116c14d83ae87e312c413083b7014e10a20a7c0ef07b505061f78139028e05341ed822d073d04e61f783d9029e04e422d83da816706040018329065612ec16e83f0815b02b405980bf017a1182059c457018212b2056c0ad0166028c23c40b3876e098425940ad815a048405940ad857e0fec09782b3015904be15f812f0243032c05740ad87f6050421383d70242032c05643d788b603cc0a74121824209841f783d902720f6a090c499090a04841eb83d8884f029c2134141876e0eec1d6814104c2116c2568139075d053e1cf814f07dd0f5e13080f107ae1262059c483017e02cc2424483895a02dc241414187120edc1dd83ad04c20504256433d83a20cf2026c083009905c61668170833706840cd4373859e0dca109c13f0425137e13083b6808709fc021417183a605c219ac2770211026e04d833503390da60e78368849b006c0d1824d0339137615f82b0881701f402f436985a612e211ac0f30051086e11a821a85c70b8c120431f846e000c052809885cf0bb402542bb8576132210ec1a10036021c1b480288437086c10e81890815031e00a82e7063d007600e80c686b70d6c13544db835a09ba1f8c3f1047d13660478119098505c610781f702e21116222828489af0b8c11f4357814e0d5a266c243017613321fdc10b01fd0fc6071809886cf0b54142815b064a0d9a184c0d901d20fc2172c30905ca135204fc09f07f50f5e09083d685b70c4c16d433d807212e425e80488237011c08d42bb867a0aea04fc16702d2027a26ac00f0029046e140811a89a308d412044c983a21322083c27701f2041a0cdc0870036066c1144175811e05d21b8c2cf06e108be049822e811b023410c4251810e0684128414f829e05041ec44c9807209d40df426786920d2c1b0834104ce0a2225fc2110449099e15c8266897309d4142436f806e0b4c04181d906dd0d7e01f835e896f000c04a4441805a01e402f419b83360cd619a834a830b03e40c2437383ee020c1b943b984161102021c04303890dde02081c486eb03cc07683b886e707541b8c225069f0d3c155435f84f204221acc0b1003d0cbe0d58050842707ec109431b80820c6a01ac15d060208c4092803501ee044200fc01f06b10c7e197818085c70b7419542518036009a026c22909a20132063c251018d03861a5834105d60d1418580f30032093c07080c9014a00a2093c339063d019616e82e2802f005c032812684d30d7c134436f84521344025436d81620342193c209064d0da625c822886bb0d7402541eb854207aa1b1c24d06c50bee17d8370864f024c1934127824e02a406a43638036066a1afc35b04510d76179832286b70d341ae435984ae0352156c225055a0d3e19c834684e306b4138434382c60d7a113c1e50122089a19bc08b09850c9e0d5822e8637061c0e24249803600a2113c1ab06a9084618d8350819f05a406741e982fa09220b8c2d30991044e10881e881930584064407180e2044a0adc15b02e1031e0b080c68157025c055409b841e089a04ac0950135026604a8098820f057c083416f82b605ba0b6c15b02d9066e10a819a80d30c9c0344325864e0c9218dc32706350bd619382f485f30d3c17c431d869e0cda179c34f05e50b9e18e82e685cb0d0c172434186b60d6219ac35b06690c3e1b1830e86770d8c19d433986de0db217ec37505f908c61ba823086670dd41a0431786ea0ce2188c37506650c061ba831685ff0dd4188400186d2000215dc37705750bf61b982ba80d30c0403442db85fe01a2118c2fd00d1000616d8000842701f41078227068e0dbc1b682990555048e0ae8122824b0574092412782ba049a0dfc213037d070610981c0833b08540ce4225841e0892110c20f0441088e1078222842f085c118443d82ca10f20c2c15d097d05fe0bf818481a705a4069413382ca04ca097c165025d071610d81c48387086c0e1411182ce0442116c165096d05de0b1817682eb058c0ba4219842e08b20f5c21903d508ae10b822a845f085c117415581160552269c04909a30d24178c36305e10cf61a7833c86270d8c18944cf84aa09b222dc08b02f1111e0478178819f0b2c067807685f70c9c17d429b81d203d41db41e980b20a6c0da81e88453083c114444586920d861b183608887083c03e81f90449110610b844082630594098444183ca0244116443d853e04c2064c0190191035e16682aa818705a406b40b98172030c22080b708b5030e06180b3088502e621e84450172111a266c097001e02aa118c1b10461132e019805e8993074c11244c7812605e2262c24f02c2038c00c80c682ab05540bc418182fa0602028c217012608c2027c04f00da0142084c15f02110b7e16f832a86170dd418542f786de0bda0bdc163022e05ea261c16302f5038612780e104d51306191834d869e0d3225fc29b00b204921b5c21902ca0a84165435f812605ea0c2c239000e061216fc36b05bd0d5e130823e84930604124832d865a0d7c1ab44bd85e60d3c1b2411380de01b406b82c302250d5610b823086070d5418140d582d20352198c34306610d561b48352860f0da418342dd85ba0d52068c16901a112ee1b4830289730d2c175c35b05d505e60b18178896f05440458178894f099413184a68187030c05f80b90879) (ReplayFast.packedGroup 6 0x6fe14881be80cf019c025417f810e0aca003c17f000d07ee09f8184826307dc155407d80fa08e2044c0890261021604282d8804b0094206414d829a07ea0fac1f5088104e61698138847307e41454235859e08920dfc08105b102fe1538346801b02fc00640078472001a0dbc07f001608d2017c02f04d101ae0a9806b087900f6000803d036e06fa0eec11702ed044608b827d022201b40bd405783ba015a077c0ef072906260478179822a130a061c0c302f103ae0758188825f04bc1f342e5834a01c2171c3050709078613d827f0239030e03780c28083010413d81e1038504ce043813285b7008c13642a185c60602127c2e5099905d624a8449017611fa06ec03705b603720b7c1e300a1018e09f806281c7038c12782d7041606941ad4103812e003c000406381f20a6408182ff0602018a098c20b09820b62093c2ab024e05ba02dc05b054204c208cc11902e907ae104822a8157016c0f5405784f60a3a012c3f7004a1002009c307002602ac02b80008607059c13e82ca85f709540d7412d825a02c20d7c1af04dd0b7e16781f705320d3c11042d981ea0792163c27506cd0af615e81dd051d0ae60cf826e84170b5c105428385a20694105834906960d841a08283057209aa105c087034a08a2046c20b011906f60de84908087061c02141bd88ce06f4246426980aa07cc20541e585b2056a092c2d704d1024604881e505bd0086212802108a5018e19a806302490afe0e9814e8567074c0fb8370800f001c04a40db8072036c25c405f829a017a153c339054d077e0ef831a816f02dc1aa409b859e026a0b7c2d502dd0a6e07c835e8423077c1bb405f852e07d402a805e82070c34081412383ae0aca082c07d00a602d41088122816702cc08240eb86ea03aa148c31d0645035e15f81ed0561017e02f82fb01ad04de0a28137072507ee167802d03f6085a035c06b02f1084e109838703aa0fa20a7c2cd00fa053a145c053027a132a0a7c14d03f6053c112421788860d1c17b840b00c6085a144c14d07290a1e238826108dd0a1601b8083053508fe0d281a307bd085e0ea8083005e134c221421383ae074c1c141c583c60cba0c7c28b056a0a1a0c6c1db065d06261ba83ec82e702440f2821681bf037c1c4414f86920d1c1b08339050a0adc06b4141810605c415b837282670b4c114412b83b6085a011c2710045037e06f838e807f00fc0df4105820a0e32074c2c301d1048608b8290820b03941cf40f181ca0f9a075c0e5079903a60f1828e81cf076c02140dd806e0cd205ac2d7045101de05a807702820f6c06e83d281b712f402540b780da071205ac07702820eda059c0f301da0e22056c0d1015a0edc06f83d281330334078814e80e30b3c10940238046026406680d10986023c1a182c3052202d40908071016e067c07680e505120e041e583cd078203041b78435089e02cc22640b78986023c06882570686036c09540b5816e114405a8480816f030405b843e81b7129c25182610941034607683a6819b03b40744077861203ac06d80e70779011611b831f060608fa011c1890356008c04c836d0312067c16183a704ae01140c7828f0306092c07283cb079a0f1c04382d30036026c0f684dd03ee0f3a022c19f026a01140e380e507960f3404382d304520d241878361020a0da41c081df079101161d380e902e60b2415f82c7022e04640ee809d01fe01140688077019a04cc07283c107020f0c01880f908620304234418986da02640c68191075e076c1d3825703110ebe0c8818d074e095c0c481df02550ea623a80c1086504ae07283cb07020f1c0d0803108d90346039812b01a10e9e06c80e5077d0d96169836486db03b404c4365888a08a2082c03102090cc61668284860b07641f342f385a6020c0ec8228815b03cc056417f860a0cc40bf412b82560db216fc1a906a902e6018833c8133026405c429b805a134c11440b9817210b204cc09904c20a6c161829107da0edc05380df01de0f4c1ed82570686130c1f083e7011e022c16981a1070a0e7c0ec804d805a013214dc29b01310ace142836505e6099214dc261076e028c053829b029e04541c28031082d053e0a783b68537027420d4289884600842284265806201220a0c0e301ea0f42056c0e3075102662328021085d008e01180ad013212a209cc277051103a607480e5078904be0d083e081e303cc07a83ae817f0b7c0c04099857e0acc04c40b98042118a04cc099018202fc22c4099825e02e4257809901e204e2097c4af01320f5c09780a188f6028421640b987b603cc1d740ad896a008e0568023017202fc060844a8273051c1f740b984c2050424f40ad804612aa04cc3bb028e05341d7845b0711008e04c80ad04ca0afc1598023017e0edc09c80a3014e04bc20d40238046030405c829b014610da14dc0c1074d02e609080b8804709941db80a70046104a056c265057e0acc258829b057e0acc1db81390146029c09784188133026405643a788aa10dc05984128537052c0a48143074e116c1f9425989ae06020a0c2bf05660502059c2370165026604c80bd84b202fc05e846484b312c4060845c81330a6c04c80c58146029c20d4099876e098421783b704c2008422f8439030208dc0018329034e12ec12c80c501310a6e1f882bf05660a6c053842f04c2)) (q (ReplayFast.packedGroup 6 0xc4406e8297073602ac0c9819501b20e5a00ac3a3000a0df408c813502c6021c05a834706720004145829501b9004e002837d02b20462003c2d7000a0df400384d9072a03d4039816c800f00141be800104360a7c14e8393073606e40f7811300820e62002c389000e002c002839d03aa020c008839f04160d241a582f105d6019c0db40118002136a003c175000b00141cc8007074201fc13a8039002213240da839b0026048c1d1401384020a741584011800a0e6403f81cd00720cfc17a8264800f078c00380df000a0e640e6838900161072003c3890016001c1ca80ef010200141cc803900220214025839f05da0bc40d883170642056c15a82d503820e840c181e30315004600281cd0731001e17d839f038a0e84168800501da0e62002c00500ae0e82002c007073e06c40ed807f000a01441aa822b072a01b416a815b06420d840ff801104e606e40e14007800e0e4413b8005031a0e5409b832106c2076c0d5801183d609641d14007800a06341ca813706460c740ed80e70086060c1268396800b076c00081af065e0e7c07a839480030b0c000800500320e82002c001002a001c1cf8173028a0e740028396800f000400382270739001e0098001002a0e5c0d180058036008c043801d000a009a000c029073e0df40008007072e092c00d81a3007600441cc81db016e0cbc0c18395037e0672008c37d002600a4008839e80770df40d5800080530df400081b1005207fc1cd820906fa00040d8802903da004c12a838f02c2001c1cb821504960e8c166829700760e54049812b073209d40da82ba80770e8c03f816b00e60332014c01306fa0004011822f04560e540ed80d10731005616181df0029004e1d082c3002600660f3828e80270e841be80e90001001e009801480030e740008007074100061ce802303b200041cf825302fe0e5a000c1d90046082c0d2834b00020bac0028250802b0e641298257073e00541ce81a5073e0b5c1c78087071203840e48228802b02441be8253073e0e6400a83a1002301fc0084015873202441be80390352094c1cf816f072a07340428388802706a40c380b680230b4405c4001802201fc1cb8257071e0064129839f05a2008c125837b06f2083c0ec82f3024a038c1a2834b01c208ec18582eb098a032411c8029001e090c001801501760b8425d80010026025407d809680230e5c1be8091073a0df41cb8257071e094c1cf82d10586021c0ef8399039e04cc0708388800b074c0118087003a092400d82d3049604cc0cd8345062206740c18005002205e41be401182660d2419d801105860dec1bc8211073209d400a803d05c1007600d824b05860ba417583110696067409982f30306073c1be82110731001e00381d50502087c00e803b073d00761298144800f0754041821f041e008c125837b00ca0e7c129825501ae0e5c1c783a3027a006c0b082cf0286026c0a3821d03360d14002800b0616032400e8007048a08c400981f480cb0754140803b81060b5c011824b06f60de40d2820b024a0d141a5835106160c44175834104d6062401d838f04ae0e5c0cd824d04a200442688065002900ee0d28083041e058400c80c9098a08e40148003046e090c007824106a612ec0008013096e00ec034418986960bac011800b01c209241c78257072d035e1ce81d50106008c1298145072e006c1c4800b00520bac1a580d7044505fe169821d02f3002c1c440b78586076c05b4175873a05c60d2839f028a094c15c40ef803e03bc1c4413d827a07e40fb83a2827b0fac0fe839c827704ec09e838882d3054c223415f814a124a0a4c3b3076a07c41dd4077804601dc0b4828a82470b3409140df803e037a09dc14902760e2a05ec1630179036e0e880da825f08fc097413d827a0eb2044c395073a02241cf414b840e06e20a3c269044104c60988246817f0b3c05f8234828b0e740d083968287021c11a4131865a0602027c04f03560642027c04f026104de04081e482630a4c0988213094904c600f8488824f022c0bd40ed80fe02e2072c2e307d90376167813081a3020406840b1828604da039c073016103660d1836281a70b44133409782be0372009c097002503460e582c6817702ec12740cf827e0b7a02fc07900bd03361668126816302c414483dc817b0a7414540b1828e05141d14075859e0ab2039c1430292052c1d2406182ea007e138801e80bf00b402f401f803e0342022c2af0515007e26780230162033403080bd008a007c06980d500e601bc03a84c3021a033c157829d032e0662030c0cd01620624022802301aa01bc03980b101a603340b480bd0986043414580e502a2018410282a2819b026412a80cd04dd02c60228023013a034a022c0d90162023c0bc809d008902c6011826d01b202f405880e581ca02cc076802d075102c60a880b081db03b41c040cd835a0332060c08702fe0adc0b84045854e011406082ab09690116231804508290aae23e8045085d0a9e23e80c1087509660eb8330814f029c12c40d984e20332022c0ed014e03640224085801601fc1ae80848523080410c412184fa048210dc21b0605033e10d80ce85170b2c10dc3f9081e086c204841103020cac16e8357080509a61a582eb047100fe13c803e83eb0b8426a405580aa07d211cc087004d001e01b8039000d) (ReplayFast.packedGroup 5 0x2c00f8021002a0ed410583450602096c0d280ad00460adc00b802500a6000401380cf0775006e08f8021003e04ec09f801a804b008400f800b04b603ac13b83ab056e09cc00a83b504160d1c19c834906c20b440148023004a009c1dd813f0552001c0c74025823e0d1c17b8345010e000409d82e5004a0eec08a80bd06fe00bc1d9402181e6002a00dc0270775005600580f3003e00541bf80310021005600f83b9000200cc008400b803e002c13883b68017007c0148023007e002c16d83ed002a054c0a883ef00020b3400d8021022a0e1402f802d00f20f9419e836b03c20f8a010c2db003600a401f811d0042089c0784021803e002c16d8029007e00541f6815307de04d4060401b805200fc00f800b05b60fb400a81510002054c1f78343057e0f9a00ac02902ee00a42238029007e0474014803f003e002c16d83ed098e00140bb801f07ce045408582e300d608b41f7814f0001002e16d8029003e00540008027007e0fb41ec83ef059a008409f806307aa04541c2800b00fe036c1f1801b02820f9a00dc3ed03ae076c215401585b600a401f801f015a03ac1ec8015070a00f41f3835903a6006a01ec05d0052131c1938158803700a4047801f00f600fc07583e7025e0b4c114834906260d842618029007e03ac00f811507aa04e40518106802b007c03d83d900a600a401f80eb015a0174023800b00860d641f0801b002a0f9c072812f0081005600f83d902ba008c2638051045e071c00a803d05cd010e0cf804701d6007c0d583e701ca0106169804c802b00dc01c83d507c609fc00a8158807f0014090809c806b03e40094025804a00d201ec025046100ee01282fc804f0554013802985b60262013c027029606f2013c20d004d00960128215041e100400f81ab034e0f7a013c011092206ec2474015802a011200ec015051500660808010800b001420f815f08ed005600a83fd002a027c00c8237080e059c0b183f500060294150811b001900661ff801585820b24162816304da01da008c41708ea119c239801108d5004e24d8497093a1084243801184c2007c05382330261001e00f84de800b0314050400180020e74002822706f9000610f8171000e074c0e483a1073209ec00082bd04360a2c07f839102c605941ca83930162055c07c8404800f001c008839e800f001c1d0825b071202cc11e8282800f096c10f8089000a0df404380b5068a0c041998351064a001c1c883490626000408c81350026054c1c98185073602f413d829b0731004e04380b5068a0ccc1a88325000e0e441a3833906920cec1d1801504f60e6401f81b3002600141be8119026a))) (q (q (ReplayFast.packedGroup 4 0xa4003803f002a13641bf803704f2008418a829b02120eb407b822d00d6009200bc01f0052001c01f84d906fe00540058017076200e400d804f022e0eac13c8021062a0a6c08483ad01ee08b402d8153004b00040a683ba80430d34105401b80160b5c00a801f0052001c01f84d906fe006c13e828d07560cdc00081a50509006e00f8029000e00fc00b83b1004600741b580bd052a0eb41dd81f7027e057400f8029000e00fc26c837f0106002c16b8015044a01d41a2825d04c600ec03882790002049c1d5401780ae001a00ac01f0052001c01f84d906fe00540ea83b4802b00a4003803f003e13640e3804f022e0eac00a83ad06fe024c2638219026a07b400b83b300b2061418c82f908820234000401784060a440ac40158052001c01f801f09b20dfc1168001005a0042003c00b04b6007c00a80eb00420ed40e980210016096c05680290046007c00b83ad000e0eec14f801a800f009400f8021001600541da820b06920d8412d808701d6063c00381f7017d009600f80210016096c00a83b5034a021c07582b706c9006e0b4806b02a600740618177021e047200bc00b003e008400a83b504160d1c17b801705320eec013807d0001005e00b815d0016007c0108015076a082c1a2825b034a03ac168803b04ba097c06940178036) (ReplayFast.packedGroup 3 0x2600c848a800f00240814001803e008c014800b000e136401f837f002a005c1da80930686131c0bd8135075600dc00d822d02a600041dd8079005a012417782f700aa0ecc1b5828d050d006e0148007007e007c00b83b5012605ec1d583ad01fa00d200bc0150052001c01f800b04b6008c00f8017075605ec08881dd043602b4037808b01ee04d409480d5034a00041d680a90209005e00a801f0052001c01f84d906fe008c00d83b104f6007400b822d053e009200bc029000e136400f803f06fe005c1d9808300160b5c00a83ad0042009c000813b005a07cc10b40218766087c1dd8149097e07ea00dc01f0016)) (q (ReplayFast.packedGroup 2 0x4424a8243091a1124030800d001e07a408f800b018d003622480330175001e2448005091a004420f801708ee000e0018031001900162468011000a005400480130056122420f8007002f02bc04e80cb021a04b400e400788920604194817d000e11fa00ac00507f61222004c0090025002e152805d02b1) (ReplayFast.packedGroup 0 0x1091a00440028007091200241fd84770006107a003c00708fe))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10424 : (runProg 5 (evenMask 217) (s10424,get4 s10424 0) p10424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h26 h28 h42 h58 h82 h84 h86 h88 h90 h100 h102 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u66 := (R (R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86) u90 90)
  have u114 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u90 90)
  have u98 := (R u114 (R u102 (R u100 Z1750 100) 102) 114)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have good : Claims4 f s10424 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2377,(R (R (R Z6399 u58 58) u88 88) u122 122),(R (R u1 Z18 1) u2 2)⟩,⟨(R u15 Z764 15),Z3071,(R (R Z7432 u28 28) u118 118),(R u15 Z764 15)⟩,⟨(R u26 Z1294 26),Z3467,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R Z4934 u84 84),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50)⟩⟩,⟨⟨(R u8 Z365 8),Z2475,(R (R (R Z6817 u58 58) u68 68) u122 122),(R u8 Z365 8)⟩,⟨Z976,(R u127 Z3166 127),(R (R Z7670 u28 28) u116 116),Z976⟩,⟨Z1452,Z3616,Z1452,Z1452⟩,⟨(R u8 Z2039 8),(R Z5086 u86 86),(R u8 Z2039 8),(R u8 Z2039 8)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z2671 u36 36) u50 50),(R Z6935 u70 70),(R u79 Z545 79)⟩,⟨Z1092,(R u127 Z3256 127),Z1092,Z1092⟩,⟨Z1510,Z3733,Z1510,Z1510⟩,⟨Z2214,(R Z5244 u84 84),Z2214,Z2214⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z2872,(R (R Z7020 u70 70) u118 118),(R (R Z719 u70 70) u74 74)⟩,⟨Z1189,Z3372,Z1189,Z1189⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3860,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2278,(R Z5394 u86 86),Z2278,Z2278⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),(R u102 Z2388 102),(R (R (R Z6568 u58 58) u98 98) u122 122),(R u8 Z147 8)⟩,⟨(R u15 Z768 15),(R Z3096 u28 28),(R (R (R (R Z7511 u28 28) u58 58) u88 88) u122 122),(R u15 Z768 15)⟩,⟨(R Z1364 u28 28),Z3524,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z5057 u84 84) u86 86),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R u8 Z378 8),Z2479,(R (R (R Z6838 u58 58) u68 68) u122 122),(R u8 Z378 8)⟩,⟨Z1023,(R Z3199 u58 58),(R (R (R (R Z7686 u28 28) u58 58) u116 116) u122 122),Z1023⟩,⟨Z1480,Z3632,Z1480,Z1480⟩,⟨(R u100 Z2061 100),(R (R Z5193 u84 84) u86 86),(R u100 Z2061 100),(R u100 Z2061 100)⟩⟩,⟨⟨(R Z588 u28 28),(R (R Z2778 u38 38) u50 50),(R (R (R (R Z6958 u58 58) u70 70) u88 88) u122 122),(R Z588 u28 28)⟩,⟨Z1154,(R u127 Z3261 127),Z1154,Z1154⟩,⟨(R u26 Z1517 26),Z3760,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u42 Z2243 42),(R Z5300 u84 84),(R u42 Z2243 42),(R u42 Z2243 42)⟩⟩,⟨⟨(R u15 Z741 15),Z2883,(R (R Z7105 u74 74) u118 118),(R u15 Z741 15)⟩,⟨(R u8 Z1196 8),Z3392,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3866,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2318,(R Z5413 u86 86),Z2318,Z2318⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R u63 (R u15 Z2417 15) 63),(R (R (R Z6712 u58 58) u118 118) u122 122),(R u1 Z201 1)⟩,⟨(R u79 Z791 79),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z7563 u58 58) u88 88) u122 122),(R u79 Z791 79)⟩,⟨Z1390,Z3572,Z1390,Z1390⟩,⟨(R (R u100 (R (R Z1870 u68 68) u98 98) 100) u116 116),(R Z5075 u86 86),(R (R u100 (R (R Z1870 u68 68) u98 98) 100) u116 116),(R (R u100 (R (R Z1870 u68 68) u98 98) 100) u116 116)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R Z2505 u128 128),(R (R Z6888 u70 70) u74 74),(R u42 (R u26 Z475 26) 42)⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R (R (R Z3224 u118 118) u122 122) u128 128),(R (R (R Z7732 u58 58) u118 118) u122 122),(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117)⟩,⟨Z1496,Z3649,Z1496,Z1496⟩,⟨(R u100 Z2073 100),(R (R Z5202 u84 84) u86 86),(R u100 Z2073 100),(R u100 Z2073 100)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R u63 Z2826 63),(R (R (R Z6980 u28 28) u70 70) u118 118),(R (R Z617 u68 68) u74 74)⟩,⟨(R Z1176 u88 88),(R u63 Z3269 63),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z1529,Z3764,Z1529,Z1529⟩,⟨Z2252,(R Z5316 u86 86),Z2252,Z2252⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z2911 u88 88) u116 116) u118 118) u128 128),(R (R Z7165 u74 74) u118 118),(R u79 Z745 79)⟩,⟨Z1200,Z3434,Z1200,Z1200⟩,⟨(R Z1631 u28 28),Z3879,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨Z2351,Z5461,Z2351,Z2351⟩⟩⟩,⟨⟨⟨(R u15 (R u8 Z308 8) 15),(R u127 (R u79 Z2443 79) 127),(R (R Z6777 u68 68) u118 118),(R u15 (R u8 Z308 8) 15)⟩,⟨Z940,(R u63 Z3128 63),(R Z7616 u118 118),Z940⟩,⟨Z1439,Z3595,Z1439,Z1439⟩,⟨(R (R u102 (R (R Z1975 u70 70) u98 98) 102) u118 118),(R Z5082 u86 86),(R (R u102 (R (R Z1975 u70 70) u98 98) 102) u118 118),(R (R u102 (R (R Z1975 u70 70) u98 98) 102) u118 118)⟩⟩,⟨⟨(R u15 Z519 15),(R u49 Z2610 49),(R (R Z6930 u70 70) u118 118),(R u15 Z519 15)⟩,⟨Z1085,(R u63 Z3241 63),Z1085,Z1085⟩,⟨Z1504,Z3716,Z1504,Z1504⟩,⟨(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121),(R (R Z5206 u84 84) u86 86),(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121),(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z2855 u115 115) u117 117),(R (R Z6989 u70 70) u116 116),(R u15 Z634 15)⟩,⟨(R u8 Z1185 8),(R u63 Z3273 63),(R u8 Z1185 8),(R u8 Z1185 8)⟩,⟨(R (R Z1551 u86 86) u90 90),Z3829,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2261,(R Z5360 u86 86),Z2261,Z2261⟩⟩,⟨⟨(R u15 Z759 15),(R u63 Z3037 63),(R (R Z7382 u58 58) u122 122),(R u15 Z759 15)⟩,⟨(R u26 Z1236 26),Z3456,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z4125 u86 86),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u42 Z2361 42),(R (R (R Z6028 u58 58) u68 68) u122 122),(R u42 Z2361 42),(R u42 Z2361 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z2378,(R (R (R Z6400 u58 58) u88 88) u122 122),(R u1 Z91 1)⟩,⟨(R u15 Z765 15),(R Z3092 u58 58),Z7437,(R u15 Z765 15)⟩,⟨(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u58 58),Z3498,(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u58 58)⟩,⟨Z1765,(R Z4948 u86 86),Z1765,Z1765⟩⟩,⟨⟨(R u8 Z369 8),Z2476,(R (R (R Z6827 u28 28) u68 68) u118 118),(R u8 Z369 8)⟩,⟨Z977,(R (R Z3175 u117 117) u121 121),(R (R Z7671 u28 28) u118 118),Z977⟩,⟨Z1468,Z3618,Z1468,Z1468⟩,⟨(R u8 Z2040 8),(R Z5087 u86 86),(R u8 Z2040 8),(R u8 Z2040 8)⟩⟩,⟨⟨(R u79 Z557 79),(R u49 Z2707 49),(R (R Z6944 u70 70) u118 118),(R u79 Z557 79)⟩,⟨Z1096,(R u127 Z3257 127),Z1096,Z1096⟩,⟨(R u26 Z1511 26),Z3756,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2238,(R Z5255 u84 84),Z2238,Z2238⟩⟩,⟨⟨(R u15 Z731 15),Z2875,(R (R (R (R Z7035 u58 58) u70 70) u116 116) u122 122),(R u15 Z731 15)⟩,⟨(R u8 Z1192 8),Z3373,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3861,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2285 100),(R Z5405 u86 86),(R u100 Z2285 100),(R u100 Z2285 100)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R u102 Z2389 102),(R (R Z6600 u58 58) u122 122),(R u8 Z158 8)⟩,⟨(R u79 Z787 79),(R (R Z3097 u28 28) u58 58),(R (R (R Z7521 u58 58) u88 88) u122 122),(R u79 Z787 79)⟩,⟨Z1369,Z3536,Z1369,Z1369⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u116 116),(R Z5061 u84 84),(R (R u100 (R Z1865 u98 98) 100) u116 116),(R (R u100 (R Z1865 u98 98) 100) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),(R Z2501 u128 128),(R (R (R Z6877 u58 58) u68 68) u122 122),(R u1 Z414 1)⟩,⟨Z1048,(R Z3200 u58 58),(R (R (R (R Z7687 u28 28) u58 58) u118 118) u122 122),Z1048⟩,⟨Z1481,Z3633,Z1481,Z1481⟩,⟨(R u102 (R u100 Z2067 100) 102),(R (R Z5195 u84 84) u86 86),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩⟩,⟨⟨(R Z590 u28 28),Z2806,(R (R Z6971 u28 28) u70 70),(R Z590 u28 28)⟩,⟨Z1168,(R (R u127 Z3263 127) u128 128),Z1168,Z1168⟩,⟨(R u26 Z1518 26),Z3761,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u42 Z2245 42),(R Z5307 u84 84),(R u42 Z2245 42),(R u42 Z2245 42)⟩⟩,⟨⟨(R u79 Z742 79),Z2884,(R (R (R (R Z7136 u58 58) u74 74) u98 98) u122 122),(R u79 Z742 79)⟩,⟨Z1197,Z3395,Z1197,Z1197⟩,⟨Z1606,Z3868,Z1606,Z1606⟩,⟨Z2347,(R Z5414 u86 86),Z2347,Z2347⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u63 (R u15 Z2420 15) 63),(R (R Z6720 u68 68) u70 70),(R u1 Z211 1)⟩,⟨(R u79 Z794 79),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R (R Z7565 u58 58) u88 88) u116 116) u122 122),(R u79 Z794 79)⟩,⟨Z1392,Z3575,Z1392,Z1392⟩,⟨Z1871,(R Z5076 u86 86),Z1871,Z1871⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R u49 Z2514 49),(R (R (R (R Z6900 u58 58) u70 70) u74 74) u122 122),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1078,(R (R (R Z3225 u118 118) u122 122) u128 128),(R (R (R Z7832 u58 58) u118 118) u122 122),Z1078⟩,⟨Z1499,Z3680,Z1499,Z1499⟩,⟨Z2083,(R (R Z5203 u84 84) u86 86),Z2083,Z2083⟩⟩,⟨⟨(R u15 Z621 15),(R u127 Z2840 127),(R (R (R (R Z6981 u28 28) u58 58) u70 70) u122 122),(R u15 Z621 15)⟩,⟨(R Z1177 u88 88),(R u63 Z3270 63),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z1530,Z3793,Z1530,Z1530⟩,⟨(R u42 Z2254 42),(R Z5324 u86 86),(R u42 Z2254 42),(R u42 Z2254 42)⟩⟩,⟨⟨(R u79 Z748 79),Z3018,(R (R (R (R Z7171 u58 58) u74 74) u116 116) u122 122),(R u79 Z748 79)⟩,⟨(R u8 Z1201 8),Z3437,(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨Z1644,Z3880,Z1644,Z1644⟩,⟨Z2352,Z5751,Z2352,Z2352⟩⟩⟩,⟨⟨⟨(R u15 (R u8 Z309 8) 15),(R u127 (R u79 Z2446 79) 127),(R (R (R Z6778 u58 58) u68 68) u122 122),(R u15 (R u8 Z309 8) 15)⟩,⟨Z941,(R u63 Z3140 63),(R (R (R Z7631 u58 58) u116 116) u122 122),Z941⟩,⟨(R Z1443 u90 90),Z3596,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2001,(R Z5083 u86 86),Z2001,Z2001⟩⟩,⟨⟨(R u15 Z524 15),Z2652,(R (R (R Z6931 u58 58) u70 70) u122 122),(R u15 Z524 15)⟩,⟨Z1086,(R u63 Z3247 63),Z1086,Z1086⟩,⟨(R u26 Z1505 26),Z3719,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u42 Z2143 42),(R (R Z5207 u84 84) u86 86),(R u42 Z2143 42),(R u42 Z2143 42)⟩⟩,⟨⟨(R u79 Z660 79),Z2859,(R (R Z6990 u70 70) u118 118),(R u79 Z660 79)⟩,⟨Z1186,Z3317,Z1186,Z1186⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3830,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2273 100),(R Z5370 u86 86),(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),(R u127 Z3050 127),(R (R (R Z7396 u58 58) u116 116) u122 122),(R u15 (R u8 Z760 8) 15)⟩,⟨Z1247,Z3458,Z1247,Z1247⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z4127 u86 86),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2364,(R (R Z6290 u58 58) u122 122),Z2364,Z2364⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R u102 Z2383 102),Z6406,(R u1 Z92 1)⟩,⟨(R u15 (R u8 Z766 8) 15),(R (R Z3094 u28 28) u58 58),(R Z7472 u118 118),(R u15 (R u8 Z766 8) 15)⟩,⟨(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u58 58),Z3505,(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u58 58)⟩,⟨(R Z1789 u36 36),(R Z4949 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩⟩,⟨⟨(R u8 Z372 8),Z2477,(R (R (R (R Z6828 u28 28) u58 58) u68 68) u122 122),(R u8 Z372 8)⟩,⟨Z980,Z3177,(R (R (R Z7681 u28 28) u58 58) u122 122),Z980⟩,⟨Z1470,Z3619,Z1470,Z1470⟩,⟨(R u8 Z2050 8),Z5147,(R u8 Z2050 8),(R u8 Z2050 8)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u49 Z2719 49),(R (R Z6948 u70 70) u88 88),(R (R Z562 u67 67) u73 73)⟩,⟨Z1129,(R u127 Z3259 127),Z1129,Z1129⟩,⟨(R u26 Z1512 26),Z3758,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2240,(R Z5265 u84 84),Z2240,Z2240⟩⟩,⟨⟨(R u15 Z732 15),Z2878,(R (R (R (R Z7036 u58 58) u70 70) u118 118) u122 122),(R u15 Z732 15)⟩,⟨(R u8 Z1194 8),Z3378,(R u8 Z1194 8),(R u8 Z1194 8)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3863,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2286 100),(R Z5409 u86 86),(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),(R u102 Z2394 102),(R (R Z6651 u58 58) u122 122),(R (R Z165 u2 2) u36 36)⟩,⟨(R u79 Z788 79),Z3107,(R (R (R (R Z7530 u58 58) u88 88) u98 98) u122 122),(R u79 Z788 79)⟩,⟨Z1376,Z3563,Z1376,Z1376⟩,⟨(R (R u100 (R (R Z1867 u68 68) u98 98) 100) u116 116),(R Z5070 u84 84),(R (R u100 (R (R Z1867 u68 68) u98 98) 100) u116 116),(R (R u100 (R (R Z1867 u68 68) u98 98) 100) u116 116)⟩⟩,⟨⟨(R u26 Z471 26),(R Z2503 u128 128),(R (R (R (R Z6882 u58 58) u68 68) u116 116) u122 122),(R u26 Z471 26)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),Z3201,(R Z7716 u118 118),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,⟨Z1482,Z3635,Z1482,Z1482⟩,⟨(R u102 (R u100 Z2068 100) 102),(R (R Z5196 u84 84) u86 86),(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩⟩,⟨⟨(R Z591 u28 28),(R u63 Z2814 63),(R (R (R Z6972 u28 28) u70 70) u98 98),(R Z591 u28 28)⟩,⟨Z1171,(R u63 Z3265 63),Z1171,Z1171⟩,⟨(R u26 Z1519 26),Z3762,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u42 Z2246 42),(R Z5310 u84 84),(R u42 Z2246 42),(R u42 Z2246 42)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z2907 u88 88) u116 116) u118 118) u128 128),(R (R (R Z7157 u58 58) u74 74) u122 122),(R u79 Z743 79)⟩,⟨(R u8 Z1198 8),Z3432,(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R Z1628 u28 28),Z3874,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨Z2348,(R Z5415 u86 86),Z2348,Z2348⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R u63 (R u15 Z2421 15) 63),(R (R (R (R Z6730 u58 58) u68 68) u70 70) u122 122),(R (R Z272 u2 2) u38 38)⟩,⟨(R u49 (R u1 Z827 1) 49),Z3124,(R (R (R (R Z7566 u58 58) u88 88) u118 118) u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1426,Z3578,Z1426,Z1426⟩,⟨(R u102 Z1899 102),(R Z5077 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩⟩,⟨⟨Z512,(R u49 Z2597 49),(R (R Z6920 u28 28) u70 70),Z512⟩,⟨Z1079,(R u63 Z3233 63),(R (R (R (R Z7852 u58 58) u116 116) u118 118) u122 122),Z1079⟩,⟨Z1500,Z3684,Z1500,Z1500⟩,⟨(R u42 Z2084 42),(R (R Z5204 u84 84) u86 86),(R u42 Z2084 42),(R u42 Z2084 42)⟩⟩,⟨⟨(R u15 Z622 15),(R u127 Z2841 127),(R (R Z6982 u70 70) u98 98),(R u15 Z622 15)⟩,⟨(R Z1179 u88 88),(R u63 Z3271 63),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z1542,Z3794,Z1542,Z1542⟩,⟨(R u42 Z2255 42),(R Z5349 u86 86),(R u42 Z2255 42),(R u42 Z2255 42)⟩⟩,⟨⟨(R u79 Z751 79),(R u63 Z3024 63),(R (R (R (R Z7172 u58 58) u74 74) u118 118) u122 122),(R u79 Z751 79)⟩,⟨(R u8 Z1202 8),Z3439,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R Z1653 u88 88),Z3881,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2358,(R (R Z5974 u68 68) u88 88),Z2358,Z2358⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),(R u127 (R u79 Z2447 79) 127),(R (R Z6801 u68 68) u88 88),(R u15 Z320 15)⟩,⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R u127 Z3153 127),(R (R (R Z7632 u58 58) u118 118) u122 122),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3613,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2002,(R Z5084 u86 86),Z2002,Z2002⟩⟩,⟨⟨(R u15 Z525 15),Z2665,(R (R Z6932 u70 70) u88 88),(R u15 Z525 15)⟩,⟨Z1090,(R u127 Z3253 127),Z1090,Z1090⟩,⟨(R u26 Z1506 26),Z3722,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u42 Z2154 42),(R Z5211 u84 84),(R u42 Z2154 42),(R u42 Z2154 42)⟩⟩,⟨⟨Z671,Z2863,(R (R (R Z6991 u58 58) u70 70) u122 122),Z671⟩,⟨Z1187,Z3320,Z1187,Z1187⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3831,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2276 100),(R Z5372 u86 86),(R u100 Z2276 100),(R u100 Z2276 100)⟩⟩,⟨⟨(R u15 Z762 15),(R u127 Z3051 127),(R (R (R Z7397 u58 58) u118 118) u122 122),(R u15 Z762 15)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),Z3460,(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4905 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u42 Z2367 42),(R (R Z6354 u28 28) u88 88),(R u42 Z2367 42),(R u42 Z2367 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z2384,(R (R (R Z6566 u58 58) u98 98) u122 122),(R u1 Z104 1)⟩,⟨(R u15 (R u8 Z767 8) 15),(R (R Z3095 u28 28) u58 58),(R (R (R Z7500 u58 58) u88 88) u122 122),(R u15 (R u8 Z767 8) 15)⟩,⟨(R Z1363 u28 28),Z3517,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 Z1796 100),(R Z4950 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨(R u8 Z377 8),Z2478,(R Z6832 u68 68),(R u8 Z377 8)⟩,⟨Z989,(R Z3198 u58 58),(R (R (R Z7685 u28 28) u116 116) u118 118),Z989⟩,⟨Z1471,Z3620,Z1471,Z1471⟩,⟨(R u102 (R u100 Z2057 100) 102),Z5191,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩⟩,⟨⟨Z565,(R (R Z2776 u38 38) u50 50),(R (R (R Z6957 u70 70) u88 88) u118 118),Z565⟩,⟨Z1153,(R u127 Z3260 127),Z1153,Z1153⟩,⟨(R u26 Z1513 26),Z3759,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2242,(R Z5289 u84 84),Z2242,Z2242⟩⟩,⟨⟨(R u15 Z735 15),Z2880,(R (R (R (R Z7094 u58 58) u74 74) u88 88) u122 122),(R u15 Z735 15)⟩,⟨Z1195,Z3380,Z1195,Z1195⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3864,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2288 100),(R Z5412 u86 86),(R u100 Z2288 100),(R u100 Z2288 100)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u63 (R u15 Z2411 15) 63),(R (R (R Z6708 u58 58) u116 116) u122 122),(R u1 Z200 1)⟩,⟨(R u79 Z790 79),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z7556 u58 58) u88 88) u122 122),(R u79 Z790 79)⟩,⟨Z1382,Z3566,Z1382,Z1382⟩,⟨(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u116 116),(R Z5073 u86 86),(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u116 116),(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u116 116)⟩⟩,⟨⟨(R u42 Z472 42),(R Z2504 u128 128),(R (R (R (R Z6883 u58 58) u68 68) u118 118) u122 122),(R u42 Z472 42)⟩,⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),Z3213,(R (R (R Z7731 u58 58) u116 116) u122 122),(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117)⟩,⟨Z1495,Z3641,Z1495,Z1495⟩,⟨(R u102 Z2070 102),(R (R Z5197 u84 84) u86 86),(R u102 Z2070 102),(R u102 Z2070 102)⟩⟩,⟨⟨(R (R Z615 u68 68) u74 74),(R u63 Z2815 63),(R (R (R Z6979 u28 28) u70 70) u116 116),(R (R Z615 u68 68) u74 74)⟩,⟨Z1174,(R u63 Z3267 63),Z1174,Z1174⟩,⟨Z1520,Z3763,Z1520,Z1520⟩,⟨Z2248,(R Z5311 u84 84),Z2248,Z2248⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R Z7164 u74 74) u116 116),(R u79 Z744 79)⟩,⟨(R u8 Z1199 8),Z3433,(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨(R Z1629 u28 28),Z3875,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u42 Z2349 42),(R Z5416 u86 86),(R u42 Z2349 42),(R u42 Z2349 42)⟩⟩⟩,⟨⟨⟨Z300,(R u127 (R u79 Z2437 79) 127),(R (R (R (R Z6747 u58 58) u68 68) u74 74) u122 122),Z300⟩,⟨(R u49 (R u1 Z830 1) 49),(R u63 Z3127 63),(R (R (R Z7596 u58 58) u98 98) u122 122),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1427,Z3589,Z1427,Z1427⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z5080 u86 86),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R u15 Z518 15),(R u49 Z2598 49),(R Z6921 u70 70),(R u15 Z518 15)⟩,⟨Z1080,(R u63 Z3237 63),Z1080,Z1080⟩,⟨(R u26 Z1501 26),Z3686,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u42 Z2087 42),(R (R Z5205 u84 84) u86 86),(R u42 Z2087 42),(R u42 Z2087 42)⟩⟩,⟨⟨(R u15 Z630 15),(R u127 Z2852 127),(R Z6985 u70 70),(R u15 Z630 15)⟩,⟨(R Z1180 u88 88),(R u63 Z3272 63),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z1547 u86 86) u90 90),Z3813,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u42 Z2258 42),(R Z5352 u86 86),(R u42 Z2258 42),(R u42 Z2258 42)⟩⟩,⟨⟨(R u79 Z757 79),(R u63 Z3025 63),(R (R (R Z7319 u58 58) u88 88) u122 122),(R u79 Z757 79)⟩,⟨Z1235,Z3452,Z1235,Z1235⟩,⟨(R (R Z1654 u88 88) u128 128),Z3885,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u42 Z2360 42),(R (R (R Z6027 u58 58) u68 68) u122 122),(R u42 Z2360 42),(R u42 Z2360 42)⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z2454,(R (R (R (R Z6805 u58 58) u68 68) u88 88) u122 122),(R u79 Z346 79)⟩,⟨(R (R (R Z969 u67 67) u81 81) u115 115),(R u127 Z3154 127),(R (R (R Z7642 u28 28) u58 58) u122 122),(R (R (R Z969 u67 67) u81 81) u115 115)⟩,⟨Z1447,Z3615,Z1447,Z1447⟩,⟨Z2030,(R Z5085 u86 86),Z2030,Z2030⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z2670 u36 36) u50 50),(R (R Z6934 u28 28) u70 70),(R u15 Z531 15)⟩,⟨Z1091,(R u127 Z3254 127),Z1091,Z1091⟩,⟨(R u26 Z1507 26),Z3724,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2212,(R Z5219 u84 84),Z2212,Z2212⟩⟩,⟨⟨Z694,Z2866,(R (R (R Z6999 u70 70) u98 98) u118 118),Z694⟩,⟨(R u8 Z1188 8),Z3352,(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3854,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2277 100),(R Z5393 u86 86),(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R u15 (R u8 Z763 8) 15),(R u127 Z3063 127),(R (R (R Z7410 u58 58) u88 88) u122 122),(R u15 (R u8 Z763 8) 15)⟩,⟨(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121),Z3463,(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121),(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4921 u84 84) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2376 102),(R (R Z6390 u88 88) u116 116),(R u102 Z2376 102),(R u102 Z2376 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10424 ok10424)
