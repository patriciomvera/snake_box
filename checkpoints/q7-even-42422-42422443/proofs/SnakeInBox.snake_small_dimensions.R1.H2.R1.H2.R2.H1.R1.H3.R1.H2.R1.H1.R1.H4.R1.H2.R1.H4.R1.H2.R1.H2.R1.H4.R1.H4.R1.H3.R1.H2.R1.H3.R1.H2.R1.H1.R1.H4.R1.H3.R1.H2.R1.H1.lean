import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s30428 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 8560181064089500958776) (lf 90117)) (node (lf 162734700691464) (lf 138553095848026) (lf 162734700691464) (lf 162734700691464)) (node (lf 12322920488879339945998) (lf 945830694914506760) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129722662957) (lf 801715504489578504) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11476770955) (lf 3195235) (lf 11476770955) (lf 11476770955)) (node (lf 4094074901) (lf 1135002771930857516) (lf 4094074901) (lf 4094074901)) (node (lf 119311441748119) (lf 990873288258060308) (lf 119311441748119) (lf 119311441748119)) (node (lf 1126035163082014898) (lf 801717703512834060) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14161436819) (lf 131951059927056) (lf 14161436819) (lf 14161436819)) (node (lf 33539064438813) (lf 7600923348458071916596) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555767837) (lf 1004423675531460664) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 7231952420594004721684) (lf 16846315707) (lf 16846315707))) (node (node (lf 990879889489084556) (lf 123156980039726) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486430125394151096454) (lf 1117002666804412488) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 827461) (lf 1004423677276291154) (lf 827461) (lf 827461)) (node (lf 17248952545) (lf 8707908129171172032550) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3293509) (lf 1044942872669356092) (lf 1089541)) (node (lf 59926403964941) (lf 1116978477548273692) (lf 59926403964941) (lf 59926403964941)) (node (lf 1974497) (lf 860288693293219852) (lf 1974497) (lf 1974497)) (node (lf 7584211051) (lf 909801896486076424) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537279629) (lf 3506545) (lf 10537279629) (lf 10537279629)) (node (lf 135802102669479) (lf 927847081589604396) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 122606687060006) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 990868890009960460) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 9297996761853464100880) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532543) (lf 1008905279020630068) (lf 532543) (lf 532543)) (node (lf 16980353181) (lf 127550328660028) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180253) (lf 7305793440084505690132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1826977) (lf 109963377180726) (lf 1826977) (lf 1826977)) (node (lf 13490512069) (lf 1117005965339295822) (lf 13490512069) (lf 13490512069)) (node (lf 15638257831) (lf 1044957723861254236) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 8560172049193664806954) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3342667) (lf 8117459212916736180292) (lf 1105927)) (node (lf 8781505959233624260750) (lf 8264979100320919928860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970752647314) (lf 1004421473555382284) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926084186217) (lf 8117513223126915891208) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 18143082815497) (lf 3391869) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023605) (lf 119852807913516) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354006221000) (lf 882810541734133802) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658034793) (lf 8707908114877520871436) (lf 8658034793) (lf 8658034793))) (node (node (lf 6107389979) (lf 9298275985030361579536) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231119008) (lf 9150449853951027707962) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12987084341976450695200) (lf 1044942878508122180) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 7969939277134040809492) (lf 2105595) (lf 2105595))) (node (node (lf 6509830161) (lf 113262583201856) (lf 6509830161) (lf 6509830161)) (node (lf 15638012041) (lf 1117015860944044116) (lf 15638012041) (lf 15638012041)) (node (lf 7584161865) (lf 8117197971152999383048) (lf 7584161865) (lf 7584161865)) (node (lf 3490077) (lf 1062947375842558002) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1140924421) (lf 3391835) (lf 8707854102468317904964) (lf 1140924421)) (node (lf 100617462112403) (lf 927827290783072284) (lf 100617462112403) (lf 100617462112403)) (node (lf 5973385237) (lf 105013293056020) (lf 5973385237) (lf 5973385237)) (node (lf 17248952553) (lf 7969660049559096819724) (lf 17248952553) (lf 17248952553))) (node (node (lf 1204243) (lf 107214463991860) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 9297969756748374245422) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 1004421476105519154) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315055288) (lf 7453250299084138692628) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51129237020685) (lf 11677319212) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 9298086860234290741312) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 1062958370959122502) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 828753594928267302) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691372583) (lf 123159127523406) (lf 3691372583) (lf 3691372583)) (node (lf 1941707) (lf 122605479125012) (lf 1941707) (lf 1941707)) (node (lf 7315742795) (lf 6789149491433807593480) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 8707854092572713254962) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 90119) (lf 3326269) (lf 8117513249515194957880) (lf 90119)) (node (lf 90068884478223274941366282) (lf 136355548954736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714383) (lf 1044909887320743944) (lf 16040714383) (lf 16040714383)) (node (lf 13429734148749317144620) (lf 8707664918298619166728) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 3342691) (lf 13624369291) (lf 13624369291)) (node (lf 12416622741) (lf 98961684070444) (lf 12416622741) (lf 12416622741)) (node (lf 118211661586583) (lf 1044957719029415956) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599285) (lf 8560090967907697573900) (lf 8389599285) (lf 8389599285))) (node (node (lf 10182836931262867980292) (lf 702640712344371216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738221977629) (lf 9298023803242437673012) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839366271999406669852) (lf 107758515421244) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9298289549712696230074) (lf 7969822183543728963604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 102266661453876) (lf 270351) (lf 270351)) (node (lf 48933166964805) (lf 9150548940839411433544) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941733) (lf 1062964973599031378) (lf 1941733) (lf 1941733)) (node (lf 3162371) (lf 8707664936990316838954) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1044943972181000252) (lf 1409392645)) (node (lf 1433647) (lf 6862999529118679597084) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 122604942229516) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 1044909887320457224) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973575) (lf 3277173) (lf 1140973575) (lf 1140973575)) (node (lf 7010591510958326464662) (lf 1135012667535654956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 1004411579695415334) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130775) (lf 7453367388276404027404) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 8265042144118633463824) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 8855446060660679245876) (lf 1581247) (lf 1581247)) (node (lf 778331) (lf 129757338239036) (lf 778331) (lf 778331)) (node (lf 140754468946140) (lf 8117450179329202356244) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1826971) (lf 123157516910646) (lf 1826971) (lf 1826971)) (node (lf 15638012103) (lf 9298140911126400680014) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 1062977062656868447) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 8707836073776157229098) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 7969903274725300846660) (lf 4765048839)) (node (lf 12886327440) (lf 7379562406379015110684) (lf 12886327440) (lf 12886327440)) (node (lf 48933972369429) (lf 1044912086343999500) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657395039200723052) (lf 8560280116893024223240) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971768328) (lf 3359103) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 136901614297269) (lf 138546787287084) (lf 136901614297269) (lf 136901614297269)) (node (lf 51133398278219) (lf 972882534281707562) (lf 51133398278219) (lf 51133398278219)) (node (lf 8120901689) (lf 747678906030800916) (lf 8120901689) (lf 8120901689))) (node (node (lf 14698127515) (lf 100066027552796) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 981886979388637242) (lf 680003) (lf 680003)) (node (lf 17248821465) (lf 1062957271447494724) (lf 17248821465) (lf 17248821465)) (node (lf 2105535) (lf 8117540251321749930004) (lf 2105535) (lf 2105535))) (node (node (lf 15100813469) (lf 131954281152576) (lf 15100813469) (lf 15100813469)) (node (lf 58829979639883) (lf 8265123247394833252438) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915977) (lf 6272559592575707807752) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473695) (lf 7969876243231931924530) (lf 3473695) (lf 3473695)))) (node (node (node (lf 900799099506311300) (lf 3244381) (lf 8707854105766852788298) (lf 900799099506311300)) (node (lf 837769598330101906) (lf 1008892084881096732) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5704818709) (lf 882786897200971796) (lf 5704818709) (lf 5704818709)) (node (lf 974963) (lf 6272640659568023879692) (lf 974963) (lf 974963))) (node (node (lf 5570207763) (lf 85771570872336) (lf 5570207763) (lf 5570207763)) (node (lf 138001260044443) (lf 8265042160611307880494) (lf 138001260044443) (lf 138001260044443)) (node (lf 8191345281055680184474) (lf 105015708975160) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 8707628896098669903892) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 12885426220) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834057990151) (lf 8855446067257749012544) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876163) (lf 972888583004946506) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 882796790993616934) (lf 8658034785) (lf 8658034785))) (node (node (lf 100617059360903) (lf 14362001492) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832722061) (lf 630578720997998600) (lf 14832722061) (lf 14832722061)) (node (lf 7181262891) (lf 8117315064743311228936) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 972878680487854136) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 8707836081472738623544) (lf 1106053)) (node (lf 129205167055019) (lf 810733698323677212) (lf 129205167055019) (lf 129205167055019)) (node (lf 1974479) (lf 860268902083624972) (lf 1974479) (lf 1974479)) (node (lf 139104396091627) (lf 7453313342881852227592) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559947) (lf 3260781) (lf 15944059559947) (lf 15944059559947)) (node (lf 65424633258007) (lf 900819985864507436) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571222) (lf 1062972117538930708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936103172049240116) (lf 7453313345080875483148) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 83418980840616371454885892) (lf 79170474704912) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311901) (lf 8265042163909842763828) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305051) (lf 111057050353724) (lf 15101305051) (lf 15101305051)) (node (lf 8389615677) (lf 882786895388966932) (lf 8389615677) (lf 8389615677))) (node (node (lf 188431) (lf 12080283700) (lf 188431) (lf 188431)) (node (lf 48933166964745) (lf 9150593976835685220424) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 990910671653404760) (lf 7047274567) (lf 7047274567)) (node (lf 3252619) (lf 8560118005998136262698) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 990910671452045372) (lf 10000343173)) (node (lf 11142328850567594852366) (lf 810733700471226396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222141603906) (lf 891789698409218060) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943823) (lf 7748515291257270468616) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 3277175) (lf 11745239183) (lf 11745239183)) (node (lf 9076653868811560468630) (lf 1008916274136809516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987498056) (lf 990883183862710310) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577781975) (lf 8560172032700990390284) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 981863889644453904) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 9297996782744185028662) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 1004413780731969604) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 8117459186528457113620) (lf 1056891) (lf 1056891))) (node (node (lf 1564815) (lf 109963645616186) (lf 1564815) (lf 1564815)) (node (lf 128106595147913) (lf 981902372551442516) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642343) (lf 6272523563778688778248) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 7969822200036403380274) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 7969939303522319876164) (lf 13355786375)) (node (lf 131954281660560) (lf 9150449837458353291292) (lf 131954281660560) (lf 131954281660560)) (node (lf 5704933445) (lf 860278798225293332) (lf 5704933445) (lf 5704933445)) (node (lf 16175194349) (lf 6272559594774731063308) (lf 16175194349) (lf 16175194349))) (node (node (lf 88520417976457) (lf 3506559) (lf 88520417976457) (lf 88520417976457)) (node (lf 1116998273120780468) (lf 1117012562409111596) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104575551798932480008470554) (lf 1062972119015325738) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775456441) (lf 7969741118750436147220) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698111115) (lf 113260167282716) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 9298167921729048674362) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 945864779774967878) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 8707854076080038838292) (lf 2056383) (lf 2056383))) (node (node (lf 319523) (lf 13422461000) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 9298167937122211463254) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9150666052579048063176) (lf 7231790284410349322248) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424553) (lf 8560181060790966075442) (lf 3424553) (lf 3424553)))) (node (node (node (lf 109960827576452) (lf 3375457) (lf 109960827576452) (lf 109960827576452)) (node (lf 1089973376620322962) (lf 8265123215508996046876) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48934106488855) (lf 909808494965243924) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896979) (lf 7969741114352389636108) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 102264245534736) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998013082) (lf 9150512897748741242926) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810525) (lf 1004410481391730744) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 7305712375291212873748) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230797) (lf 14362001452) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821732469624815622) (lf 927851480038883400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 1004423676739420234) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 1062940778772791334) (lf 8657838145) (lf 8657838145))) (node (node (lf 126455515504774) (lf 16643981396) (lf 126455515504774) (lf 126455515504774)) (node (lf 1941725) (lf 1004403881100640264) (lf 1941725) (lf 1941725)) (node (lf 16040943819) (lf 765686707470549000) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 7305793459875714990136) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 909834881834975292) (lf 1138823)) (node (lf 128655344099466) (lf 900805692213264412) (lf 128655344099466) (lf 128655344099466)) (node (lf 16175079631) (lf 747674510333100044) (lf 16175079631) (lf 16175079631)) (node (lf 16175177957) (lf 8560117987306438590472) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887652997286160605194) (lf 3375473) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 101717107957927) (lf 900822184887795756) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 1004400584578973734) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936103171109584948) (lf 8560117989505461846028) (lf 13724936103171109584948) (lf 13724936103171109584948))) (node (node (lf 810733704834072708) (lf 810727103401459728) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570745373) (lf 8043708256622689763380) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766813) (lf 118760074313788) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389500989) (lf 972858889278554132) (lf 8389500989) (lf 8389500989))) (node (node (lf 1319067) (lf 131953475846196) (lf 1319067) (lf 1319067)) (node (lf 57729259970569) (lf 9298276015816687157320) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 1062968272133914712) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 7305793452179133595690) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155205) (lf 3195211) (lf 1062970465587003452) (lf 1155205)) (node (lf 16040452267) (lf 7379517370382741323804) (lf 16040452267) (lf 16040452267)) (node (lf 133605092909203) (lf 945832893937762316) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040714415) (lf 8707745983091911983112) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 3473785) (lf 13892968591) (lf 13892968591)) (node (lf 4362543159) (lf 113255335444524) (lf 4362543159) (lf 4362543159)) (node (lf 136904298930377) (lf 1062954526560845862) (lf 136904298930377) (lf 136904298930377)) (node (lf 2039929) (lf 8560262104693537964044) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 9298140877041540218896) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 9298276005921082507318) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70925010313249) (lf 972885278027612228) (lf 70925010313249) (lf 70925010313249)) (node (lf 1007727) (lf 7969903248337021779988) (lf 1007727) (lf 1007727))) (node (node (lf 2214830097) (lf 131953878499386) (lf 2214830097) (lf 2214830097)) (node (lf 128107668906181) (lf 1135024762163740756) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274569) (lf 7231754255613330292744) (lf 7047274569) (lf 7047274569)) (node (lf 3326229) (lf 909824986230259762) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3178841) (lf 8117540277710028996676) (lf 13355901063)) (node (lf 92487031319406406334308386) (lf 8265042150715703230492) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6241853525) (lf 1004400583371014164) (lf 6241853525) (lf 6241853525)) (node (lf 16175177961) (lf 7231790286609372577804) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187981) (lf 688163) (lf 1187981) (lf 1187981)) (node (lf 1531963) (lf 1135030259721961516) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 1004410480989077554) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956054201) (lf 6567806583544469602324) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15944730714125) (lf 123155772080156) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940559313576148996) (lf 8265042170506912530496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 942187) (lf 990900776048754758) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 8560054953404329705510) (lf 1958111) (lf 1958111))) (node (node (lf 1867956) (lf 136352864600136) (lf 1867956) (lf 1867956)) (node (lf 14698504331) (lf 9150666047623862812768) (lf 14698504331) (lf 14698504331)) (node (lf 1117024664621465800) (lf 7969660047360073564168) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3309867) (lf 8707809056576439468082) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2885902347) (lf 3490145) (lf 2885902347) (lf 2885902347)) (node (lf 4094074931) (lf 9150666010240467468316) (lf 4094074931) (lf 4094074931)) (node (lf 103367511432038939215151126) (lf 1004418175557320724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 7231889365801174908940) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 9664364560) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 8043618184630142189620) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605909) (lf 1004418177973239864) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 8117369114535909539860) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572181645) (lf 16912449580) (lf 121506572181645) (lf 121506572181645)) (node (lf 118210990497927) (lf 963880277192114248) (lf 118210990497927) (lf 118210990497927)) (node (lf 860261) (lf 1062972121162809418) (lf 860261) (lf 860261)) (node (lf 17249050817) (lf 7969885243834116915238) (lf 17249050817) (lf 17249050817))) (node (node (lf 7046897703) (lf 131955757547606) (lf 7046897703) (lf 7046897703)) (node (lf 1062970471896088716) (lf 882780300131205128) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15772246187) (lf 8117333079141820743688) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 8117450199120411656248) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 8707755016679445807160) (lf 155653)) (node (lf 1400875) (lf 131956428636256) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 972882532000006152) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930605) (lf 7231925392399170682888) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 3228003) (lf 13624254603) (lf 13624254603)) (node (lf 12416622771) (lf 837768490630152236) (lf 12416622771) (lf 12416622771)) (node (lf 135804250415303) (lf 1004423673115541524) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389599347) (lf 7231925394598193938444) (lf 8389599347) (lf 8389599347))) (node (node (lf 1220629) (lf 136349106503696) (lf 1220629) (lf 1220629)) (node (lf 68723570860077) (lf 864790090139303988) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057693) (lf 1062954527768805432) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 7305739396888977145876) (lf 16846250203) (lf 16846250203))) (node (node (lf 990878240020267148) (lf 131953073193006) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486466154191170060422) (lf 1135017065582329928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 1044950575089516626) (lf 15906709733) (lf 15906709733)) (node (lf 17248952513) (lf 801734196187250730) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 872488965) (lf 3342661) (lf 1062957271447273532) (lf 872488965)) (node (lf 59927477723149) (lf 1134992876326191132) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843345) (lf 1004403881369075724) (lf 1843345) (lf 1843345)) (node (lf 7584211023) (lf 945830694041911304) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246853) (lf 3539313) (lf 10537246853) (lf 10537246853)) (node (lf 100617327796375) (lf 105558753935404) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 882810541465698342) (lf 66526426882121) (lf 66526426882121)) (node (lf 113038991888536552793096246) (lf 1044912086343712780) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 98966516703364) (lf 7379562399781945344016) (lf 98966516703364) (lf 98966516703364)) (node (lf 516155) (lf 1135006070466052148) (lf 516155) (lf 516155)) (node (lf 1135030266232520860) (lf 127556167467068) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653533) (lf 7453367392674450538516) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269911) (lf 113261912113206) (lf 1269911) (lf 1269911)) (node (lf 128106595147973) (lf 1135020364117213262) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1062970465587028060) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 8707746001783609655338) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 8560181070686570725444) (lf 2617319431)) (node (lf 12953444497) (lf 8855274910680699322396) (lf 12953444497) (lf 12953444497)) (node (lf 8929206034056095482002) (lf 990868890211549196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242088) (lf 8117540244724680163336) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224988445433233416) (lf 3416479) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120639541) (lf 123151745450028) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867454570696) (lf 882798991828877354) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8658034777) (lf 6272640663966070390804) (lf 8658034777) (lf 8658034777))) (node (node (lf 10537361555) (lf 10469343260) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 9298023806540972556346) (lf 565315) (lf 565315)) (node (lf 12987084341976450662432) (lf 1044942872669577284) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105591) (lf 8117513229723985657876) (lf 2105591) (lf 2105591))) (node (node (lf 6510092321) (lf 12885590080) (lf 6510092321) (lf 6510092321)) (node (lf 128107668906121) (lf 1135030259721961556) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121032777) (lf 8559919828922833928200) (lf 8121032777) (lf 8121032777)) (node (lf 3522845) (lf 7305793456577180106802) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4899086345) (lf 3473755) (lf 8707908145663846449220) (lf 4899086345)) (node (lf 133602945179827) (lf 7896134290838605381660) (lf 133602945179827) (lf 133602945179827)) (node (lf 6241820741) (lf 81370236289044) (lf 6241820741) (lf 6241820741)) (node (lf 1974505) (lf 8117234002149041668108) (lf 1974505) (lf 1974505))) (node (node (lf 1543675923) (lf 1135006070465789987) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 9297978763947629002798) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855771) (lf 1004423675128807474) (lf 138003407855771) (lf 138003407855771)) (node (lf 1121531562716496056) (lf 7969759133148945661972) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 51131384569877) (lf 12080021548) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834058006599) (lf 981890277923520576) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 1062972120894373958) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 7231952430489609371686) (lf 8658067553) (lf 8658067553))) (node (node (lf 56628540203047) (lf 131955220676686) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663117) (lf 122606687084582) (lf 1663117) (lf 1663117)) (node (lf 7315742763) (lf 747672308961034248) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 8707908135768241799218) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 8707809059874974351416) (lf 155659)) (node (lf 90068884532266470469812234) (lf 138554572243056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 1044957718224109576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314407980) (lf 828737102253850632) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3211625) (lf 13624500363) (lf 13624500363)) (node (lf 101167217918100) (lf 1135006070465789996) (lf 101167217918100) (lf 101167217918100)) (node (lf 135804116066455) (lf 1062930883168165908) (lf 135804116066455) (lf 135804116066455)) (node (lf 8120868917) (lf 8707664920497642422284) (lf 8120868917) (lf 8120868917))) (node (node (lf 10182981046450943836164) (lf 9297861653864642740240) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311925) (lf 7600959377255090946100) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441861148) (lf 122608700391484) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 8117396136133673811988) (lf 2072701) (lf 2072701))) (node (node (lf 778273) (lf 105565196386356) (lf 778273) (lf 778273)) (node (lf 57729259987013) (lf 8265123239698251857992) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876165) (lf 1062964968028889170) (lf 1876165) (lf 1876165)) (node (lf 3187075) (lf 828755793951522858) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 1062958370958917692) (lf 4630618117)) (node (lf 25841409253391) (lf 7084360458003596869660) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618231379) (lf 882810539720867852) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194347) (lf 1062924286098374664) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 3309941) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 927851479636181036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 1004413778718703654) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130743) (lf 7748515293456293724172) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 9150485859658302554128) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 9298167918430513791028) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 891820484734795844) (lf 778327) (lf 778327)) (node (lf 1153060609606910172) (lf 8560172037099036901396) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1237135) (lf 131953610063926) (lf 1237135) (lf 1237135)) (node (lf 13490512009) (lf 8855446074954330406990) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 1062977070374420584) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 8707854088174666743850) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 8117477227315245695044) (lf 9597689991)) (node (lf 16107700398) (lf 864776895999770652) (lf 16107700398) (lf 16107700398)) (node (lf 51132995625029) (lf 1044957718492545036) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657395039200723048) (lf 8707854069482969071624) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956877) (lf 3383707) (lf 9731956877) (lf 9731956877)) (node (lf 136902151184567) (lf 1008923970718318636) (lf 136902151184567) (lf 136902151184567)) (node (lf 67626206978123) (lf 1004421475568648234) (lf 67626206978123) (lf 67626206978123)) (node (lf 66527500640313) (lf 7231871355800711905300) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627475) (lf 102265050841116) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 1008908577555513402) (lf 1614019) (lf 1614019)) (node (lf 15101272225) (lf 1062972120760156228) (lf 15101272225) (lf 15101272225)) (node (lf 2056439) (lf 8560262109091584475156) (lf 2056439) (lf 2056439))) (node (node (lf 12953329809) (lf 136352327729216) (lf 12953329809) (lf 12953329809)) (node (lf 58829174300683) (lf 9150566962934502342742) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905372803301) (lf 6567707497755597504520) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 8117450195821876772914) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900799099506311300) (lf 3277149) (lf 8707836095766389784658) (lf 900799099506311300)) (node (lf 1089973376620331187) (lf 1080949679992766492) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1761367) (lf 1004410478975811604) (lf 1761367) (lf 1761367)) (node (lf 1007731) (lf 6789149493632830849036) (lf 1007731) (lf 1007731))) (node (node (lf 3422740499) (lf 9664036880) (lf 3422740499) (lf 3422740499)) (node (lf 855786745484361882) (lf 8855337970971087274030) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224371956933029675162) (lf 122607895019576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615731) (lf 6789203541226405904404) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280076) (lf 13422362668) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768226848834) (lf 9298167925027583557696) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925351) (lf 972888576562495562) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 972868784883204134) (lf 8658034753) (lf 8658034753))) (node (node (lf 127005875364007) (lf 14630469716) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810629) (lf 666607518017028104) (lf 1810629) (lf 1810629)) (node (lf 16040960235) (lf 8707610875103090622472) (lf 16040960235) (lf 16040960235)) (node (lf 3522863) (lf 990893079265771576) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 8707854095871248138296) (lf 1138821)) (node (lf 102266259726474) (lf 819740897712635932) (lf 102266259726474) (lf 102266259726474)) (node (lf 1695889) (lf 666609717040283660) (lf 1695889) (lf 1695889)) (node (lf 16175177963) (lf 7748461248061741924360) (lf 16175177963) (lf 16175177963))) (node (node (lf 24740957921293) (lf 3309933) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407855654) (lf 1080963973643681836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 860280998456541222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936103172049109044) (lf 7748461250260765179916) (lf 13724936103172049109044) (lf 13724936103172049109044))) (node (node (lf 10182981059645553156100) (lf 1008885487811002384) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 33538661785629) (lf 8855337974269622157364) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218715) (lf 122609103093820) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067565) (lf 891794094777925652) (lf 8658067565) (lf 8658067565))) (node (node (lf 778263) (lf 117659824472116) (lf 778263) (lf 778263)) (node (lf 57729259986953) (lf 9298167929425630068808) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 1004423677678944344) (lf 7047274535) (lf 7047274535)) (node (lf 3260675) (lf 8707691958588081111082) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122437) (lf 3490121) (lf 1044953867785797692) (lf 1122437)) (node (lf 11142328850567594819598) (lf 8264952078723155656732) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438002440724053245970) (lf 1004411577950584844) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943791) (lf 7969876220142187741192) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 3375481) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 1080973869248479276) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 1004423674323501094) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781943) (lf 8707745985290935238668) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 1116971880478834704) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601592) (lf 900819986669961270) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827031) (lf 945863686705791044) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 8560181044298291658772) (lf 1056879) (lf 1056879))) (node (node (lf 1826959) (lf 113262180548666) (lf 1826959) (lf 1826959)) (node (lf 14564270277) (lf 1008923970718318676) (lf 14564270277) (lf 14564270277)) (node (lf 7584161895) (lf 6567671468958578475016) (lf 7584161895) (lf 7584161895)) (node (lf 3178773) (lf 8707691962986127622194) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 8117513256112264724548) (lf 11208351879)) (node (lf 16107700368) (lf 9298023790048298139676) (lf 16107700368) (lf 16107700368)) (node (lf 46734814781461) (lf 1004393986301149204) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194345) (lf 6567707499954620760076) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 3539327) (lf 9731940489) (lf 9731940489)) (node (lf 136351858475188) (lf 1135026961187029036) (lf 136351858475188) (lf 136351858475188)) (node (lf 104576584825608357357961242) (lf 97860763222066) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775325369) (lf 8117315071340380995604) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698373275) (lf 10469670940) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 9298239979323086733370) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 1004418178912763974) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 8707908119275567382548) (lf 2023663) (lf 2023663))) (node (node (lf 352291) (lf 117661166649416) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 9150593986731289870426) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117024664621465828) (lf 7305577260705321746440) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522857) (lf 8707755013380910923826) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 9298140883638609985564) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1004413777510744084) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986896947) (lf 8560036924712169029644) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403094675) (lf 105562780467216) (lf 10403094675) (lf 10403094675)) (node (lf 35738222026805) (lf 9297978767246163886132) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555817045) (lf 1004411580903374904) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255332443) (lf 7453286327881157722132) (lf 8255332443) (lf 8255332443))) (node (node (lf 88521223348365) (lf 15033172012) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 8265069196502723313736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1089999768121016514) (lf 1044946171204460618) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249050873) (lf 7748515307749944885286) (lf 17249050873) (lf 17249050873))) (node (node (lf 126456052375686) (lf 16912449620) (lf 126456052375686) (lf 126456052375686)) (node (lf 1810573) (lf 74773166522376) (lf 1810573) (lf 1810573)) (node (lf 16040943787) (lf 7231889363602151653384) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 7453367412465659838520) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 945863679390810172) (lf 1204359)) (node (lf 1053944579064422538) (lf 85767544471580) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1843401) (lf 1004393985764278284) (lf 1843401) (lf 1843401)) (node (lf 16980517101) (lf 8707691939896383438856) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887652997285959254020) (lf 3441009) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107957911) (lf 1116994970222805036) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603593) (lf 860288695038050342) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 8707691942095406694412) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 9297969740255699828752) (lf 85771907383428) (lf 85771907383428)) (node (lf 95507501207548606221221916) (lf 8265069185507607035956) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16980386013) (lf 118753631862844) (lf 16980386013) (lf 16980386013)) (node (lf 8389369917) (lf 990873288056471572) (lf 8389369917) (lf 8389369917))) (node (node (lf 1319063) (lf 136351522422836) (lf 1319063) (lf 1319063)) (node (lf 57730333745161) (lf 963883575726997582) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 1062968266563772504) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 7453367404769078444074) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1220741) (lf 3244363) (lf 1062977062656868412) (lf 1220741)) (node (lf 11745419407) (lf 7084387479601361141788) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954113218) (lf 1004418175020449804) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8855513644349823500462) (lf 7969885227341442498568) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 3539321) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524816023607) (lf 1008919572671741996) (lf 66524816023607) (lf 66524816023607)) (node (lf 1117015867454570696) (lf 1062972118746890278) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147497) (lf 8707836057283482812428) (lf 8121147497) (lf 8121147497))) (node (node (lf 6107144219) (lf 9150593946049359642640) (lf 6107144219) (lf 6107144219)) (node (lf 12953526433) (lf 7379562422871689527354) (lf 12953526433) (lf 12953526433)) (node (lf 12987084341976450695256) (lf 1004421477313478724) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 974959) (lf 8117477200926966628372) (lf 974959) (lf 974959))) (node (node (lf 4362346525) (lf 136351925076026) (lf 4362346525) (lf 4362346525)) (node (lf 119310502109321) (lf 1008926169741606996) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161893) (lf 7305541231908302716936) (lf 7584161893) (lf 7584161893)) (node (lf 3375389) (lf 972875381952970802) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3211609) (lf 8560262135479863541828) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 8855337961075482624028) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076821) (lf 860288693830090772) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175177961) (lf 7305577262904345001996) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715081) (lf 1597524) (lf 10805715081) (lf 10805715081)) (node (lf 33539064487979) (lf 1117024657037197356) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439131) (lf 1004411580500721714) (lf 121510733439131) (lf 121510733439131)) (node (lf 136904835801273) (lf 6789167512429386874900) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888187405) (lf 131951865233436) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115941660810297348) (lf 8855337980866691924032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876611) (lf 1004423676470984774) (lf 876611) (lf 876611)) (node (lf 1958079) (lf 8707628905994274553894) (lf 1958079) (lf 1958079))) (node (node (lf 1867908) (lf 138551887888456) (lf 1867908) (lf 1867908)) (node (lf 8634058124478159274122) (lf 9298240000213807661152) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621449416) (lf 8117233999950018412552) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326251) (lf 8560262125584258891826) (lf 3326251) (lf 3326251)))) (node (node (node (lf 5033517067) (lf 3514795) (lf 5033517067) (lf 5033517067)) (node (lf 3557187605) (lf 9298239962830412316700) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215052822) (lf 972882532805312532) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315731) (lf 7969759128750899150860) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 117657408552976) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504365) (lf 8264979113515059462196) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398294557) (lf 972882535221231672) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599003) (lf 8560090972305744085012) (lf 16980599003) (lf 16980599003))) (node (node (lf 720662262378037388) (lf 109962840309806) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023109831) (lf 981894675970031688) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258181) (lf 972892981051457618) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 8560262118987189125158) (lf 17249018097) (lf 17249018097))) (node (node (lf 7046750217) (lf 136353804124246) (lf 7046750217) (lf 7046750217)) (node (lf 1695823) (lf 1004411577682149384) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 8560054936911655288840) (lf 1941613) (lf 1941613)) (node (lf 3473719) (lf 8560172056890246201400) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 7969903268128231079992) (lf 286725)) (node (lf 32438747504683) (lf 136354475212896) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198023) (lf 990866691188293640) (lf 13893198023) (lf 13893198023)) (node (lf 13429788193594314408036) (lf 7305712368694143107080) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3260771) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 864790088797028396) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 1044940126843371540) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599333) (lf 7453286323483111211020) (lf 8389599333) (lf 8389599333))) (node (node (lf 29139004465171) (lf 138548129792016) (lf 29139004465171) (lf 29139004465171)) (node (lf 68723570860061) (lf 8265006135112823734324) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 1062972119954849848) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 7453313349478921994260) (lf 16846250171) (lf 16846250171))) (node (node (lf 990879889489035404) (lf 136351119769646) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486466157489704943750) (lf 8043744296414825070664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241477) (lf 1044950569250971730) (lf 15638241477) (lf 15638241477)) (node (lf 17248821441) (lf 7231925411090868355114) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 909835981346619452) (lf 1409359877)) (node (lf 1351139265865949226) (lf 6862972507520915324956) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1974417) (lf 105012756185100) (lf 1974417) (lf 1974417)) (node (lf 7584210991) (lf 972852292208787464) (lf 7584210991) (lf 7584210991))) (node (node (lf 702640716170477700) (lf 3178869) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968418983) (lf 1008911876090232876) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287332425) (lf 882796792805621798) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130803) (lf 1062926485121630220) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 8265006115321614434320) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 8265123228703135580212) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 129755190755388) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910172) (lf 7748515297854340235284) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269903) (lf 12214501430) (lf 1269903) (lf 1269903)) (node (lf 110514274869385) (lf 8265105228598277226574) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 1062972122370768988) (lf 16040911015) (lf 16040911015)) (node (lf 3260685) (lf 8560181056392919564330) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764803079) (lf 3440975) (lf 8707755023276515573828) (lf 4764803079)) (node (lf 16174817455) (lf 9150422815860589019164) (lf 16174817455) (lf 16174817455)) (node (lf 48933972369477) (lf 1004423672578670604) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161132323242088) (lf 8560262102494514708488) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971784716) (lf 3473789) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8120705081) (lf 131948912214060) (lf 8120705081) (lf 8120705081)) (node (lf 136354476007624) (lf 1004410480452206634) (lf 136354476007624) (lf 136354476007624)) (node (lf 8121032793) (lf 6567788569145960087572) (lf 8121032793) (lf 8121032793))) (node (node (lf 10537361547) (lf 95667980976156) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 900822185693216826) (lf 581699) (lf 581699)) (node (lf 15101305049) (lf 1044957722250641476) (lf 15101305049) (lf 15101305049)) (node (lf 2105583) (lf 8560235087493820203028) (lf 2105583) (lf 2105583))) (node (node (lf 10805813393) (lf 117660629778496) (lf 10805813393) (lf 10805813393)) (node (lf 8560262138234951729288) (lf 1117024657037197396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820872) (lf 8707493781512778776584) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359007) (lf 7453367409167124955186) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205138888510980100) (lf 3490139) (lf 8560262136579375169606) (lf 9740205138888510980100)) (node (lf 102816485367955) (lf 9298086840443081441308) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995510293) (lf 122605479100436) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105585) (lf 8559955859918876213260) (lf 2105585) (lf 2105585))) (node (node (lf 1812111379) (lf 1135006070465912884) (lf 1812111379) (lf 1812111379)) (node (lf 138001260109995) (lf 9298023799943902789678) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407790235) (lf 1044957721042681906) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302006923448) (lf 8117333085738890510356) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51131384569869) (lf 12214255660) (lf 51131384569869) (lf 51131384569869)) (node (lf 56630151028807) (lf 8265123235300205346880) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925349) (lf 945866978798223434) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 7969822193439333613606) (lf 8658067521) (lf 8658067521))) (node (node (lf 56628003266567) (lf 136353267253326) (lf 56628003266567) (lf 56628003266567)) (node (lf 14832722117) (lf 122609640030271) (lf 14832722117) (lf 14832722117)) (node (lf 7449960523) (lf 7231871349203642138632) (lf 7449960523) (lf 7449960523)) (node (lf 3440943) (lf 882806686598266936) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 8117540271112959230008) (lf 286739)) (node (lf 90068884532267569981440010) (lf 138555109113976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695945) (lf 1062924286098661384) (lf 1695945) (lf 1695945)) (node (lf 13429788191944845590572) (lf 7231952413996934955016) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 837769590141796396) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1062954525352886292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389304373) (lf 828739301277106188) (lf 8389304373) (lf 8389304373))) (node (node (lf 10182981059645553156114) (lf 900799095143497744) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 35738221912093) (lf 900818887158333492) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492372788973043740) (lf 108858027065404) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615725) (lf 8560117993903508357140) (lf 8389615725) (lf 8389615725))) (node (node (lf 221207) (lf 109963242962996) (lf 221207) (lf 221207)) (node (lf 40136939708425) (lf 9150566955237920948296) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1062972121699680338) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 7231952432688632627242) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 1044946171204288572) (lf 4630683653)) (node (lf 11142112669538808283150) (lf 7379508363183486566428) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026216531) (lf 882782499154460684) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194319) (lf 7305793433487435923464) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3342709) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 109956800512044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103972048137830297584173128) (lf 1004418176765280294) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16577880279) (lf 7969876222341210996748) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 8265069165716397735952) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 9298239976024551850036) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 1004411581708681284) (lf 778319) (lf 778319)) (node (lf 139105000063196) (lf 8707745989688981749780) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1564823) (lf 136351656640566) (lf 1564823) (lf 1564823)) (node (lf 128107668906183) (lf 9150593980134220103758) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266164902) (lf 5460866824533992112136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 8707908131370195288106) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3227987) (lf 8560199085085080240196) (lf 10134560903)) (node (lf 16107552912) (lf 8265006121918684200988) (lf 16107552912) (lf 16107552912)) (node (lf 6241820755) (lf 1062954524816015372) (lf 6241820755) (lf 6241820755)) (node (lf 1657395039200706664) (lf 8707908112678497615880) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956873) (lf 3441023) (lf 9731956873) (lf 9731956873)) (node (lf 136902151184565) (lf 1135024762163740716) (lf 136902151184565) (lf 136902151184565)) (node (lf 67626072694859) (lf 1004423674591936554) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445145505848) (lf 7453232284685629177876) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111123) (lf 105563585773596) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 8265123232001670463546) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191840) (lf 909835982755938374) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056431) (lf 8707836061681529323540) (lf 2056431) (lf 2056431))) (node (node (lf 15101075617) (lf 138551351017536) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519692063694914) (lf 9298140915524447191126) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136904835899593) (lf 6789068426640514777096) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522847) (lf 8560172053591711318066) (lf 3522847) (lf 3522847)))) (node (node (node (lf 109960357789828) (lf 3293533) (lf 8707908156658962727000) (lf 109960357789828)) (node (lf 1089971177462849682) (lf 1116978477548601372) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48934106587207) (lf 891794096455729172) (lf 48934106587207) (lf 48934106587207)) (node (lf 942163) (lf 747674507984289804) (lf 942163) (lf 942163))) (node (node (lf 3422773267) (lf 98965710602256) (lf 3422773267) (lf 3422773267)) (node (lf 1126004372998078634) (lf 9150485876150976970798) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956933029609626) (lf 882810542673657912) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615723) (lf 801722101559345172) (lf 8389615723) (lf 8389615723))) (node (node (lf 86322065875085) (lf 13825065004) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 9150666030031676768320) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990887) (lf 1004421477716131914) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 990883183661121574) (lf 8657969249) (lf 8657969249))) (node (node (lf 100067236438150) (lf 15033172052) (lf 100067236438150) (lf 100067236438150)) (node (lf 1941701) (lf 1004384089891045384) (lf 1941701) (lf 1941701)) (node (lf 16846266603) (lf 6567806576947399835656) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 1044936275599523896) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 8707908139066776682552) (lf 1204357)) (node (lf 128655344124075) (lf 837755296490553372) (lf 128655344124075) (lf 128655344124075)) (node (lf 16174932169) (lf 1004384090159480844) (lf 16174932169) (lf 16174932169)) (node (lf 16980484331) (lf 7969822176946659196936) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887580933094851559428) (lf 3342701) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407855638) (lf 1135007169977434156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1004396186532397094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724918085474065219636) (lf 7969822179145682452492) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 99516339626131) (lf 1116971880478507024) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570810925) (lf 9298059832039456702516) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353243) (lf 115455096930364) (lf 16980353243) (lf 16980353243)) (node (lf 8658067517) (lf 909808493555843092) (lf 8658067517) (lf 8658067517))) (node (node (lf 778255) (lf 119858847760436) (lf 778255) (lf 778255)) (node (lf 57730333745221) (lf 9150666034429723279432) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 1044953873624399960) (lf 7449927719) (lf 7449927719)) (node (lf 3285391) (lf 972870983906459690) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3539273) (lf 1062968266563715132) (lf 13221568645)) (node (lf 11745452199) (lf 9297969746852769595420) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020455122562727954) (lf 909804096918732812) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911055) (lf 8117450172732132589576) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 3424633) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558581) (lf 1117002666804314156) (lf 35737953558581) (lf 35737953558581)) (node (lf 136904298930391) (lf 1044940128051331110) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577650871) (lf 8560181039900245147660) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 1134986279256752144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96718788228421268288241696) (lf 8265042165009354391606) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827023) (lf 945863680263340100) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 8707754996888236507156) (lf 1056863) (lf 1056863))) (node (node (lf 8191210140627507527822) (lf 12482936890) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638012101) (lf 1080981565829988436) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755017) (lf 6789032397843495747592) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277077) (lf 882803388063383602) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 8560235113882099269700) (lf 13355835527)) (node (lf 1466419) (lf 900805693018800156) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 860280997248581652) (lf 5704933397) (lf 5704933397)) (node (lf 16175194345) (lf 6789068428839538032652) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 360483) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 1080987063388209196) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357895706) (lf 97862910705714) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185305) (lf 8560036929110215540756) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8043618171440365453450) (lf 117658213859356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565910847266882) (lf 9298276008120105762874) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 876647) (lf 972886383981690950) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 6789167522324991524902) (lf 2023647) (lf 2023647))) (node (node (lf 417827) (lf 123158724870216) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 9298167939321234718810) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110461640) (lf 7453151213295266594824) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162411) (lf 8117477217419641045042) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2885787659) (lf 3440993) (lf 2885787659) (lf 2885787659)) (node (lf 3825639475) (lf 9150593952646429409308) (lf 3825639475) (lf 3825639475)) (node (lf 103367511432038939215151174) (lf 945860935041040404) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7718199347) (lf 8707610877302113878028) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 109960827043856) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026797) (lf 7084387492795500675124) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057755) (lf 1004413779926663224) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 7748434233061047418900) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682645) (lf 16107044908) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393167559) (lf 8855365006862502707272) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876069) (lf 1044957722653294666) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 7969876236634862157862) (lf 17249050865) (lf 17249050865))) (node (node (lf 1035927981531652230) (lf 119861129461846) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1941645) (lf 122604673794056) (lf 1941645) (lf 1941645)) (node (lf 16846250187) (lf 7305676339897124077576) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 7748515317645549535288) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 972885277557686332) (lf 1204363)) (node (lf 33538124898317) (lf 981870486713892892) (lf 33538124898317) (lf 33538124898317)) (node (lf 1974473) (lf 765688908842614796) (lf 1974473) (lf 1974473)) (node (lf 16980484325) (lf 882780298319200264) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652997286160605188) (lf 3457393) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 135802102669491) (lf 1135009369000722476) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882133) (lf 1004403883113906214) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 882782497342455820) (lf 8121147479) (lf 8121147479))) (node (node (lf 98966516703378) (lf 8264961079325340647440) (lf 98966516703378) (lf 98966516703378)) (node (lf 95509714830349899919687724) (lf 9298086853637220974644) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15101304989) (lf 120952655151164) (lf 15101304989) (lf 15101304989)) (node (lf 68726792364093) (lf 1044916484390223892) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319055) (lf 138550545711156) (lf 1319055) (lf 1319055)) (node (lf 12101532535098123534344) (lf 981897974504915022) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16577798375) (lf 1062972122102333528) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 7969876238833885413418) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3260747) (lf 7453376426261984362564) (lf 13221666949)) (node (lf 16040452263) (lf 7379535384781250838556) (lf 16040452263) (lf 16040452263)) (node (lf 981902380672499858) (lf 972882532268441612) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974385) (lf 8560181037701221892104) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 1117005965339246636) (lf 8120639543) (lf 8120639543)) (node (lf 123159866687688) (lf 1004403883382341674) (lf 123159866687688) (lf 123159866687688)) (node (lf 8121147481) (lf 8560280119092047478796) (lf 8121147481) (lf 8121147481))) (node (node (lf 3959644179) (lf 9298167898639304491024) (lf 3959644179) (lf 3959644179)) (node (lf 17248559289) (lf 864793388674187322) (lf 17248559289) (lf 17248559289)) (node (lf 12986944728738600517664) (lf 990899676537126980) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 909407) (lf 8560199058696801173524) (lf 909407) (lf 909407))) (node (node (lf 6509830173) (lf 138550948364346) (lf 6509830173) (lf 6509830173)) (node (lf 15638143177) (lf 1117012562409111636) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642313) (lf 7748263089678137262088) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 990889780730888242) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3277145) (lf 8707836088069808390212) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 9150485866255372320796) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973385285) (lf 1004403881905946644) (lf 5973385285) (lf 5973385285)) (node (lf 1974509) (lf 7453151215494289850380) (lf 1974509) (lf 1974509))) (node (node (lf 1187977) (lf 138546786959395) (lf 1187977) (lf 1187977)) (node (lf 32439015923739) (lf 1135039055815114796) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139035) (lf 1004418177570586674) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410315186392) (lf 765693304540315668) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 51129505521677) (lf 136349911810076) (lf 51129505521677) (lf 51129505521677)) (node (lf 11953940565910645915652) (lf 9150485886046581620800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 876579) (lf 1044943972181205062) (lf 876579) (lf 876579)) (node (lf 9445859000902036996286) (lf 801731997163995174) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15302295684) (lf 13825114190) (lf 15302295684) (lf 15302295684)) (node (lf 1663173) (lf 9298276029010826690656) (lf 1663173) (lf 1663173)) (node (lf 1925227) (lf 8559955857719852957704) (lf 1925227) (lf 1925227)) (node (lf 3391789) (lf 8707836078174203740210) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597722763) (lf 3539297) (lf 9597722763) (lf 9597722763)) (node (lf 4094107701) (lf 9298275991627431346204) (lf 4094107701) (lf 4094107701)) (node (lf 119311441748167) (lf 972858889748545556) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315699) (lf 8560054939110678544396) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 119856431841296) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504349) (lf 9297996781644673400884) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605853) (lf 1004421476508172344) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 8707664924895688933396) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117288054694580748428) (lf 113261375242286) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489772093634) (lf 1008916274136907848) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 893029) (lf 1004421478253002834) (lf 893029) (lf 893029)) (node (lf 17249018081) (lf 8707836071577133973542) (lf 17249018081) (lf 17249018081))) (node (node (lf 7046897673) (lf 123159932829786) (lf 7046897673) (lf 7046897673)) (node (lf 61028197556295) (lf 909801897895477256) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722712109) (lf 8707628889501600137224) (lf 62129722712109) (lf 62129722712109)) (node (lf 3506487) (lf 8707746009480191049784) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 7969939296925250109496) (lf 548869)) (node (lf 58827831894059) (lf 138553498501216) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 1004423672310235144) (lf 16040714439) (lf 16040714439)) (node (lf 110016824881924623630630956) (lf 8560090965708674318344) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 3309923) (lf 11476885643) (lf 11476885643)) (node (lf 12148170901) (lf 900818886352863276) (lf 12148170901) (lf 12148170901)) (node (lf 135804116164807) (lf 1044916484390510612) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389599317) (lf 8117369110137863028748) (lf 8389599317) (lf 8389599317))) (node (node (lf 46732801187861) (lf 6862891436130552741904) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738221977645) (lf 8855301945472603127860) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492374438441861204) (lf 107764957872188) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846119099) (lf 7748461254658811691028) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 100067638165556) (lf 270359) (lf 270359)) (node (lf 1646665) (lf 8265105225299742343240) (lf 1646665) (lf 1646665)) (node (lf 1908965) (lf 1044957723190165586) (lf 1908965) (lf 1908965)) (node (lf 9482761497348356702400) (lf 7748434245155675324458) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 972886377069330492) (lf 4630585349)) (node (lf 1351139265865949196) (lf 7379481341585722294300) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1080987069697294480) (lf 76972189777932) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7449960527) (lf 990866690986704904) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140973579) (lf 3228021) (lf 1140973579) (lf 1140973579)) (node (lf 135801968320663) (lf 1116998268757737516) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769429) (lf 1004410480183771174) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 7305793435686459179020) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659603) (lf 900799095949033488) (lf 5838659603) (lf 5838659603)) (node (lf 516143) (lf 9298140896832749518900) (lf 516143) (lf 516143)) (node (lf 794719) (lf 129749620613180) (lf 794719) (lf 794719)) (node (lf 140754468946156) (lf 7969876226739257507860) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1564827) (lf 117659958689846) (lf 1564827) (lf 1564827)) (node (lf 14564270279) (lf 8265123242996786741326) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 1062977068226936936) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 8560262121186212380714) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3457359) (lf 7748542345840383574084) (lf 4764917767)) (node (lf 16174817425) (lf 9297996768450533867548) (lf 16174817425) (lf 16174817425)) (node (lf 5973385299) (lf 1044940126306500620) (lf 5973385299) (lf 5973385299)) (node (lf 1657386792662171752) (lf 8707836055084459556872) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971784712) (lf 3539325) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 106115288719541) (lf 136347495596076) (lf 106115288719541) (lf 106115288719541)) (node (lf 1794139) (lf 1004418177033715754) (lf 1794139) (lf 1794139)) (node (lf 8121032761) (lf 6789149498030877360148) (lf 8121032761) (lf 8121032761))) (node (node (lf 12550643867) (lf 98966515908636) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 9298059835337991585850) (lf 614467) (lf 614467)) (node (lf 123709890961569) (lf 1062957277017636932) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105567) (lf 8707809040083765051412) (lf 2105567) (lf 2105567))) (node (node (lf 12953329821) (lf 123158187999296) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 1135043453861691476) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 6124985639985762959368) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408159) (lf 7748515314347014651954) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79174032212100) (lf 3178845) (lf 8707908146763358076998) (lf 79174032212100)) (node (lf 133603213615283) (lf 981870486714220572) (lf 133603213615283) (lf 133603213615283)) (node (lf 6241820693) (lf 882810540257738772) (lf 6241820693) (lf 6241820693)) (node (lf 1990771) (lf 8707529812508821061644) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 136347495596067) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109979) (lf 7600959373956556062766) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675210) (lf 1062972119552196658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058409375531192) (lf 8560054943508725055508) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 85837127537679366701088780) (lf 12482723884) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687948871) (lf 9298140903429819285568) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990885) (lf 1004418179181199434) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 8707691956389057855526) (lf 8658034801) (lf 8658034801))) (node (node (lf 56628540137479) (lf 138552290541646) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906611403) (lf 118760074371160) (lf 15906611403) (lf 15906611403)) (node (lf 8255266891) (lf 7969741112153366380552) (lf 8255266891) (lf 8255266891)) (node (lf 3457327) (lf 945857082320977976) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 8560262128882793775160) (lf 77978150488493595035746308)) (node (lf 102816082649227) (lf 783712100156801052) (lf 102816082649227) (lf 102816082649227)) (node (lf 1843407) (lf 1062972116733624328) (lf 1843407) (lf 1843407)) (node (lf 13429788193594314358828) (lf 7305739390291907379208) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 864791188308672556) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 1062930883168428052) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936103172049240148) (lf 7231952416195958210572) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 10182981059645083369476) (lf 927820693310373904) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723839311917) (lf 8043681235024925491252) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492374438441811996) (lf 122608834625596) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615709) (lf 8707691946493453205524) (lf 8389615709) (lf 8389615709))) (node (node (lf 221199) (lf 113261777895476) (lf 221199) (lf 221199)) (node (lf 57730333745223) (lf 8855446071655795523656) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986815079) (lf 990910678095855704) (lf 7986815079) (lf 7986815079)) (node (lf 3227907) (lf 7969822195638356869162) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 1044950569250865212) (lf 9463472261)) (node (lf 11142328850567594852390) (lf 7600869292068403839004) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 50033618214931) (lf 1004410478438940684) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194287) (lf 7453367386077380771848) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 3252619) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 981894675969933356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438565960) (lf 1004421475300212774) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577880247) (lf 8117450174931155845132) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 963849490866536464) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 7084387493895012302902) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 909834883244310596) (lf 1843423) (lf 1843423)) (node (lf 140754468831452) (lf 7969885233938512265236) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 1826967) (lf 138550679928886) (lf 1826967) (lf 1826967)) (node (lf 119310502125705) (lf 9298167932724164952142) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 6124949611188743929864) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 828760191998033970) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 8707773037675025088580) (lf 11208302727)) (node (lf 131954281660560) (lf 8855301932278463594524) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995624981) (lf 1062926485121916940) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192107241) (lf 6124985642184786214924) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187983) (lf 3473791) (lf 1187983) (lf 1187983)) (node (lf 105565532897460) (lf 1008926169741606956) (lf 105565532897460) (lf 105565532897460)) (node (lf 50033349713947) (lf 1044940128319766570) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775456473) (lf 7748380189865518874644) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550627467) (lf 109961632350236) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 9298140900131284402234) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 1004413780866187334) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 8560280123490093989908) (lf 2056415) (lf 2056415))) (node (node (lf 1008911880453062800) (lf 113263120072776) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175256455500754599946) (lf 9150593984532266614870) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803273) (lf 666607515668217864) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375401) (lf 8707746006181656166450) (lf 3375401) (lf 3375401)))) (node (node (node (lf 109960827576454) (lf 3318163) (lf 8707908158857985982556) (lf 109960827576454)) (node (lf 1089973376486105234) (lf 1134992876326518812) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 65426915254343) (lf 1004411578487455764) (lf 65426915254343) (lf 65426915254343)) (node (lf 942131) (lf 7231871351402665394188) (lf 942131) (lf 942131))) (node (node (lf 5570453523) (lf 100065222246416) (lf 5570453523) (lf 5570453523)) (node (lf 1126004372998078618) (lf 9298059828740921819182) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956382669815962) (lf 882806688410271800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 7231925398996240449556) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230805) (lf 688172) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 9298239982621621616704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 990902975072010314) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 1044926379994873894) (lf 8657969217) (lf 8657969217))) (node (node (lf 126456052433063) (lf 16107044948) (lf 126456052433063) (lf 126456052433063)) (node (lf 1613965) (lf 1004393985495842824) (lf 1613965) (lf 1613965)) (node (lf 15906726059) (lf 6789167505832317108232) (lf 15906726059) (lf 15906726059)) (node (lf 3227955) (lf 1062950674377441336) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 891820483057057852) (lf 1597573)) (node (lf 128654538793098) (lf 864776894657429532) (lf 128654538793098) (lf 128654538793098)) (node (lf 13893181585) (lf 860278797688422412) (lf 13893181585) (lf 13893181585)) (node (lf 139104396091621) (lf 8117396129536604045320) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407757334) (lf 864793387331960876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 860285396503117862) (lf 1777753) (lf 1777753)) (node (lf 13724936099872574701620) (lf 8117396131735627300876) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 99516339626117) (lf 1134986279256424464) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570810909) (lf 927840484922605620) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832853149) (lf 122609640030268) (lf 14832853149) (lf 14832853149)) (node (lf 8389501021) (lf 945837291111677972) (lf 8389501021) (lf 8389501021))) (node (node (lf 86441664369572614215221262) (lf 123157382692916) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933166948361) (lf 9298239987019668127816) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 1044957723592818776) (lf 7986798631) (lf 7986798631)) (node (lf 3293443) (lf 1044928579018129450) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 1044956066809086012) (lf 10000375941)) (node (lf 11745452175) (lf 6863008536317934354460) (lf 11745452175) (lf 11745452175)) (node (lf 133605361377491) (lf 945860934504169484) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911023) (lf 8560172030501967134728) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 3449251) (lf 11745222791) (lf 11745222791)) (node (lf 3825655861) (lf 1135017065582231596) (lf 3825655861) (lf 3825655861)) (node (lf 136903762043081) (lf 1044957720237375526) (lf 136903762043081) (lf 136903762043081)) (node (lf 9150697582724241866934) (lf 8117540246923703418892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 8265123208911926280208) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601568) (lf 1116992771199762486) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1843297) (lf 1004418178778546244) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 7748542319452104507412) (lf 1007735) (lf 1007735))) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (node (lf 13490495625) (lf 1117010363385823316) (lf 13490495625) (lf 13490495625)) (node (lf 8121032807) (lf 630578718649188360) (lf 8121032807) (lf 8121032807)) (node (lf 3293461) (lf 891810587452342322) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 8707809066472044118084) (lf 11208417415)) (node (lf 32439284441139) (lf 8043681221830785957916) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076869) (lf 1004396185324437524) (lf 51133264076869) (lf 51133264076869)) (node (lf 1974511) (lf 666609714691473420) (lf 1974511) (lf 1974511))) (node (node (lf 10805715085) (lf 548908) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261812) (lf 1117015860944044076) (lf 136352328261812) (lf 136352328261812)) (node (lf 121510733439179) (lf 122607492366386) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185273) (lf 8707610881700160389140) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 119857237147676) (lf 1286173) (lf 1286173)) (node (lf 11953868501719538221060) (lf 900825484228100160) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 942183) (lf 1004421477447696454) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 765703200144965670) (lf 2023615) (lf 2023615))) (node (node (lf 1474692) (lf 131954818023496) (lf 1474692) (lf 1474692)) (node (lf 14698537163) (lf 9298276025712291807322) (lf 14698537163) (lf 14698537163)) (node (lf 1117020816129425608) (lf 7748299118475156291592) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244331) (lf 7969939293626715226162) (lf 3244331) (lf 3244331)))) (node (node (node (lf 5033271307) (lf 3473761) (lf 5033271307) (lf 5033271307)) (node (lf 33538661834773) (lf 9298167905236374257692) (lf 33538661834773) (lf 33538661834773)) (node (lf 103366625961301253300994070) (lf 945837291984273428) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 6789167508031340363788) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 113259361976336) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026781) (lf 7379535397975390371892) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555816989) (lf 945860937456959544) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 7969795161945964691476) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506840682637) (lf 16643981356) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023060679) (lf 9298086864632337252424) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 1062960569982378058) (lf 7315726437) (lf 7315726437)) (node (lf 17249050849) (lf 8707745999584586399782) (lf 17249050849) (lf 17249050849))) (node (node (lf 3825524745) (lf 123159664394326) (lf 3825524745) (lf 3825524745)) (node (lf 15906611397) (lf 882810539452432392) (lf 15906611397) (lf 15906611397)) (node (lf 16846250155) (lf 7969759126551875895304) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 7969876246530466807864) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 873778601320824964) (lf 3260741) (lf 990899676335603772) (lf 873778601320824964)) (node (lf 59927477723179) (lf 1008892084880769052) (lf 59927477723179) (lf 59927477723179)) (node (lf 1646737) (lf 1004400582834143244) (lf 1646737) (lf 1646737)) (node (lf 1135039063399416036) (lf 891787497708158984) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537246859) (lf 3482023) (lf 10537246859) (lf 10537246859)) (node (lf 101717107859607) (lf 900825483422728236) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 105014501015590) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147447) (lf 972854491232043020) (lf 8121147447) (lf 8121147447))) (node (node (lf 98966046916740) (lf 7600896307069098344464) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564735) (lf 981883680853753908) (lf 1564735) (lf 1564735)) (node (lf 139103322218653) (lf 122610311200828) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 1062930883168141332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564833) (lf 105565330604086) (lf 1564833) (lf 1564833)) (node (lf 12101532535098123517960) (lf 1008919572671791182) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638257863) (lf 1044956066809110620) (lf 15638257863) (lf 15638257863)) (node (lf 3326217) (lf 8117450191423830261802) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3293515) (lf 7969885260326791331908) (lf 1613957)) (node (lf 16040452239) (lf 7600896313666168111132) (lf 16040452239) (lf 16040452239)) (node (lf 1089988771729391762) (lf 972854491702034444) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856946281) (lf 8707754990291166740488) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 3219847) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543157) (lf 1135020364117164076) (lf 4362543157) (lf 4362543157)) (node (lf 136354476007638) (lf 122606955495466) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440295513) (lf 8707854071681992327180) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6107127827) (lf 9298239956233342550032) (lf 6107127827) (lf 6107127827)) (node (lf 17248559265) (lf 8265006138411358617658) (lf 17248559265) (lf 17248559265)) (node (lf 106390194929471084095537184) (lf 1004423676336767044) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138689183988937637950) (lf 8707773011286746021908) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346513) (lf 109964048269376) (lf 4362346513) (lf 4362346513)) (node (lf 14564270217) (lf 1135026961187029076) (lf 14564270217) (lf 14564270217)) (node (lf 8121098345) (lf 7969624018563054534664) (lf 8121098345) (lf 8121098345)) (node (lf 3473693) (lf 1044932977064640562) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1140924423) (lf 3359067) (lf 8560280149878373056580) (lf 1140924423)) (node (lf 102816619602099) (lf 9298059818845317169180) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972254741) (lf 81368088805396) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952553) (lf 7748299120674179547148) (lf 17248952553) (lf 17248952553))) (node (node (lf 1319057) (lf 138546787147820) (lf 1319057) (lf 1319057)) (node (lf 94905178124558541550665754) (lf 1135043453861691436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 972882534818578482) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315186360) (lf 7231889370199221420052) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537050976269) (lf 138548935098396) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026930679425286276) (lf 9298059838636526469184) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942147) (lf 1044957722384859206) (lf 942147) (lf 942147)) (node (lf 8658067577) (lf 7231925408891845099558) (lf 8658067577) (lf 8658067577))) (node (node (lf 1368103) (lf 117661569302606) (lf 1368103) (lf 1368103)) (node (lf 1810635) (lf 9298276037806919712880) (lf 1810635) (lf 1810635)) (node (lf 8255283307) (lf 8707529810309797806088) (lf 8255283307) (lf 8255283307)) (node (lf 3522861) (lf 8560280139982768406578) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10403029131) (lf 3162467) (lf 10403029131) (lf 10403029131)) (node (lf 3825639445) (lf 900815587817930796) (lf 3825639445) (lf 3825639445)) (node (lf 135804250415315) (lf 1004421474092253204) (lf 135804250415315) (lf 135804250415315)) (node (lf 16309182643) (lf 6789203536828359393292) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 123154966773776) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 7379562419573154644020) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057749) (lf 990893079467360312) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 828743699323617300) (lf 16846315739) (lf 16846315739))) (node (node (lf 990879889489084564) (lf 11677630510) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7896134315035445444742) (lf 1080973869248577608) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693637) (lf 990907373118521426) (lf 7315693637) (lf 7315693637)) (node (lf 17249018049) (lf 8560280133385698639910) (lf 17249018049) (lf 17249018049))) (node (node (lf 162734700691494) (lf 131956025983066) (lf 162734700691494) (lf 162734700691494)) (node (lf 43435743043599) (lf 1004413776705437704) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792478765) (lf 6789203534629336137736) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522871) (lf 7969885253729721565240) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p30428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166402483708dcf22fc3ce40d181a2437a18ec2d906620c72068c0d11c2a20dc4129005068e15d42c585891fee40441cc835910321e2c43f86e70f2a07ec7b2888f1f623ffc2c88f0922093ec62b4856300b641da784c5650ac6074c0ea8f8f1f6208d410a825f03dd223e2b485670cda440c876479581a238542c58ff7073220dc4129005068e15d42c490110bc2403487a85892022075c01c8791a1f63a52373c5892022434c373856701a2385441b8825200a0d1c2c58ff7073215d42c4901106b220643c5884b08d6401c3c8826d026633ec35a82af19fa124c02d85e10ac643d40eb81f1007208d474a90e51f1d1e460688e15106e209480283470b163fdc1cc85750b1240441ac86e7103e1e54454881d0f22223c2f08273050e3fa4784871908d243f2803c0e122060404803845108651b9e0688e150b163fdc1cc8837104a40141a385750b1240441ac88190f1621fc2b18cfb1f62439c0ea866f220a16442c98fff20fe3d92371c6e70e861b8a806c58921a6404241bc027220d20964128343106d2096412883787ba3fda412c83701a238542b485650732433440c878b104a403487583daa01b0f7c86780d11c2a0e64866881d0f2221a48688f0907c2131c80690110e2e14340b083e31d29434626383df201a433c0688e150732433440f8795115220743c8886910321e2c42590d101c2440c07b8435200d43462ba85890076404438b850d21a2055c08c50d184e60a1c34b866f1f61433e234846308a23c24806900701ee4342866c57506b120de0688e150aea162c7fb8399219a438c40e8791111e020c74a808b1f1e43942f190d48abf1c5c30640d1a20e433c33690070abe15640688073003a15d42b48567221a403423190e106aa20643c5883721ae3a5404190dd2009443688683df2009443e8528818a21b0344867866d200e157c2ac8073003a15d42b4856721c2433440c878b106e43761e984c7088143562ba90d4a1af433c2af855901a243842c49011005643ec86b50d18ad2159c22890dca19f438c06880730aea162c7fb834321c2433440c881d0f161e4443f90cf0f46401404580831f1e3a540e985e30056088404b8561017a164486883ab1ffd433e2f080d10b163fdc1a18073003215d441b887f07a20fec8858fff0b220e2c2b090cf03a63e3c7f48719010218341118e94a21715a42b183ab0701433e1a18073003a15d42b48567111a223c3c58791106e20741e98355098e11448675109911a22f443f51078b163fda882c3470bc21582881c66d0cde401c0808fb0a2031c5c2338696a1ff178430450f982ae044287bc5e304421822068c0d10066156e06e806681ab035403340d181a20134025801119f633f42c58ff7005600b474a8f0901a602940b6817303690346026804b002215d42b28cfb19fa162c7fb8589202243dc7c790f91d2a08647f480d1036a051c069807081a31c640288fff07160d1400880d1014a05cc1ac8f09103a207c14084690f221e542ad888f115243f630285bf0d3143e62c58ff70b1240440288fff071616441a280410aea0d6440c878b104a0dbc1fd90f921f7088c7f450f98aea16248088359103a1e4443485690aca435c2f0900507b6131c7f4871907be403423181650a19435e2ba858921ae404287bc58b1fee162480885e300a23ffc1c583450aea3fa410f871921eb0d6430690f3903a43c6457888ea1df18f412650ed887e401a86cc7190d2d1f5686c87d4a1c30e1c87050eb87f610147ff8591008a0dba2adc5e1200a11a42ad855907d2432c806881f0e2e43a63ca88a90d2d439e35a81330559439611090e38b124042870d0df0032004c1cc8e1501ba01aa86fc587201d437680384d70881436e41b90d9917a2062868c0190026161c807858b1fee43641cc90d0a1b3162480885e30b163fdc1a190d786b220743c8888f21ab1834869c7191fd143460358e14a19f110480350cd8686432c784801d00260d541ac84630056403474a81790235432e2c0802d08d20d72864c67d0e0e09ba863c45501d20442862c6b5026612423dac8970f69430e0cb886111861f1a860c161013942fe1e1806e8247161c0ec411d8246005408e407181020292037c071002201ba85ec3bd0ba242ee36786d50eb942e62d090b7853e183e02b81f28c17183c2a8860aa16b178430650b386960ee41af50b18e0a0bb2857c081046a085a856c0f301e206d2397c5350c72102a396c72d0e821cba416c86f105920fe41f87d4a1571cfc32588c92153232c44c50a7917a20da852c78b1049428e07a811ea133001400182792131428645e87d4909f1e54427488b8b220dba3c6c78d1115427e07b811aa13b1c64306509b803a046a84cc2db0cde097284bc6590ba91fc63ca87f0904f1e3441350958512075a849c58703b542461a5835ea11f0ea42ea508d8f321f62845c34b076a0d7a844c60d210f20dc41fc8bd11191e663cc883ea10b0d2c1d3835e8faf22bc3eb50838192420643b87ad913e1eb2097c12d0262007a095c12f0256007a83fc05b03e50cde1908336a0fb021411b821aa0f70a1407a826ca0f3129c24c89faa0ef0e0c2068384a0eb066c0d18180a0e715e4363868e9c770e2c1cc83951c752f4e3a48741028e0bba5e5cbcb094e12745e44bcb97a612645e55071806e048219ac1c30669) (ReplayFast.packedGroup 6 0x1ea23cfc80b0f3d1fd640587f48f2f21bc3cb486d90de21b23d3c86f0f4d227644f889c908f227c42347e7913e1f9a429c8b710a520c645b8830912f230c460486191862182401c8c310051f7646187dc910b232c442479b91961e6a42fc8cb10bd210e46588429003232c40047f791961fda351c8970d4522a644b88a890d7225c435485d912e2172434c8af10d120ee457883a8f4722bc3d1485b917e216a43fc8bd10fd1e2645e8788909722f4425473f919e1cfa458c8d30e7d2226468873e910f233439f488591921cfa351c8b10d45158644285609107220c2b048819102158243fc87f0ac11f3644485608f97221c2b041978f96065a3e4c7c9032d1f163e681968f371f140cb400f8f36003a3cbc797001d1e4e3c9800e8f1f1e3c00747898f12003a8acc405069d0b7e19182de85c30c8c17044d38a52134a23ac52b08e911e6295847888ef14ac23b447b8a5611ea201c52d08050f3e1a383ce87a70d1c1e943cd868e0f3221ac349086914fe293853e8a77149c29d453d8a4e14f27b9c1c31ee5434619590d086bf0d2c1af434186520d028a5c32b229544c61a89158a22307048884f098ee23c22885c5e9226143ae33f90eaa1970d0c86550b380a2442a41bc323106d1e2e1a2878aa16316148595095865642c2273c03b212909061978240881714d420543db8a62139a1a7c34f07b50aae19682aa855f0cb415742b1865a0ac221dc35108750bb619582ec85d70cac175444386a2110a21ec35108790e0e1a68382892b14cc24a44938a66124a248c53309210aa619682a8855b0cb41564385869a0e121c0c34d07010df61a6837c86ff0d341bf444186a21102246c5330919123e299848e8a9b14bc2a644ef8a6213ba275c53109d513a629884e889db14c427640b7869a02da8c7c5891f6145461a89150a18b14cc86250e7865a439a08cc03122aa0462886c0e704b64434088518da0fe07cc2d083c4a1c316ac87047c78f8e065a8c5c02d06b546260889187a2460d6a3e8c8b70fa1215643d88548ff322dc3fc5185828e05ea8c1c1ed03de4606008856303b945fe34a917d86b645ee41088aaa2f3039c8af5177846e414604282169eeb1edc4554569809e016c1e240b780b616ac1c240b5816e02d400f435b86860d6a00bc0170ad2076a7b9c5270ee214fa7a0cf41088e118422e8f24954f0bdc5534f419e8211542288f269e833d042349050887f0d4421f4ed19ee63dd42348ed09ee7118422e8eca9d9f45dc76784691ee545de22a84511d952a9e2808aa6a2eb00cc8a9856303b545ce2d0909322df00440f9505388aa414a82ac46908aa4152428c7690a5645bc215885f10c2232c461887110a2446c0c38478a2e306f443e81690f87205c3e14aa783862a9a8b7c1410dea10ac26950d18dfa0bb20b3c09321a2059a2a1c5270a850d7e01a835ea2db16842eb516b846a07c400c8212a2d3129c24e89f6a2cb21d445ac8b71169267e15e82c5133d37068b28dc102c605946d64dc19bb6057c6e051678b42174a8b2cdcf1b6e058471349bb92ba26ec1808976a2c716240ed5161847a195412551218b1644828afc343005a043c891835a887f19fc21f4a519536294452282f51441457629986b106ee124a21fc101087d2d064e589bb05ea25da553c5270ee214fc802833689a304ec21584d095372d0455382f715350bbe19582eea2b700cc02780668fb7202c3ed4bcf935a0ae44e54bcba0f22f2c2158bcea2b303dc22051578062046c8aac01b00cd083e299852f097d053e138801f041e053c1785153809e07ca8a8c5310a6610ea8a7c5a90b4a1d7212dc1d504b52d06180830d168145361a880f7087d452e37e82ee86831de41a0514986a210fa8a3c9a1057226fa8a2c03100d942a62d081ee8fc342a43f05143815608ca178c32b05e1450619586fd05e144fe0a38180a27b17e4045821886af0d0c1ab513b83a601d41055139878a101c1c2503fa272416c1c9903ea25b08848965077a0ee0f1289cc399071a419289bc95d1206024c4bb5135873215ec1ad5133805644ba898c1d300f6082a897c57f06b944b62bf85e30686074c03a802b04161f541ae482190de2082895c58b007e07723dbc86f0f6d44a633086550eb9449e01c81d6a24b0d0c0b090cb0f2a448e41187b990161ee2890c03f03b5390623384551c81447e2b285670e1141fe2d5907ea23b160c2d090d4a237129c29f511986521e140e68340a22f1de439551158c4a0c9c0558230a22718943018648a223149c3b68540a13b15f484e510d8fda1eca884d0d50ee61d72883c34d0a6a14cc1c251058da21b5c3ae510380f608223f6c8bd0fd943f614490ed80760772875c10108850a5619282948dcf009c1ac80650dce206a784c3211e1143960138358a1c70d3402a80b90709438602d823d03e1437e46587e0a1bb21cc3dec8c30f79223e34f888ea1af1db429386230806192c8548842a1ab1be437b8572a1a70ca41a050d1831e0312867c13b09a94336312864aa01b18940f08232a00f149c0e18f090a824016409887990f621e27ffc5871f6300e40ed4f0983860ce2447c32503c218941198191052d20de37a814105bd18ae19587050c561d72412c53106561c1c3ae41858cfe04041364183830606640c2479d8ac24424306479584f611a407381108f17)) (q (ReplayFast.packedGroup 6 0x9d42c38c9b25520b42953c32d06520b3c95352b18cde1a52957c0dd04914ab6195832d01c2039c1348c96a54f4a9c1948c9b0572262a955c32d065200ec0ee8587196a4aa44cd82d10d8e326a954c749065a1d5c19482cf0dbd4a9e9528c97065a0ca413a82cf19354a96195832d04d609a4951c567254300540ee48c7837e231a94fca2d162a0c1457b529d8872125233cc67d0cf14a6e378871ea42f02bc90b5257838202b492b8542a53302840e2818089d7054c38384eaa393472419c529782721bc416f52958d660ac2949c76309ea15020e4c1c90a9948ae0e0922aa52307042a1528f8d4204a414b48058ff22012946c87510ee22d444e86cd0e76190a945c12b003e098415652898c461922943c4fd09f62f0a2edc1bd0bb54a1636286c9202949de50289d5094627da938d27113e212944ec5275a4ea49da941c16302ca3982940d27f15a613dc511527f89ea140c50e51a98b7e46a293ec133092949ee27a895ea4f31bbc8c9527793a612844ec52758956127c4fd5273828605ea07dc0ff01f606d21cec5c1073905160c0913f028a0862938c4ab094e2742937c32b028e06d2936c14705e149260949248a4d70a1c87652698102499e2f78216a38f070c8e35243834a45dc17845db82721bd427b82e1248605aa2ecc5d90ac6176a902c62501561eec3df90df0f5a22749025265815a06e4903d20724c7420406252298eda070491447c98f920312930c18d05c1497e0de9206a4bb1bbc38f525ba48605a292cc03100d1495e2008847908e21da92ac257106d494e07a8268a4a304cc249524f89fe472a926c7ff1161464e3b19192a497051c0bf52498d420a52923c3d902a213b2922c7610372180c04990cea3f347e442252438f82201a3e3c7c702d1472e30191caa1eb010c2c990f4a48300dc052523f812e48f63d48822a47700c4880801ea4733c64234901ca46f440403352358f7a05aa919c1d703b2004c918c565042d48be4308872a45b0cdc0b587c1102548ae05680c4a453188c05690cea44f161c2eb520182724802912c625201a1f8432452238286051400f5201860a480241ac14903011ec63d88834a443170403186472182032290fc1b5054609023e4c7ad0f9148760ef82aea3371704031919aa423051c8a051158c4a02ac438887721be1eb444e91152422031290dc7a91129486607b811ea42f18a420046798cf21d7290ac6290461484e0e3913ea4230884324520f902621e42a1520d8056026a289c6fb0a261caa905c5fb0e55478618891e0a41302ac06252078a061d8c2a05205a19a22dc0fd80c6a4070c448f552018de20b828ffc5ef042947f63b283370e3e225c40651fb9066134a8fcc85308f5475e0a491d6a26b070c89a51f7a36619228fad0810a8547ce09582aea3e302bc20151efa18203128f6c503238147ae0dd8503226913be38384eea38306f40499111238221dc0c787ad018946fe31191bea3d3159c13648c7866e472406247c78f7a1f1a3e1c7c3118d479e0a086f505c146660b59199018947961eb84e8a327464c2a051e38b4207c28f0c765066d477e2c481d8a3bb052427651db8b560e0a8ecc6ef09a9475e1eb84eca38306f48e051c3a38610028e5c761239644428eac6f11186189410291af9132437c40091af0461474e1eb91d182a61c1c276464d8ea6124a323c64d0e66191a8e7c1bb2399472e4398877112e22748e551cd8ede0cda8e5c71f0e7219228e4c7af1025471e3b88336a38b00cc0ee51c3878e0fe28e0d11121ba05aa89ac771226946fe0568400a37b227432551bb827205aa8dcc35522f61a628dbc62306c6100a8dac815114546ce8d28542a3630d8c1ce51af831e0b828d6c42b09a546ae2e091a98c46192a8d3c541234b21e445051a390861eaa8d0c0dd00dd467e2e090cca33b18a4119519b818e430432551998f5a1efa8cbc84f103d465637784d2a3271c7c44b8872a32344448a1d081018d44d619b912f902621e42a0512590421f2a88dc7db0f99444e01d91038b0e0772880c04b009a06d287ac7970f9543962c185d2a107420c8884197832e2222867c0c50c9243063d888a2a00f00bc0528bcf8032019a5e5c58122fd267e2c1916691a702b406348d18066075a467c1010cfe09ba0b3c1b902cd23361a190f490a31a7442848cba2d22f2a373c3430dcd223e15e888e89a314a426848c98ed2446a461c7612225230601490c0917f15f4880455f8afa157a190c321200d22f60139134916f0c9c8a148af933e2f3a44fc343225d222e1a190e490f700b4892486f8bd2440a432c529219d205e1a2888a8f2b00b43ca433986420ce2118c3270461082e0e9820a841b074c106420983a608221eac34707a91506293854086d70d141b54371868a0dc214bc325052d08ce1938232845b0c9c11643d1868e0f42149c325052508be193822e84bb075412e425983aa096219ac32106690cce190833286b30d0c1ac435586860d521aec34306b910ce1a4843286db0d141b6436f868a0dba1b9c34506e510c61a4843089ab14a426a44018a5a10023e2c8170f89205640b88148fff205c3ff47eb902e1faa3efc8170fbd1f4e40b87d28f63205c3d8419790f6065a3e0c87b0f81212643d8848906721ec43247af90f61eba405c87b1065003e405800e9013202c40447a99016) (ReplayFast.packedGroup 6 0x322421f8ce504f6075407085670a5e27f404a870b0a46055c4658d97005201dc08487b30f6a1e2440f80452196302c1af8d4494030fcc4fe48cb892e1d1c3aa93170dba322446592f71b0d02564fe93150a42280464493131b5613c4297853507be0fcc1f58d75189635142f0802900ee15fc234835d13da254c4ee8823103a057c3d490f1216a18148e0862301294c565008c8913fa27cc23483eb1a89280698989df0a624bdc6c3931b140210ac4f948cb93be14bc2998531097e365c4659314a6371d3c3a38726a63345ec1ae531793be1d1c29787551b2e1b74230931593e212844f6531387e227f2988c52f0a624c42987c5330a624ada984c5330a6214d41be837f0ad600641a75287821e36867ba869693fb1d3c3a387291b4214bc9848da10a5e14c4987495792ae4a1c4fe850314014a1e27b9286a62327ac4f684f712a54c3e4fe8a0109fe27aa984d309140e13e44f6530989ea13cc4f95215815e48524fac61b084d277e98489df13ea3682986c3f50e5527d629785330a6227d427989f693bf4c24297853309e20fac6a2846919124bdc6c384451b2e12f420e85330a5e27dc29a89df13f2188c20f930111f54c2e1d7922ca61314cc4f440958eda0254983c1bd25fe15025e6c5330a6213d427f8bb0977314cc2988bb909e62f32982d1230215216e42d881aa60746f419c53018eda444497fd1a50c951e3e3d1878ea5fb061c2a143338ede0cca8ded1bd10214bee018855aa5f320841ac52f78a6614c497952f58d72083a979c0f708794b9e8bf86b9097d4ade1a890eaa54b16248e2527d8066458a93dcc33016e306a929c58921d948b6028837e83931ddc28f81c8a3b713d4533513b8e0e054c17850b180b6476a4abc95724f62562844c77b0dc9369e2bc90b09b130b6410c4d838db6175a6a3c07725cd34ce2ac84349a4b167c1c04d238f6a1e92683c28102be431a681c56d03e5171636285c499ef0fec64f4ced80ee025a674c6650eba333e26286a90979327e03b8c9e998316441c9804506dd327e2f083d0951f0a04547815f11561edc8634c8d8bc6088489d4c85853207ca63ac6fd0e4d319e14c826c98b71ee40874c558e961d0c3934c4d8d6a49f261bc0770bc242241e84c2ba32e0d72612c25d0f2a0c1434b4c21875e01a2608c1bb245919d6077867508692cc6005825c965f178c3064af385f22a12570cb4f16a213dc52341e385a207443a88749065a0cbc38c872715c21e740f18af295cb22a44484ae384ba1fd43e64a3783c228da54dc32b065a0ca45978b31062228da528c7890f650aee228835c840f4a945288c4725ea32e41398283040e33b462d8cf7153633a2103c28304e6294462392f519720b440e88207185634cc6338d0718a20d243368a8f198222942f1887f0b263ffc6a0420784e60b440e88343040e31d46088c610cda1144628871918aa1a5c2f188a510fe3ffc2c98c84840f0d0c3a485fb0ea21c9c139832d0eae00b42348c21186e19b40748ae518a23ffc36f8ccf1a46087c38c8a8f15c6229456f820705762a52572cc2515372a6c5474ae3865a0cbc1948ae5256e2b8a61bcd831ffe30da610c1f905a12a6e97988aa94a3311c97a8cb906561d243ab83291a8e29446468c4d1b1200b423480e90cda327c681827f1a4a3ffc36f8a9b1b4d2946623918f14a2308464fc2832549311e195832d050e494a528c19f034e30940bd82b306561d243ab8329193e311c36f86c714a1327e1978329193d2a6e3638a9b0d2a3dd40884d479a8e30aa97ac5790b0235047ff8c2aa5e7208486552f18bc6182286cc56d0ace175a547c4550cda4362103c2d103a20cac1968329151e2a5c0f1820710fd4bbe3638694a5db014403452eb88a60d72974c5e30abd4b9e26483d2a5a7162c7d84d47a31e351a3ecd2b30fb21e9c95a42d1a5a60b42972c46b229120b641687caa5a70cb419792d3065a0cbc0f692e38022076a970c0ef0f114b7e01883bf00d14b7626b843aa2f311a48bc52db8036047a96cc32b065a0cbc0f6801b04e215b40f752d780ea025a96ac32b065e086e2fc808b04354b4e2b181eea5a3178c43f52c98af209ec96452cf88664b36427882aa59723bc15d88f2a59319bc85852c788fa12f2962c46d176d4b0e2c8836aa58311f495fc05107054af603d85e907a54ab62a284bca1631b14230869499730cac1968cb5820219fc1384ca38a8a131264fc65b0495326e01e90b0992f226432548b18c4a08bc3f5c7eb11610b4695d82d099271c6456f4c5186560cbc9564c17842a084c2b2801303b50b4660b8c9f19260b4464d819f034e0cb41948c9718a205ec0af8a130572285a64bcc1719260b4464d87490eae00ec8498cb50dbe1b1c4bb4c938446087464942d185a20a0c1448c9f192e314495d8c17197244846514cb982be19bc07382d104e60d0c23487950f661ed43f6881f04ba44cc16d8c9399724ae464952bb865e0ca406c8248a5730cac19791fea56f0aec0878f750d294ad603a809aa5670b6c2f1913aa0e305e483852ad8102084a955c3930b2201141b852a988fa4532953c67501de10ca3f9c9970777265427a899c86bf0eec1af42d1a54a325c8958ca3254e0b4462892ad005a11a4954866f04b61fcc3db810ea5534a9413d8c9685a30cac196832924a600ec9558c9703ba))) (q (q (ReplayFast.packedGroup 6 0x17961ee8c6a82bb05741c58c6e8aeb208c3d492d685772b6427b8ad2824f0d7491e809a824314bc2988a62801b0e644454005801a049c2f286c1000a0254090857725ee0fac2ba82bb14ce207c6b388a909ce19b42288cf520e61c646894a67801a049c2f286c10242178403b92f707d615d400280950aee14bc29882bb14c7208c40e87a921e2026c306888782ae0d9a2bac0950e9e1d1c3aa84e719e21b7c36387271926342a002c02b000a44846984005805604842f08007000a02542bb92f707d64c9c69b866d0f3a1c646854121910e0484015912b1a9504865338c0f14c635e44438077068e15d440c88230f5200ec5c2812102ae026a5c2c0e101ea1e240ea8ce68aeb221c97b803b03ba44ac2ba82bb1a95299e018888725b64bea443c289110d298e2998535008a010c50ecd63016e32ea443c7470eaa1b7c6828857835e1d1c0d08755050e434c15688ae8d83179409380950e9e1d1c0d081a90eaa1b0469484e71a0a1b7c869827d0d8e266c14382ef16811b0600683eb044602542bb81270bca1b0497b803b09ce342c68b8ceb057619b422886c7103e22a434a827303ad2156536809312651b06890802b1a961aee1118d0a8bcb0fc4006455d8d8e33e229cc5ef043111e601d9162857702543a3852f0a661d5415d8359262e1b7215dc42f06b219d415d442f872a0d621e4c1c30ee20ce48028f72857734ec15d8d7c86d348f41ac4127801a31cc09383eb18d600ac04a857b07160d641f88c9100ee2074878852f0a620da40ab85230e160f221b4c3f1192231ac01580950af60e2c1ac88230f520da404d4127801a049c0068c7318de0254047852f034206a4298857b005605741ac83f1192210bc385817b0a4510be40e90f10af60f2685a8369844631920aec5330a6a0e1c1cc837f00a22fb2093c3eb18d5003604780950a6606840d48535085e320c639817d001a2ffc0938c6f016e4c2c62981fb17d9049e6418c6b08c615e4015835d1032429c03b808f034206a40be849707920f4c2f385e50aba15641e792c5214a0d1c299853107160ffc0ae812706e22e1402283bf17d9049e231857900560d7440c8369024e1e220aecc8318d6118c1c5808f034206a40be853114ce2dec50e841f012624c2093c12708c615e4015835d103e21ac4548be10a6614942988c7906a243ac62c80ed02ba1a746a7415d88f2215c42987c5110e057429c850887934b14231857900560d7440f88a9103242941a38be10a66149429884c9099631e41a890eb18b207543378d6d0d761b0443f85e50792222442a8a6308ea11e41c5804706dd298e29785330a6a2e9427b8a62a58b14cc29a85930b22314c05b8c6e9adb19bc6a7c68f0e3631925ffcc8318d6118c04a87470a5e1d542988c7f0dba1b14473c8e71779003604a87470a5e1d540068c7f0dba1b1422c931f11cf2f0427b8a6c801b15e44738c790cda11341d98bff18de16440064bff8a6614d41be858d001b00341f685e11921239e299853122a210f42b38015191110be217931d17fe353c6c392f70e8e1d5436e88e70e9e1d1c297853108b22ef45e084f5178e0fb439248e78a6235f422688e69a9f10bc98e8bff25ee361c04a874f0e8e14c43628d7d089a13241f6872519ca3672625c6c70d8a33f25ffc09518962ffc362820f1ad9312e3a387551b0e1b725ffd2f71ace113404a8bff1b0e35b25ffd2f71ace4b145c0839b071e2ffc6258d4ea58b14cc1d092c51a9d4ca61df91a0a61714cc29a930aa3eb004c10c4799815a07048fa80c6801b13241a38d47107a1e6442787cb001a10d2993c5330a6a164c2c89325994e02dc6965323a5ee34da98fc53117794c76047803b22c60fe2874c5330a6a32bc05b8d569ae3013c03648e789922ef233ac52f0a660e1c261442f885e008401580231a7e301c2c590e8885f4bdc6c0866d012a4c842bc8d7100ee0d1c04787470a661d54298867507f236942f08d870dba364c22386c5176e2ef4473842f08da1f3498e800e8ceb19d41f68d3e8ceb4c9497b8d810cda4c842bc8d7100ee0d1c228835d1032212c43f931f0cea4c8a98fd2f71b020d1c2998535263e0f245cd532583aa4c8e671858924d54c8629985350b26164465980b71ab54c7698e8d5aa63f10bc3c4931d1ab611b40228d932636301a98ec0410a6614d405b837f19660eac0218c06a63714bc29983bf09794c5e1c384bca62b17bc30f5313a34a192250ec4c90a5e14c45608a1d0a022b3a982c71d18c94ba695a923d113d43a61db90909b5719b46d090c69b0f14bc2998d869b2f14cc298843d22a2006c2b691069b0f0ecc25e4d75a2ca1b326afc56504313516028910699cb1c5c5df4c8987664242625c5330a6a312a62dd0e9103d312e02883a506fd302e11092e8940315bc22149fd98b6208a4efc52f0a6229bc5df84f71785236629885351197022c2fc834e885b00a4074834908a64c1489943678e16148a1afc019014902564658d970a5e14cc25e835f1aea02541d38d5e86bf0f7c4fe409593be02546c3835f1a8a2804625852f0a66232c6cb84bd070e27f41b383f11b550d9e03b802b069215fc2f08359103220848538c9f07a60d9c215842d11b21f2a1afc3eb13f9025604a8a011895025629891510ade14d4299843d003a0d3c6ba83470ada006c8838d5f25ee) (ReplayFast.packedGroup 6 0x9ec8bf43ff8a6614c48a8843d0ace00548484047816e16bc1c7804707fe329c2668b3913a113360028be087ff16bc10785af085e15ec02380b7071e14cc59c835b103e22a41ff8cad08da2de21ffc5330a620ffa217c02d041d011e0be8ca70af62edc65580b7071e14cc298804718360fcc659845706aa207c454842f195a11b42648bb0885f14cc29885af06a243ac64c92c9041d011e0be8ca70af602dc2d78bb719560e3c5f1854f0a5e14cc29285310a6a0014014842f1672206440f90a5109622a40238cad07ff0d4487592c91931011e074846d17662ec45cd83710866107c20e84cf099a0ffc1fe80470ce224bc5da81c10eda065a0bec17d17c30fbc60d417d834206a42d7808f000a040c59c83eb196605f40b08952976f0f7c2d783e31836001465988d9192a02dc1c78b3907ba329c2bd802d06b60f8c4118c1b0f5201d40ae8ca096732ce422a8bb708d214bc2998531194e34dc230843d22a234ec00a801b0ada159c62981dc976f06bc29987550a6211a46538d3706a243ac21e9151055a006c6814b3987d6361c23384611b2528763938522816f15e405b45b985022fea05bc5af041e02dc2dc8469197916e610784610b7123862c5803f191102de05b85af11c2083c08181a103520fac1f7817d2622356a470c0b70b5e32a45f78cbd073232446548bef073216bc10780250e8e14bc2998755097e1ae436f88e104e60a0c8bf866f1845238650e917f11c231ca50ec28117c102de6cb8c150b5e083c22a834d18e6365c60a83490a6a14cc05b8ca917de16bc107802503fa2edc50e91070ac63ec46628b39007e32f445e88230f72341c5f04a1d869232a45f785af041e00942a785310a6a004400c9163143a33142b2858b069e32f465588bd0bc2206443f81d518460a0c0eb4cc5a2c628747d88b39151e2f8250ec5330a6a287265ec5330a6a4c9265dd2f50d2932a66498ca9193b03748ad4c9387560aea639c5330a6219b43378c1521d6308a62bc7ed03aa21fc12e85dd1b110356027802f01a9153e2d7858d0b26164462b8bef1a8a083c2c9859118ae2fbc2a782730b1a47142b3827f04f62edc6398c2299230f144e84c73995231be14c826d0036321262bc5af041e16442c98c570a9e09cc2c6827b184631bc00881d698df441c6428ca8984714cc29a8c2298af16442c981fd176d314e0f982c9097d2fee0b1871b1b55153e2c8854f264e164c62985b99b0e43a22a7cbfb08d22fec016854e8aaf00cc6b8454f8a9e155c2dc85b722fd314e36284970eaa16bc3a386dd13e216bc230820e9847336c05b8c98982b14cc29a8cad016e354a5fdc5af041d2fbe299853517f602dc5f74c0f8206083a5ffc7470a5e14cc3aa86df097d2f8668785330a6a02dc6504bb78a6614d467980b719392ce6299853524f52cde0408216857714cc29a922c841f0aec1f9820e8d8316443ce455d871e0e2c69d420f8576001460a84e7012a06bc3a38755184615741578c1b0dbe083c3638c3325ee30ec01d86c1166e0a3c60f8287133609f461446c188a2111c6178c410b164212107cc23012a4bdc61d87470eaa1b7c363820e8abb308c04a87470a661d5429a80b718661b7c2ae46758382420a2aec6c725ee30ec107c53307d630bc2288bb708da083c62043e583a615dc96842bb8e9e1d1c1f2872b07ca0aec2ae87170e3634a22aecda50e32347a15dc2bb07ca001404a87470eaa139c36f855d188a369468086c715be19d47d88565215e333410f8d1e8ceb34040d78755055e32cc59c828f19c603d414391e924d515763a3875509ce1b7c04a852f0cea1b0497b8be117fe15745ee84f3178d2ffe04a86c7089a2f1a5f0ccf907c6132467a46c189ce14c45eb92f70aba11345df46758a5e06840d48531184606043638bdd17ae13dc53e45e59af213246c642bb99060f9464887170e9e1d1c3928005182a00e46418c91000a30540d081a902fe319415d821f18ae036403842bb8a5e14c415d8a2287cb001423c918f1829048601d81da800b00141f0812082bb08740b2809a8243001404a86c10cea179446c8c570aee0f94635802b02ba04841ac45e5812a1b0433a800511b2315c64185e50bc608842bb802b02ba2f825f6c71708b22f1a5f0d3051199299e27e8503177519d6360800507be19d2090c5e3044201d401581208ceb0f7404a857711b219d45338ccd198a0d0c97b8cc7089644cc40f88a90cda2e1638b868e94cf0f7404a92f70bc6074c2bb8a6706862b849908d8108a219b4892913294cf178c11081d30aee34dc9938a671a7d19d61ee80950aee23645c292f70cea331469b93271a7e074c11085e314cf0d2438b866d0f3919d646c86750d8e139c65e4675844200ac97b86b915c2360433a866d14cd2e1646c80950d8a332c69d8d9315c30d0c2318c0b21e644ca533c5e303a615dc1a183591032207443f90f10b621822360c0950af2001446c8c91011e1b040158ae08d8302540028c9111b21b040478a6706b22b866a583e51b4a33443a787470a5e06840d4853122561c9414382f11a52060467382db0e362b82533cc9125ee363440f88a914ce0f942c58da5225643f41398d050cda11349774a679922352c97b8d8d0d8219b42288a6304e60a248bf86c71a09298e01d81d68d830e1c9848d6307260e3c607931b1b39)) (q (ReplayFast.packedGroup 6 0x38c67188dd108a2375a718c46908aa38c29b3c037213d4d963368696a6c7436c1e84b878b36160c2ea449d893a2e1a7b2cf65201e07ec70a53618e8a1d4c3705351805a11a45e553418cfe4d029a5d13512d12cee9a88a49153e0c0459d475ba6961d6a8e7c76d25fd19c60de8670a37b1dbc8de91cea6a34d4418682f715314d4650c82f514794cee9a889ca8eb74cec4e347598eb61d649afc0fb08794d768e185bd25fd4d6e2de864a9e873d0c2288f28a6b31d343a28728895349c44ea89ed0952281219cc76f06714d469a889c6a6af1dbc3245355a31646968d28646a41f483c7845353871a3ad29a8c4a7138547de14b9343045d471e3b691f6a00b070c3b88543200a471a9a7c76f0c894d363b78645236a4732997d32f13d936766ce897286970d341a583c4a6974cec0dd89588f871bc409c87c30e3d4d26278913ea107420c6d55347890204d29a2c8cf18994d0e3f387faa6830404220532784be4c9c1775169809245a2965d2cb120541ce0e09072a67f0bfc51e4671827219c299ec2fd167535c60a38d7105dd4cee0e181bd12992c3e58a8b1109ea2c3a99cd339072a0e6c70e5339a0420e5c7145337a06640741cc8e24a107420c4f8849b13f54cd627b850116f54cce6559138a5fb168c1be52d19dfe09ec7d752778d1649d694e89f2a27349d493b435186a24b427bcc5931ef1365e89c85a3078921161b18403108a210c429887125fa365a81fc07f00fa06d205dc011002602ea23dc69d06c640fc23d45f38be6085a998c08703694cbe25089e8a65b25640838996a657097c8a5932783460ab2992c3991b7d4c860098216a63f00e40384d6784ce359a98ec4a512d518ee2b6856f0c75285650a8a1105ee2a0a50ac30905e6285298dc3a709294b169628976a62f17ac30f5309828e4c1612f82ee8c6b166c2e946318c6a18c297ac13325ea3132222cf47088a3cb2797cf271e5e0e346ec5301862e285a97dc97712d612a44b752f58cfe0ac2977c03702350d461a8834d09194bae1a8867f0ae54b16962896ea5cf098c15652db92de041c4a152d1825e124a962c4a712e532861b08ca0a567052422051d78a2a13b2338c6710a79475624991d5091904a6057812923ad4a76343868913211f0e3e18168a52f1a344cd51d786c61a848eb527b8622287a93cc5450db91e3e3c7809aa4a31ebc403524d8ed2150a91ec01d003602ea8fcc25f21cd47b609982b0a2e345c42a050dd85961b7a338d0dd0ce1478619286a1249a4a3a29fc76309fe14fa8ebd1f90805202e40591b08c871d9c32151d5825a11028ddc3012375471627683db029a4522897c3071b110cd63b8912f0669470e3b68542a3171db429d517f8ff20a5a81fc191080536ae81f8daaa2d316641b9513382a6052c220510782660aba034c01b00d1202e40588a0a0cf3934831838d20cd43ae3fb8296a1d321e4424853b0a8613c40c491c290c3218440650af8db61762842c74d0e8a1c9a841c4a3095227a283cc8cf056141ce3b48d74a01b145439247df8fbe228a71dce3b14113dce02d81f09c972c1c6c48b289c77280c25389ee9b57391471d8e329b4b314c795435f80220d7a6c4c1c31b113676255896a9b2f0d8c23d4d8d87260e648224d898ee2483c19a4a8995122b243448ac69b0f00740524d7983f63b5a6bac4ab1aea150a04ec69f0d99026604e8001013135c6142817a9adb0ec40288d249acf051c17746438c861b3445a889a9ac722743214a9d9ac60c2c1798a9c9ac72a5c17f8aa894a329440884d538d1a1a2c56f4d4f8cde2f2a6a3c66f01ce09726a2c71b1c9534ce073825a9a1f006410b4d0788aa36aa3ecc2230fb123362bf88cc86f31ab41bc45b9889e16e20aec07502b92e162be8b849a0b00b49754a8f8afa2a3a681c4f524f133d618191d490a31284428457188ba15c25fdd16917f513362bd84cc979b00ac1ae4bb9979a2ee2673c57f2169334610f92b2999b0c648f644d189f61342464c5271191332e193900c995b08846564cc7861a473a662c6ad253932f61829296997706ec8f04cb78a2e475a659c343226522f61a188bc90df074c43743358ee20cd2657c0332125011e0238cb6801b15ec0064cad80ea178c10445718b020e5c1ad43798ae204bc00f8379092532ae35a92509953166c2ce875c852b1a7c14a4ca18a82211c2014c9980b20dfa64ac517088132462d1838080ab01540da4c89940e31ce4ed84a513e5314e23184691e9d308e16481ee816714d405981b4983706ec0df88e8909b21a44264c15929a270c083898a94670bcc17b8a3297f741e450246318c6215ca190c77106412fbe30187610c912f8e056862308052f860e687850a992ede0408218976b1d143a6872497631dcc36e4b9b82720bf43b481bd09ee14fc438887310021ef441b827b02d12ce60e390d2925f188c9804671837a05aa12dc66f04b513361c5918a885f057c68f417d90320d62023c5af041e2ce405b817d194e0e2c2d7842f0af60d6c40f88a9099a32b40238caf0cda32ec1408ca0899f13246998d46899b011c65784cd099e0ecc65344cf899a0e1c299853106a243ac64c8b39008e32bc29785af0af610bc8a8866704f64b9a266cb39008e32bc05b85af07fe329c2bd842f07160ffc65385330a620d448758c990a5e12ec8a886b90cce) (ReplayFast.packedGroup 6 0x12a4948541385a61ad483c84e7224e4612a08c4f10f06497c27b89f326d727ac30d86fb0e554c4e1639076a5ff19bc16d8258a55f0b2c35586e4a1d71db497f93ae9e0f4dac783506ba68231326c9c6c5179536062b585650ba535d66558f7320ed1e0619787810c5e1d726adc6ab05593506911817a9a7f0ca41978249849610941244a3785a20cac1968a3684ef09dc0af8a2897ef0cbc1948d3f255e2fda69fc2d1065e0ca4125866303f6350268fc4051ad93406014815f013511263d4889521390a16195832d050a09a2222c4451e9a4174229906a888b111422f844920ad338e0df88fe825318a40944c0789561da42e182bd03c202746ba88b3030e43aa217c03b21250aee8908d3f085e025467194130576301a671cce32242360469f4ce3a24234fc21780950af6083c0168359085e083c67182811a3d338ea08881f115210bc1078095224234fc2bd852f0a661a546d386b9097e364a641c0930dcd31163119312885f048c8908d3f1b02356c139852f0a663ffc622842f19060a24680858128222f3440f88a90d2a1ae43648d93077a12ea217cd8104e6338c86588230f7210bc0884d5b8b0e448469f802b1f623112251c03f0945348e691810e85770e1c1c582bb1ab5360623484511b02320a91fd23f1115422e01e908aa8270e1c299853507320e3404a94091ab5360697b8d8099c703a40738ce2a82319bc3368ce399c64c3c6c044358cda10d2a07c46908a23bd2a06c1c702fd502e16690d28c6f0cbc31b875ca813167c1be414d82a20532a03c2cb1671500e2df864489df054c277843f280550160a994038e0e0bbaa00c16f023505360a6801ea7ff00c484f44ef82a613ba9fec5290a4e2eea381c6ff0e0615ca9fdc03d2121465e2c09196a7f34d04873509b8026426a9fbc52d0a4e2e7a9fac2351ee54fce01c80a4a7e3118c6c853ef82c220f49f6c86b0a114f8e01593d321b60d62960cc3927c630c45f4856d187e0ebc96053eb850e428a1eac52d0a5201ec2f483d4827b4f5409e93da874b1dec35486dc80db01441d2806ca7d3006c08d53e7a552362a9f2c47d08754f4e296852927a54f8e61c8c1318624aa461f53e188c64f6e294852727b5465e228835b232e10c6294852b0cda10c29efc03300d92136294852b0cda11349ef884d08614f7e29485270e2e113428353dd803645229ecc5290a56114433693d9113d4f6e38b8506a7b3465c21853d790ba20aa9eac52d0a5217841e652c38a5a14ac96153d380ee0f3a9e8c1610a1122ee1e7813da14e219a03cd0a100f2082c09e87888c0f17841e943358e3215f43034113815e044a035c1c30669013e019804f00d51f4e0f0809d03fe1f4c45d4489865a1aac3ae40b3891202ca2e5c05b27a1171e2e585c70ae53e8635486de9f333e647d083931be54f462d58380a79f018c47653cd956e2a1c9e5c68915691ac63588492a79319e4135525b8272496c90052978d0e4a5a33bc67b0cee1d729e3c6ad0eba19ec24a53c583720c64049816aa7870c3c19b53c1822a045c05a519d815e467267ec7470342434a67dccfd19f606d29dfc62903c222da907c771241d4ef643c9290a777160c2e8520f8386483a9dcc6a70d4a15ca9dbc77f059a2ce28e4c1bf23914ed615984f1064147268e480c6a75b17249d653b38e9612dc5d853b18ef20b3436f53af8eda4a429d6c5cd21a94eae3548492a753119c86588690a194e9e2c087950cde36829d2c58521214e8e08b80a303054e861be92fd273f169c3ae44a38b16424223dc4a308f54e7622390088fc3189411987e1242d4d6e3f08232a42f1d9c9ad41138c52485c08982328fd714b419386290fd608ca23dc6230ece16f4325889b1142214c424847aa7374e6c57f830f16294e6e183831516bd4e663119378a72f158c2b5861e95e706940bf4a8395062bcc54553678bda187a9aec76726b941e60998cab218a3dcc83c53078b96171c86a411390921fa2086c1130006043297ac5830ad617b488285d2a5cf1db49835225857226a25b7c76d0ec62dba90fc5c10c8d2a3e0148a8e90a313cc42851f182f24d9a357c6af25cd473e35a92f4a20f18a48f84571804e15c26b3c7011acd41de35a91069ee716ac7b94cc5825a33120f1c57d03c52b8e0ea8ae291630c9c4584d97864e48925c4c32f243d0d2e1a5907689430d2c6cb449d894212745c88499171132468e791c2970f101c648464f8c9e2e1a9cac2c513e115d62ba835897f72fec99789f0893b1284253849c89432df45c084a116f14e4e24c8970a7230dd46554519a262146484f538f8a0e21a6434881c9d571154755517d8b0200b4234917d0d31190e34f85bf0c854e360dd9356a6271db4989918a8b4b16940f751a78eda469c32447d982be1f629abd35706714e2e12f90d0a6734ce484253898b364e1e2c385d4a70b2a7c1908ab09b5f370c0fc8dae9bd73e0472681f91bd53e060fe81f71f014e0e70d93819ece07ec80a537f8b0e18d29bece0b1ec33d840fd8feca6730fc49ac5337a6724cda9bdc5450e514de69ab91cca6ef36d41cc8e8ea6eb108c2624dbb9b760e2c6e14bc58b8617045e253738b8617045045357a36a4d5a9b8c1cb06813c1e78084511e0d457e074845322bd353e0138d4ea6df11445e5536d804e2f2a9b5c46908aa3fd29b4c51502a9)))) (q (q (q (ReplayFast.packedGroup 6 0x180c92e88c50b7e358a12ac24713de18940a589f10ece064c10181cb0ef24e2c37e90d10682269412a82b303c21a7c39385bf052617ec6b187fa8c57064c4bf8205136a18ac37e877923be1c9a315c991029649dc4f84225a72e43920a5c1cb0efe502c121822513e625bc0c98203039625fc10289b5228243441a0814b059609b4116c56703b108964b7822d0d42089431546a18c061d844c8809d12a60c5c20a819304064a6c92e89b5227627aa117c77f0396434a112c625118a22745f7419392de090c4bf824713de189411789f30ec2064c0e5809d12a60c6430186a121a61dfc11246a1859608964f885bf044908be1218193039608bc1658340845f27c40c98779048e27bc2df876712fe18944b781cb013a254c1a082c713220c4c11285fb18ea25bc0c9897f0c4a1d9c2df809d12a6072c1a082c713220c4c112842313da17ec4da81390c964b9c44c84f11002445c37482e0844b08943ef86448327064c116c24713dd064e38789f30ef226940e581932816264415b873f045e1a6c39d86a113d21f9431581e104591f962d785c113a212dc36e473f8ef2072ca05899104aa095c4da86fd22964344043824324ce1c9a117c70f13e6064c4d287790396502c4c882b7045e18ae121897e845f18940f0862b045d064e4f8870f13e61d9c4d2869f0ef2090c4bf862503c216fc15e91f7045e064c86f88b111321ba432285fb0e4d1c3e387896e882b027420a89528e1f091c4f78603013a254c18c89a5048625fc0f08625045e1f8c3ee822488331dfca0544158a06108c4f641879f421b8c20e84bc813b10544f78245013a27c49db899112de061c4f9831512fe1dfc0e38297167226940f0870f224e1062216c1ef03da15ac687441982ae139c89581d703b210648c1818324e63b247b480130aca159c0a38e6d192a09a42168217044209ec7c3470f92fe26940f081d9230616247b84415813a27c49db89910efe061c4f981c70fca27743fe870f11f21fa420a89ed24520704047873e8e1f1f944ee809d13e21c3c16589a5030e27cc3b087fe8ffb1f944ee809d13e21c3c16589a5030e27cc3b084f10a3a27b43fe88f90fff090c4b7897f0c0602bc6cb47e58fca13c428e89ed0ffa104c47c47fd813a27c40c389f3276e26444b7831523951f9604e89f1276e1dfc0c389f3038e104c47c87e50fd3180c4b747e58fca10544f647e59322070439f808f2442064239fd13f030226d40a482ff1a0627aa387c09d13e215363bf8b38882b147420d840f0a9a27444ee8497096a018c2e0921f101627a214ac1c1245248844ee8191881a274204ec18713e6071c4b78295136a0c0c0c8824311f209144f78603013a2ce488c874113da472c27a84f113d6052465b818113ba023c9144191852a26d44b7897f030e27cc20a8191134a0b1c59c878319ea27ba0c8c295136a25bc4bf8205030e27cc378875f0d3e064459c91190f0627b44f7852703c222c214ac41512de061c4f9875f038e051c04e8b3922321d043c189ed24da4c244f785270406269434f829512fe1f9447c92990a2e07844f586ef11610a564b7818713e6105404e8b390f0627bc3018741261226945e9825524da071c67e823724de0af42df81250c8e0a543ff88a2813b105416389a5013a09140c84325a34a444204ec41512de27bc2df818713e6180c16389a505661d7c0c8824311f2191c44d88a1113a22d443c809d092e061c4f983250a3a2f82192c69f064a1d7c35c89ed0952149c888840d0e1e2774311873e882b061c93a41918566061c4f9875f12fe06444f78247082a108447c89e9265e27b40f0928f277a1ff20c8c96f0566061c4f9875f12fe180c31281e10b7e06449ad86448fcb189430180ab038233d486791150a8226d40479348852f1dfca0341918d3e07840c880ab052e23e43fd8247113a27bc31294028833139c893817a8393186c6b84187838e061c1a08521224e45fa0c3c1c706820acc3bc82c7276e26944f883250d3e061c121824511f227bc3b385bf083227b40e484970d9a22e444e864b0c46103c4ee4419a0e6274420c840d13b9106629387670c4624bc32584f1113222143748728830f22cc4bf8779038e0d0420c89b512de081416389a503c24edc4f882b3030e23e412389ef0b7e1894116c22f0fca1f440ff418792fe10644da896f040a078434f82b3015608b43f287e90ff221e414b818722fe13c428f89ed0ed215028bfc4e7030522ce4bf8779038e0d0420c89b512de081416389a503c24edc4f8869f0566023c06c88b311f135c6290872c916702ac11687e50fd21fe43d78297030e03123f5c5210305021610980852661106637e92111ae249a4393441593e6106494e84970f062ce4159875f048a25fc12388f9015625bc0e38533058e269434f81e10fd626d48bf87fb0fee1f9c45993bf0d9a27742e1841513a145fe0a38293052e095409282ef05d649bc382917688331e0c59c82b313e61d7c122897f048e23e4055896f038e0ca435c9413058e269434f81e1083226d43f5c303040a1bc411687e50fc61fe44019261052d1066055814708321d2c93682ef04060954116862ba6860a4a20cc147015614cc3158419040645dc11681b50fca04948bf4419828e359c055926d22760bac37491d504aa1fac14989dd0ffa10641ba887913da) (ReplayFast.packedGroup 6 0x12f288ac6ab055d43be3a58728a18715141fc50c1883a1312838c5c3057a41ca820c57b099a164489250278382450a7c3c783167136660cc82f09b2b0bac17681990e82434a6c7c6fd0e51064618881908fbf11743ef4d7b8eda188c44488790e1d35a635586e09ac706ec09d81689823024c6084d5583521d7268cc65d04a5343e0a382ea93d727ac9d74d03a04e0e2c8194cfda1e2339a67ac41b0a45064e12f82ab05521d2c0c94cdf9ce2088c7b54cc98afe222a65cc57f04421824879888a996f1d2c3a086e098f71dcc3704c7589924af2628c41f04a5311e3a58726987b18a497340c583820312603c1c124c61502601d0c309a5125625e8ccf09292f9e15081f297a707048d34b318c064a6a54dc19921a512e625c8be0951b071c1a04a378c46471a512c0ad0c4649124f5c8770f5a48aa4e1c4ab26b925fe0d1819b02fd236e0ce824091730e4c820472f81721cba0a1c143022a05fa391c67b0875137e3ae84df09151c8639187210eb922d64c684ab132d15462a883d091671a7c60348b18a0606f48c9480b81120d3a402c5eb0bda1d723ffc10121891ff6363906c8ff748e43f4c46108ba3c423f2c77918e91f7e2238ff48f63116479447ab88d211747a6474988c23caa21cc43908ba1cfe2348f4a88730a2439f434d805a0d62096c34d06ee04b421c473f88ba403a21cc491087215ca399c09d1385082e16d8b3104151c3e0de84f70a810e768e1887510620e72374c1c124991a868c3810c8d2b25ac315c06311d5174635a91ec8b2f135c9a0425785fe095c92a8805249116562c390fc8a7b08a465644d5880a172a245c67708810c7e2b685670ba10a3e33185d884ef135c220421b88d2407a103c5010641078e10f860d107e442a0d8d34521cd067e0cf912117ed067e0d88cdf043631ec103808f03c6366495c8cc90656067c0d3832f1a3205ec0af82db146e28920d8c277035a06c43a4819f034e0cb43ab8329050633ec37088ae84ef086c63d8207011e0d4c0cf81a71a3205ec13b815f19be32e47a08281146109de0f18d991a324ae466482db043631ec103808f0656067c0d38d1902f609da10dc1e31b32494c10381e31b324ae46648d19043a311c66f82db05a206b419581b1033e069c196828919f60a3c546420783c636648c78c3c83cf038422041e588c62f320f1c1e508a235ec65c8cdf08d231ec07b84631b1e17ec16881ad0ea206c43a4819f034e1c9c68c81e3187a3144838817919920a2416d8cfb051e2a6a0f1c1e508a235ec68c87191972337c2bf822303c635a496a8cc9165e20fc66841e383ca11a463d84511af6346411187190ea217ec3a487271972337c0f3866f06860b440d681b1033e069c19685e103c60a2467d828f135d079e13c8d1883cb15fc1a1832b065e0794664821b1ad217846288c3d005632cc03b88191046207c85387b911520f4c64f83fb040e31ec0f382811a31079e2f082d103ce337c65c8d7b01d2043a0f3c7ed03a219bc073887f0f12079c12d420785a207445f3831f0076311c66f866f10fe16642c985970b2a35546ca8d6d1806010c00780ef027e081c34a86970ebe1c3438b91fb1111081e2c3827303b9079610381e51af50a562b78440840f32e466f866f0bc615fc1a182d103a2081c61e8fff1b2a164c1f2856110321fc41ae90991a31081e65c8cdf225a0b6c68c41e5840e337c337842901de0a540f28cb31f6230f20f2c5e30afe0d0c16881d11032428443f85931b2a3ffc61e8075195a07940158788840f178c2bf835306860b440e88c471972081c63d8d7b005601d465980e90cda20643c490a110fe079465642959af619b422881ad0eae12442b182950b0e365214ac57f06860b442c983e5103200341aa8c03070e0e2c95f8d54852744f489583f884ab19e41384247847607c2064c48b0709030e06181890191064e0d182ee83231d9409d84fd1821052e2a0922f09a902760c989ef04aa0a54149814b11f225bc04e89530126091c4f6819113e21dfc0dc80ab24121eac3d690df10ee150429e8733092e08cc95781e113490a5614a824713da064c4f7819113e21dfc04e895309e213dc9b54295829623e44b7809d12a6024c12389ed032627bc4f9926508222772149c1930cc627ba123c193084227ba0c9c96f029643bc0a588f9013a254c04981b9048e27cc3018ccd13da48840c94247829623e404e8953012606444f881b9048e27b428d841b081e2f844e889dd092e12d42e0806313d203243d891b0848f06444f8877f013a254c12384f109ee27ac37d8725013a254c12384f713d61bec298814b11f2024c0c889f10efe0ca446d85fb0c2a187491493b913ba18e43ae4247829623e404e8953032227c43bf91c1060226d437e872907e21c9a0c8c14b11f202744a9896f0126091c4f7829313da16fc14a892f0cea27740318190852b091c4f7814b11f225bc04e8953052627b466689f30ef2024c27884f713d60a5437d920a882b02b486b4293829623e44b7824713de02744a980930372103c20d89dd13a202b431180c52182485a123c14b11f202744a9896f012606e421089ed048e21dc3d6920904ab09144bf42478ed250442a04193883627420a5c96f0486052c4f88193040602744a9897f040a26d4123913b13de27ac3b386250c5609544f984150632)) (q (ReplayFast.packedGroup 6 0xffc15d874f0e8e14bc2988a1c8a9f0d0c1a28d2c87cf15ec6824047981e083c1408047185209cc89340478a6214cc5df8b4b18b24adc607820f0502345c22a80e90cda0d2404a85790a9e09cc0148047197e074c03a83e710fe1f2c40c8797264e2fd489592a51a1632cc69443e787fe0aec2f185e91a520f9c6894047981e083c1408273008e44ac68540478a6214cc5df8b4b18b24adc607820f0502236468980770052345c04a857904e6341402388d117e9011e6078095264e20642988533177e2d2c62c92b7181e083c1408d1701d20d24139878903a2011c14c8235230531666328cd7050231625dfcbbf04e633ac1408c5d2226083a672c01d0431319613c827b18c933761c78b6298f30ffc1f582ba98cb2efc6758c650b2a083a607c27302452efe1398bbf04fe09f48898c6497af00440f84bbf84fe083a5dcc22125d12ea613d9178899f429c42584ce96cf196c1124b6581ce1c925b1c46d15964b349534b4f857e26fa5a6c5a10ba92d2e2ca8c0e8b8b153c2e24a0194020d3a5a4c65b21c92c9601686a0963f00b40888ad3a2460d5a565c46d0f1510d6303800b08692b06337939294e71a5c2ac909c94d309ec9d34a67a562335a4efc57b005a0d72392d0cb005a27f2225c01127d10ffe3a3874f09e2112c1ff87248897112c5348a6713bd29a62978531242229a427984f914ed29a6298852f242229cc27f8a7087ff29a42268ac125ee119c1ff4ac188c60fb469b4a6988964c42533c44b0a5e14c453391db14d1299e297853114cd24e605686230c06433a1ffc939041e11342318c7918d60ee41ff493988b231fa498c41d04a51796333866d0cde454466e444b8a624c342f2844b12622b2427a8ac0926313fc2798ad2889706a427881a1030205fc051930d0bca2ee4225808f253214c429a893909fe13cc24c8ba9126207040568b1f164a2b2c2a14b258ed21dc45eb93b716cd2c7e3a781a90a622c9c17d8b1f169d24e60d484f1034206040bf930d0bca112c49c84f513e52c7e85182ee959721dc3d680c492731d3c3a381a90a622efc18a830f06062c7c5b18d671691112e97b85311a2e0fbc1f183f51a16344c694844b099233922f2c1a909e206840c0852f0a621794565893907de0f8c68594031a252b2e29785330a622b2c567842b158524e698685e5127213c40d081a902fe1d3c2978315061e0c0c59284c909f2501c5a588d924d92c963a787470a5e06a42988b2516ca2d346b3d1af1672359c91745e5a61a13c40d081a902fe4bdc0c0852f1a2e502c1f783e307ea34dc2f2871d08c62f0aa05c52f0a621c6c5ea54078e36344a49cc52f0a6614c45e88bd508562f0a498c93109fe24e2986c4f1034206a40c0874f0e8e4c32a01c4c908962eea9e2c6dd17f54c9e0218045016d3366336866f1a6e4c3c66c514388821bdc3944d5b8022158c1c04a9b858e2a6c99382ad0e82450a30cc77f2286356a309c6130c3215ca9e0c53126721dcc37d87250eba4efe30a861d26054dc61669370979f004c5e753bd805e48da9dccf7319554eb60168356a73f19bc2be87190bc61a5c45290a10fda082a9ccc0e908a610ca9c9c58108c61c5c62dcc5b113d4e3689d8270a40f024c903538b8d521b829b5c76d0c95421e597908725794d763de93c49d6b0e2475a535b8b06187a9abc96f272625ca02ac05900a94c162e685c90ae5054e0a98707260913ae0a9870709d610fc17748c78126231a984c08b0bf2085a948d30904be04ac948534f877a12f29a4c3f503054d161869134a32307048c8482d905a0dba9a1c6fb0e4d06c60d885cb20ed4cc63a987450dbd1c0e01e92188b47168c9cf4017802e1c0a0a6c0170299350600b8d40a447005c911532f802e4eb2983c017260d4c0e00b93b8a5ff005c9e051f3802e47ca2e3c0170b8d18c600b8630a517005c945523b802e48ea0a7c017029d447600b911ca213005c88450d5802e4352095c017025504be00b812e803f005c00f4573802e15ca460c7170c15225613f87b5021d1e9646087170f4a1ea445488950d2e15642af52bf98162b945c252b9875a1752924c0e70cde2b8a059c0b31a4935560d38d5496630c0c5985071858a492234fc69f20e14abe13c92fe8253127c09440c98b4e03228ebc6fb23ad07962c081e499c7070c671529b8066076a3c0c52f0f012dbe3b88b6e850b03d414240b5802e02d23e1c3050f8545c60de9170a3c314ac8f052918e960ac293bc57f0c09144e3bb851290cb13dc43252758df6445a0f1c5e903c520d60e38834a39302b48e451b58c464d5a199d34f236a0cca934c42104a5498e311938ca4c306fc9cc52558c46070c9bc524d8cc6174a598c761166118ce3198240a49316fc5bd51af858e2ce2322c2050c4a46bc3224a9b8e961d0c54d82eea3f711f48584b7b8386188c8fd424b846a092a5bccb9314b213f45c54b3388ca114c804425796f62d145c18b7904ae2cca579c19d15e5491600a8440a473140c190522fa0f60bba914c1fb1d9d485e01388cca42313ec282850117a924960de81bb03722492905c4c5195547ee3b79302a3ef47dc70e8393204147de1c6838b1c5147b61c98ff0a363383c1c58e18a0030e341cc9000a34b102c21351938efe434a8c3cfa1097a1b8a8bfc7730dbd450e0cd90d29f4b0e647d2512d8846) (ReplayFast.packedGroup 6 0x27163bf89c4a04b015c0f64e5fa38a10ea6ddce5f1b760e649a94fa59c8e41741cc906c9f331dcc2444f4383ae07640088c6a9e630fc45f04f25892e4cca75ac4cd03e5397e7538eb1072636e271fc2a1041d387e23489d29bf715bc10c4df5872a3ad26e9c4c51f4212f2072c0e50e651ff694287fc9b433d4c79683991bbd363633b8d7d81f645226bdce5908a2397a6b6ce950d8a3a626b3c46708d23fe26abc4631e15352e5e08bc70a0629b253aca7d09fe29d269dc46908ce416269bcd371e5637741c68f329a6f34dc1cc838b1ba534de6e883931e4113b67988f29071a376a0a6c14d09d917d62fa820e9a6715945db4d318ece1da45c74d2d8a6a41ea694c6d30db2083a59bcb370aca3ec2691c67d0e11345e9dd83630bda3172689c3191399342e86a8c4a9a0b4ce498b4cd799ae1b1c364903299f733ec810838f202d33ee1c48395205133e66d0811099e7419c678cd8d1c720e2c71f4ceb9f3233ac7d28df499d70e2c1c68dfa99d34c0c36f4ce181262922429d1f710a6405a66dceb9264a3ab266cd3771d31335e7f686c51fd132fe394874b0b5a4352654cc4b0e9645fa653c07f0149324e1a28347204931fe35b875c98f3162498a4c6b8ac607ca5f3c5a917cd31963638ea298bb1a7430f4c5983be0b4429a82a50eba15ca350c6b502661a849454c4b8ee61c9a620c1f3244604ac0da4c3b8e961d0436f4485987612145244c3b861e0c3452f417182ee05c40da4853a0520e6470f484588fa40ba39bc4c50ff51a7698183c8890b0c645af4477890a0dfa23ac0f5003d035e3b484ab0d3a2112065c0d7019606d20c6c87510e2214c42f847508ee1cdc0c684d2916b22d44cd4c338036110a1edc01707b530be8e882708ea31d442764c29825e123a60fd3d709592ffe42e84ac959b14d41364abf8cde4afa272c4e5150317d41a744e389c63552174c2e9043104a65668ab7157e2a0456c81291529220e00b84ec886b15f42f08347099219b444185611076213c21a4bf58052348c6764acb88da03a433692cf15950f660a683d901192fc61ec84e894af140c27a8a5697cb0bd48024bbfa2764d0254dc25f15352ef605a8240975308d49844ba1874e47ea02bc05700a606d25c4c66d27312d2e1f5902288b7116c4a94ad3a0ee10fa533c27b1a651e562348ad30f29287600e811e93d305b40da49d39e8611342318f24938b1aac86e4995815a188c8cd4993838e4612443c583223a4d9a02ac3ab077e124a002c00500a9206e0029236900b00149de45a3800a168a3c6c00527911d76002880489bf001426f448b800a122a390c0050e411d5600290ba810b00140424255800a095231bc0050c6d1d1e002935e8d7700149e346a1800a40fa33bc0050ced19e600293a08bcb001497a4489800a12222e2c0051951157600291288a9f00146744535800a19e2299c00524dd03ee00280fa8a63001491d452f800a2e22292c00522011336002914e87ff001488243c9800a44221b1c00521790aee00290ac841f00143ae41b5800a06d20d0c2c5094e0f22072c9c70932271205bc00500aa0e0204ac00b0006025a023c0e502b20442002c52f016e00141c3836306a614d429981a1245a355c2ae854e800b02dc0d0820f0a5e0eac1e08d57012a14946be804707fe0aec00283f31881011e1b184510af61334411881f0f7222a40234525816e14bc97b852518fd14be10783bf0341011e1b18469005a011c1ff82bb0a5e14c4863888726c9153e65780948a4b0d8c98781a919c1083e8d081a0816f06846578095016e1794237846d06c60e241078461099a208c40f881b0f7222a43c68a1d0a9e083c04a84970e8e1d5436e836308c200b42bd80470a5e149429885350d8a4d442e2866b0cce1aec5f28ba117822ef46bd86a08d770d8c230802d008e14cc298930f08860384088815f14cd153e61d930f2592307a05bc3ff057602dc2a783f31865153e64981a0816f1aec0d08c93012a02dc1b183950af600ac2a7835b03f233cc40f88a9000a125c02387470eaa1b7436292c913360a0c66d46bb995e06822f2c53313d2153e1b183530bc90d8e63c81a101ba0d8c69d8a1d185e06841df930b1a5a153c66c83ff057614bc29a8427009e0f7c1f8863d194e34c46a581d10b3215f42f0887f111a1aec87f48578ada159c2ea4363892e1d1c29785330eaa0d8c9e24851815a46421b1c5e5034214cc29a8d6d1a5a0f044e889e90a5e14d424f8363173d1e5e2cc887e8e9f159c2e945e588c21174223932318d506ce24c89d2835f188c97341a98b022ea20d0c52f0a6606bc9a787970342011c3a787470a5e14cc0d487550a621b844cd8bfb132226544cb8993169621446be8989261e0bba0d7c1a10f2e011c3a38755012a1b7c5ff8c4b133506863cb81a1035e06cc299852f097e2fec63f853105164adc6be8455272a1cca0d9c1af03421e5c42b41af8eaa1e5c3a386df0dc214bc299934e83431e5c02387470a5e14cc3aa853117e2068425e84bf070e1ae436f83b919e2009c0d78c5d26a2199c336843b19f106be02392f7050e33e42f2936e83431e5c0d981af0e8e14bc29981a103521d543708bfb19f52d2e02385330a6226444ca842b13251e5e5a58bbf143a1e5a5dfc3ff07e20aea50ec3ff07e60aea46cc3bd0bb11e5e0d081a902f6))) (q (q (ReplayFast.packedGroup 6 0x1f941375419810217ce11c85f2a82f105c1295415816218caa09c6a926ad502e78493e990222274a0553d78efe314245ad3b327d222d44cd9407282a170c9eb8425279e504a9ebc99b282a170c03688b50bb239149eb93cea7d34ecca0b93e9280d505e9d984a8a82b2764161898c891f431483f848d091e16a430754138cc63912a08c4a51321502e3018646a80f03440ec5403a8060e6c1cb91211ff5500e70c9121072a38329f4d3e92805471e31291c6a8070b0ca0189d900c6240aa01c27f14c637629f5c9770586258a9f4c4250bb201b416189d91412170472293d783ee090c5eb8f7aa7731dfc9dc53c99c2e1c5c70d53c78b0a4f162cf85d4a77b26ac30189aea0a302c482853bb8386188c9a653b98ef6094a072c6a901c94ece09186e2a75b03e413753a79b7e389410e8df6a743198c3714931a34203744984fd781ce03a47eb539f88ba1ec2908c56f24212d6e5ae85bf16b54e6630d8252a6ef00c40ba816f10352b165b5860315492ae65628ab915462dec561536f8b06172462e536588ba111c80d5301a59e3abc0b18e58a59f05940af8f28a313501429150bd834642f2358c6b113352c36016918881f303e498042bb8576047a4e9cb0d08ce274a5bccab50b7e2aca135c4e301b503f607e80f916f209aa8d5c99b0b8616fc5894da59b4a314c8d545f58ef24b3a2f8c5f10be90a5614a834e8f4b119c3d2535f8a2210f25a7cb4f13194d4e2448eb4a69f0c641868b08a66b12241674987857e1cca358c2bd130d0cb619686ab0eb9193632686b0a667170c2e08b6ca3fb1ce48fe53278ee633a2992d30318f54ade95b8a9ea4f31df493c53238ee61ca215cc2b9135d4c868ea8bfa9d6f3adc0af8f48a5ef45247a04b6588d22d924d3c4dd07f10396072928c8ad72f3c1a844998ad615942ea41b393aa06cc4e840e581ca489415c8499134d416e97b89688e7f1cfc82d531d8a0213fc52f43af80a20ebc9ef46dd8e961d0436e46318ea61d34340863090a32af44288ad68e9f15b43a7528d934a1cca92dd17f272d48462b3861e94f317042e18a78a357119c82f5155802a4552846c5bf148921be437908d257942f60cd817a96cb09ec5b248c7861a231a514c279273d28565148a14944742f45114a29860e28a269dc4611a7534162128d048f2b00b43ca40478052011a6c7c46527592fc63b791aa97734cbc9d94a6988d229a2380c02b17710bb638082ec8ebf1d9c3af415182a22fc233ec7791b1d18661658618819319f4908405980b20322168c1df05a148fe013923e8fa70af43e951a98ece4a3265cc5e3197101e60e98078a0f31d9c8d44c11861a304282cc6b520f13c9e182925a8bcb17ac2f247b19e4e11843d849fd805a27f41ab4ee388d23b8a793d05908ce3c9a7e4d01d1f3a41749cf8fc8855b271c15f8996825704ac1564bdb97b6175a988c56b003207c215ac9c7132e0ad44d4530181fa06d2176c26705d9269615c89a4967f1dec36f4afb9fda382c1cc8fe494674c045198b0505fa2cfa519ca3306122bea980ca4d146629021edc67707b5414e9a181549c3f4c1c3934b0d9c3e414c4e9425784ae2c3206dc0fb0915033606d80cd036928465458a1115092a0e54e8a829447288c9808aa8a4f749ec552530f80764faa891c1ef224607b2986cab1241e2a7a95fd2bf12d1127e24b8cab093d4c2e37e8538a61314cc10c449f893e25ca97bc2b912c94bd64b7931d12e54ba61b0910694230c4450852e38dfa1c9a967c6fb041d4b369078972a4f749ec56c52bf92f20c444a152b7956e0c4450c4a2386160c24511449f92d6127c4b852a7a54e38a40fb8f6ea54f07f40fc8de2a54b11a422a901aa4ff25dc16289689b3b36744bb44cd83be07bc168c2d1099949be2e88f73189949b69dc85d095932b0c93f8ac8a47726fc16289d8a46f408478e81a91f7d48c68108e1d03f63da23a8c1a70ea128ae85e8a2b061e28d2917c301145548b621f8f40a4230b9c07e827094530bd41868a289fd33fa474a821d1f1d47ee2818a54939726040f089a88d770aec08d46b18d761ac42b9406d80da0afc16189ca80db47ec4cd4035806a01b28fdc2c513152de619581b494af2de452b933514bd47de15782b105060b5a8edc011003248c40ed519b8ac615ac99081da9eaf07ec7ab517984423e5a5ebc1d903ae158c5eb51099cee087c74650dd88ba353a529c5f70429291e86e8a4714760c0c5294e79843e39e25a2cb4516ae2f945be47578ef61b743ab910888ef001423b81b4a2131dec36e83a5221145b635a8133055e0a0c2e84e759d8237140fd8e749cd3088c10f8e7d1b6207ec7345151a0463c7c0d48fc0a29f408c7158399207539f6111821f1cf944a61be837f2247158c9714f939ee238ac0fd903a9f173e2c111821d1f253e2e7f782211f1544766dd8ceb044233ca889cdbb19e6088c42951098e9619e2882c5d10b9632aa880c1330d6a097c1584a4785ea0c3c52350dd861a0c641808b428e4f1dd439350bd860e0c4c18a8a52998b119c71a472588d21c921bcc087043104b61bc812d19891c163828701260942ee2c1907a97b745b494a46cd8ece1b323afc7690ebe2f6a856cf4101391ffe3ff90e6835b1d5c0d68492a1473ff470d838d200541ee3ae861e8b5b16b42b950678cee452281fc6c71d71) (ReplayFast.packedGroup 6 0x32dc9b0828b07920d6c3bf822f0dc212241269303042209521adc37726c20f24078842f056e0a2c84980130166094c20f84990432097c1ad43c987ee1dfc11790d311b609321bbc5870b4217548b986ab0d610d6e8a384a5251903962c18d3f056e03943a7822521ca459c31a859d0b3e1c841f09093085e00541458bfb20ee30bc8ea40e5a2420adc2c186a50bf616bc07880b31a7e172465b936118ba17bc849842f002a0a2c1bb80e506b63d043fd93410d4e44ec523435b8e6627cc187840d06b503969b08cb707923e6407243778bde1dfc869832d1b3209521adc73313de4eec4ee40f181e20adc13984192242500c059837706b60364129809d07e64e7a1adc6e30fbe160422e85f306b60f144ec8445283917ce013802d1b990d6e3d7835b10461ee49fa87ff1146126e111937c86ef1b8c25482b7231e162489086e305160f145fd83770be617bc24d45f3883e0fc41298183215a02749a084a70ff644ec4dd449ba5d6107c8568252883344847ff86330fbe1ebc84980130b0e16bc05984190bb212642ea8cb709364c0c10b859f0c6e1dfc2f98f09101e1f44100839713ae502c4ed45f3937e27344e486032145106684980131ffe18cc3d791210b5e02cc2f98d810432106439687e509e20c8499d48a39e1e3fbc0af810c8fbf3a3c7f282231ff917ce078909300263ffc31987af0be600548908d3f083e094c3bf90ad0dc21aa483346f184220932319c5870c661a962ec8499264a4d6a319c0f1056e424c00a8587051634fc319874f26fe459c2e982250b3a167c5fd8721091a41dc1f0827123a24d02319c5871a7e32dc9b085c918ba17bc35286f10efe08bc869824d033a18ca378c249282a094a352cd3f212600449eb9352888b275c2df89d8883338ec20c89f328161cca20cc4a70d4a180c50640f19a7e0adc139842f0de24484143803b2806076c8b18565114622d420c8081176e45dc078811502e614cc5fd8131003d106615b8273085e448414394030076458c05986f1114622d42228419130e26a2222c4a70d4a1f7c71d91f10c061cb45064419888a087c20c49a99f2237bc0fd8f54930f0adc2179121050e1bc419948b59d3236d47478e7f0d8a4372451c8a30d4a088c22e8fe49147111411184188fff3a646da81fb1cd507d68b5824b046a2a6c8ed81f48f5f3e2c8848e9a8de310bc37140f1a5de426c07980f10196490234cc9d70c06276a349c0f904e11a1601e93a4893731ec3b98c4687ef094c1fb8248888b3f947058cd71a9e3eba20cd2851c361a4c7fe41678c062e4a059c0b302ce1b24502416782ce02cc15b8a03140a16fc8908ffb087227b21fbc0cf04810cce2548bfb078a439c83f41b7903e1b145ff41678166161c8b382b702ce281415e89a922da2fea0b3c0b30bb244842c385d30b3e459c849803b1ffe059c1c38d3f056e09cc50281b70666281c7b38e9b1e1e400c3528e1b1ffa01243428c83164906de2cf859d0e9e17645fd91d50df606dc2e243339406180c50341b78ef231420b3c0b30e9e176411290e50b3a167c1f08bfb22ba47540d191d681671b8c69f82b70b5e10645018a070c060ccc4f686f107ee2754890849b13ee191c45188150d3211140b393b7138e489418791cd20ee32ac8738d75036e338c0f480b302924d020b3c46102cd1a662d789ed056e040c0b38645822e424a0b3c6030c8e22843d787c112b20c6428281670d3208bc47f43f78de227b41998419140e280c15b83b50d4e180c4ac83f70632117c81143f78c0616bc4ac83190a0a1a6432289b7153638ac1fb81f71ee11bc64f68419140e34fc15b935b09321bc43ff86a712b20c643f447ffa6b60ed424c46f18b064d6c24c85af076a1a9c90889ed140e280c30189590632141434c877f20f61aa48a693648c8b0c643b086030de219143e189810372090c47f4699938e1d6c8fe934c87ef1d8491290a9138e090c20688ff13c2024c0dc8938866710645038a030c0634fc15b83331c3622d44f686a508c2111c787900b007a1a9c84f4333940e280c30185af24224d6c24c83f70d5210343ae89e10efe188c4e3830f06650fde2c189ed0ffe45343ef83f70d3122d64ea839707223ff49e390028d4f4edc62846a588ba3ff2349d36d0cde3eca20ccc7b0d5227dc20c89d5093627b220cc2b718f61aac35386a526c217349828693244a271c9b88419049a067468585ef22e60902349cc7b0e96312c63d86a50b9a1aa43a589ed0d261ffe8908f07229200540ed46938d2645343ef46b1a7ae1b8234cc45927391a4e1fb93228aa71a642a98692856f0adc20e88b4856f4ecc15b93eb258a501a161c4f525264644438818f10be465215bd3b3116a0adc4cd8999132e16fc89081d703b2298c00a85670ffe01b435890ad058645223ffc12303b2449ca0f9406858735d49c88cab0486263c1b0841511d90ade9d982b70ffe0b0c50447ff856e4ecc71d9406856f4ecc45a941b00da0b0c15b8a05135a44840eb81d90246298c00880150ac6159c2c483c5215a50844818987141a1ffc8a454218486105c6ba8384930f0c549278986a8374ecc45a9407224e0764091941f2836107ca109423951a094aa10c95d226e0c4c746541f8b1216fca0ed2851d32088c66b541ba24207642c49407276628343018ffd08ba27c23ffd0e70ffe)) (q (ReplayFast.packedGroup 6 0xaa2370d0f306b11ade29a828a8583265c16089c68d6709e41408eea85830b0450246b1837223fa353c1c1037a23a2319d13712ba2834481863314091a961808b548d430c641818a448c6b43cc93b4633a4ca27922d3c49700b1128633b843a891f266c253899688af170456d42b9857227321adc5f70e11016602c842306b510562e584568793106c2ec435b80b24464934434b9dba395c1108f1e83eb12840fa42b7873638b20fac217078903960f4824880b3016407286e280b307d415b80e500b20d2c93f912104a6107c1ad434b83ea0adc0728059055244841a58975082a391434a8243079110562e08b7886b738548078ff707322de21a5c0e503ea44841548569078a16ac8c69421056e01644ba88eb06b60d2a0fac2b700b207d462892f483eb039402c81f50efe504c372435b86c20dd44bb85bf12e610544b642b781ca1b8c1ad84250c7a039402c82b7091e49fc70a80d10d2a0e1c15491211f6208447fb8e951f1e197465c9010891f0d6c0728059048a1074154912107933dcc6d5896a86b7039402c81f528264222196c1fb1ecd039607283c9065a160c20f86a481cb0cb41e4848f01ca067c9b08cb704a61dfc244917306b5123e1e480e5033e0cb424783c9083e1762247d0e50b0618d46c0899f044a094c1268779068217140ce86fd0482086400990928793196c196d12107920394247841301ca0f2424780d90cc601642d7832c891f198c24c85d900b20adc34a8253049a109c71993b7082e1cbc1ef83d71c8610bc2c38dd9264a119456444178b3e4e1a1e4c40d1ffe01642d780e52242198c196c97312ea25b43b686230c9643a445042c584d606d2072c05925ea0ed402c92f5085e039402c85af03ea4d5c1d493ab1956066c8c9825320b6105c55c845d08c23c020fac0592589039602c92c50b9e4bd202cc1f50dc60b140fa80e500b2067c2c1936107921a949b7917327ae0cb21e4c05901ca07d4162819f06b74d842c183c90d4a17bc9b742c583ea1b8c15b82c5042201647ff8332858b01641548059058a3ffc24742c5a0223ffc3c841f5856e0d6c10881f5058a01649d38fe903fa146675c9033043a3e9a22bd07706fa32642d382ae86b7016416282a883eb0fd415b8059058a07d41ad821106650d6e02c8f650c660d6c66f81fb1b7e088c712435b9d72088c81942a986b63d920fac0e500b20b1415b8fb101a2158c1ad81f50552115c0fe8df7043e389222bcfa7043e40ca1adc45706b6379a162c0e500b2067c2ec937f2126161c00991670ba60b14112841f049a094c1a08779033a17149858240858b01640728fff0b0e0b148b38059091f123c28c82230c67391c0fb8f7c8a3338940fb8f6a891f36fc0fb8e70858b3a5487d901084bf18e416240e5a742016415b825f01ca084432e833281cb1974072445783f207dc722435b83fa07dc7bd40e584be198c02c82b7083a0ccc8908f6501ca336c7d28223266d0396212923b0f06091459c8c1715360394130425f8cc644842128059033e0adc7d880390ac6034412f841d06b6092491d88af1b5607a485886b50d424a2c04f81ce86b710943c1824516720d7c0f842a9a0da07f4723425f80b23ec40688563231e198c89082b7083a0d6c33282a91b56097a154c6650cae115c59c8249115e0aa41204457884a0d7c1bbc4110701097e047842524762ce41f984110e5a097a1adcfb10aca00e4212808100e208647c39291115d0cce199835b1f52087481a435b844608847ca43339cf63aec10f8e9e858b02e412042ab88220df2154d0770356438c35982ae81cb039489b42a39252024c52c42618ffe02ce6d781fd03ee39ca02cc05901661074254425f91ea253c4ea89cf24ca276a108c235085a092454d82152622084a078c1eb18b1039615e89a081671b8c331805981ca1b8c108837704220adc02c828b04c2098c12f912101ca1b8c07880b31a7e0a9415184a917f645741e28569091e4d041559421058a0aa40e38149192a05fa154c09d094e0aa2162d0e10be90aae99d82c516821fa44f842a9941a28244ae8ccd1205016610880e50dc60adc199907722420a1c89c82ab05520f143a1819b00b2434ca0b421181ca1b8c07882b7115e1ac4108912108ae0a2c28c90ad013a1b8465a9341227631e41ad4519851642b465a93410a2a19f222bc0e5042203c437186b1115e00ec0ed916308ae1b846f544578ace1b8c396834118aa14640cd849117f5084607880e50dc61ac445782b720fe0ccc1459121078a44e42478cb5042210b42d14211a24241fc10886e108ad168e1a0819922810cce07286e3056e44841438332885b08d42164457a50a33cc4ec441993420af44ec435b9f021eac71c4217841e168c35b4211a72e064e8b7916281cb3ffc1ad82110e9e03c415b84192126161c21780150ba60a2c2ce80e51326071c0bd827103460aba072c0f101ca0d6c89082110bb20adc2179093002610646c085af016618cc10c821703261f9412186b1081a115c27886a70c06257c973862313cd115e35884570dc3180c9de82bd1419115e353809d08ae1ec2358ca09057a26aa353c32512060af4477463384220d6c2c385d30b3e167415b842f0516424c00a874f17f64c8483b938c883322bc1bbd07717f50d6e108858722cd08461bb9093002a10bc2c38d3f056e) (q (ReplayFast.packedGroup 6 0x292254bcceb043a36ea51ec7e520a528ae11e8e3e810f021c1718dfb2759288e2c08a218af215f48314a1fa67a2922176d09505d9285e2be860d21e6432a508ca2314562842407c80f17fe297c1818a3c901f203c55b4a139e122e4222bcb790b86115a507ca0f1432287c51088b314250bf654b82fd142d3d56858824104be4bf27a2cf571be12db64299236947740ec1408f5294031c64679408981fe0222270ca3b1509022604484e114011a3e2bc868e96b70ffc2ec4a7d94fa483c5ad42ed85da15ca5add33316b529f67848a7d16d93c262e185bf171d3bae7d38a291fb51e962be87a49d7b40cc7128ebb83f63daa347c6c50d1d24e6940893894fb17045c84119a6ee0462412c825053a5012352cfb504f63c42350c6a10d4a29f273cce791d6539d67348ebb043a39d275dcfad1eb607ec6fe4e6b9cd63a8a755c02b1b592b362bd8354849f0ca41274a2ba69e28aa195c32b15993a6e764827b1eb93a5613c82811d8939ee8ef865d1a07340c736c2cd04a539ae6db81fb1cd938162f4820c98ff0ca41638c7e8ebb22d497745ed9c6248a45aa42178bda085c3ae4d038cba07d264cc343068a40f260dcc1b1299113e2278ff4974b149c295852d17492f7e24b939e81e703cca004a29843e28a25a1c76d233d2a765a18a9c8ec714dc3b14acf8cc6326249fc7652785139604484e4825b159c096482d837246623fec345105910d622684348fbb14549e045f584f64922243c3452081089615987fc83eb0fb43ee8bdf22c600541f885891ce6094c3ee833d01e234fc0fa8d130bea122c85641f5a2c600443ee91df24fa162412982c7067a03c469f9211044a41ec9b383c503ea121c856493995b22b3c27e8a1e8fbb03c493e80588c8722a42a94227a3a21bec9238538826b340c2b3914c81e3106c1fa83bd074e0efc1d983f1081a162412983291cd6477c24b85fb1ce6458c12684790022004c00a8e051cf6370407882270ef2344c2fa867d197e09540aa823b05160cec0da8135090218ce4e9809c844f125c8ef8e6b04a6162420683f1074e0ef41fa84790bf60efc7028e7b1b8203c43ee863305661d7c113864281e3093473985fb058e0a2c07887dd9cf618cc3af82270fba07f4482890111fe140c9aa47dd9bee0c6449f893c844f024c0dc8227140e278449c8a02844f024c6a5887310ee1f743d6822724560c644f340f18ef203c465f4e059c0a39ea65fc779197d39ee4ac86a712b628dc4a84e0591d625b44ba8e0512e502360d181ab011939ce9ac93169ce337dc0b281631ca939ae8c784791c870fc40c14c6598ca3a320c0d223030128ee1898a1505f628ea716ce271eda07ec81b4b43860e0bec18a8b429c0b06e451b4df79dfe3fac0b08e8c81e308f40784de9a1ce12fa6f3c51d0305376624984429b7b4b344b44daf968a083a127c32f049d0b9e31c80b905cd2f661d3872e950b285457a922f1509123e247899096db2f649078b6c9b0f11447094ab99b7211446de475195724b4207cc0f904d10f6e2b6875107b507b683f872f03d9340e97981491b0d33ee67d8d032039321600a8c6798ce15b46424d998d520d426bdc4671af501a600a8068858b120423f82c486570cac1344cb796fe16fc5c049418716381208fc11f030524fe4a0890b127e32dc6a54643920232dc3218d4b837a150a53acd4b14ea14042828bdc8c8724b431186429b1310ec7a046498ece192208fc11f01e6060259ec6c50d212c0e0b7844a95ef2bdc57f82f71459292e5818b3d05fa292a6c3d14d25e615b44414d7b88c63c426bac1a5033a05ea6aacd8916ad2f7e2c490fc968f0a6c14e82e785ce35540da45a5a53e169499f8a5e8b4b0c5c17e8b4683db3dcc0f685a500a6102a3b1c75f0ec61db45ef42f385e628f26abc6c51f7d353e07c82549a271d0c8774d0b883612fa535c4db0e8d29862c193c482df05d40b781b4943b174464190c4923b004c50e4643923a190c49d408d811a04ba394d0d50e510b9e0da82e7275924265358a4b121249845304ce588fa1282391c6fb0e45338e0af8ebc99c319dc8a64cdf96060c84590421b84363c6a323c5bf0c8d33760a484e899b70f848d24cb78b7e46a2064d2d9019132ae37e878c9907320c9a04c99877a42ba641d13b119d03260f7902501920b4262cd01d1ed2405c8108fb519ba406a07ec0fd04d9311e1638930985f097c83f872e977f2efc65a46e182661ad41628c4c8c131b843044bff86020c645a34b55a0aa3d142288f2a85d3021c1744b458bee0b946728254968307e40fe8de895b735ec2348eaa949b274c5a2430da4f60c345b5831914990c36187830d14ed23be0e09206854723bc89a82a29593092432b8240957309fc13a8eec948b32d4383934093e338ac1c6902a937700b40138dce916b00546c34483890622d44a64483861a344a10bc483042d26de66d89b71b860e546dc49b7872e0e6c7584485890a4ada390c721200246c24d4c4630e2e18d20c3c421030d137e23f84de907f20fc87b499f8d562cfa4c3c17f07e605ea477cce112450aa6554920f15b1061e33182a90ef6061a46dc7190e36404a45ac30f12bd0d6e172835a9147088c953480f94320c1454c47ff88d2376231ac635113d1f7e6b38d571e011e468cd83808e433fec8f68e0c8553198c20e85a7098a) (ReplayFast.packedGroup 6 0x16200fcfff224e0a2400f80831f0e0932041c01f049100de0c3824c803f449c08a817302da4aec041853102da449c1448037010605cc95d8115003e015c0c38aef02f10a9e153900908a23fe2153c463089a3fd20bcd127257605b40b9803701064bfc0da812f1a161302041d12702e64aec0b692ff036a05e414380810106343c1538fb1231e15942b3872d0e1230cc66e42a78102449c0b992bb02da4bfc0da828705122bd41208fb10ac6183c87382a70f02094c9db8b3fa23212fa3c0cb3f0f0212fa57ac081224e4bfc08a8289006e08f456449af941a0af44d74ac9953a2ce47c38745177d2a76564825291b7236c7f587171fdd049e01581269517131c9a04699884a1a644b54a83821a3dd49584379976e0de40bd42f5953a2a0c5848a8b05ea2bf2541c70b15060c0c1878af48d9f1b5436790ba9ef3415c22a8f2c9ee3160434b4ad595aa2a9257bcaf71e592d1e29a8b468ec7198c195c587169908260048041041208a40f842d18e961d0c1688762853b1d0c14e832a9ad31dfc1658d689edb2aac6544f558506449a321d0cb04fe190c40f4f318826172a775c15f12853b062d081f10022161c8818c2322cd3aae13f87249ceb0e9c2e54e73988e454a37fc0dd07624bb21b1c59f01ee4aa423e843d0ace1bfca04840706c5179632d85830bca2d2271ec3a709a91f563ea8cac9b130ef402c4d8381ba42fa610c051184103c600980f124cd351e22f839716490eb62c3859f075a360a692d40d1261340e4c989308faf0e1c8d047a381ba4b7a182c0750fae1e8c8788c8d01360c1459748cf919e174267cc35911163aaa65fc3a7098931fe0f4827098df47546c44c5d9eaa1cba5dfcbbd0499147e28f8bbf0e5930f606c8182977f147c5df9348982f30cc0da4bdd881e232a434c86906b92efe28f84790e592e5e95a921b165d171e2e386dc95e3188c3128af095ab250c55d926315a9230e06e80588c931894461864917b9287e0d28147143d2d1e5a380fc96ff159c2b18c6e96ef037401992ec856314cc1584b75827646b25b6c4d901b52bbe9db825295d7109403747598cde039c67c423f847e1d62573c76d236641e2569c03b03960ca415d45e58bca3172556c3a91a492aae9978c4a94731c6474e436980560da4906471f8eca1c7a3f7c57d0fde1fc43f690f10ac2229430285b10d21289e84080c2944b01bc02c4a1b9256024c52e47d38cc623623c8cad3177d1d7e13d8d468a7708d4108923281e30cbc8ef853b084a03c229dd1df049e477c8b180130a720a0c2c493152296068c37e824307e208d4689932323ee0b52127c0f10cba093a078ce7b01e219642f285d926b60b349cc40f181e239ec03744e195563de48324217872e1e42078c3f50cba1d7c10b875f0a92152c0788e7b05123464126823b059a08f489084c1058a1382078c65d0ebe03c410bce7b0a7503c63af854501e2162473940f18ebe15141448d19059a03c41f6840f042e187465f912908fa1386270809c842f0a243af85450a92346416382cd01e2103c1f68183272e48442c48c790ae641ec10b8c7f08fe13843e98a5516e22e0c4938b7f144a2ab23e9ca971a6e36ec429815f14351d7e32e875e8f230e2471e475f9a061d7a3b1c2a103dd1d7e144875f07e20fb468c82cd0952060c75b8a5b0e7e02723afcf311a3114ee68c82cd09890c265b980af15d10a6e38b855315ca42d20ffc2b3084a107c211841303fe0b1c1419121098a44148949083061107fe2098423083e0acc16a81cb048603641419121019e0a6c29d84a903fd14ee89087e5098a305c29d429b8536131429dcf7f1dd507fe8919121084a07fc3af8a5b0fa6080c60b8791280a444c52b8a130ec614ec0de887110ee437c44e8a27242a2dd45bb8603238d289e5738aeb20f22bb23e9ce751eda3d123afd12322423dc460b8791280a444c52b8b6d15de289c52e8a390ebe1f4a577c31917262bbc5cb8c3d16ed1e468ed8790941f39f476041ff884a115c507842503fd3dfe26284a906653df65fd83329ef7131498d84be9d833b0481d821d1f593bae212845725f63baa549d17920751f467c98e6b04423d147cb41ff92e61d8c4b08d4b10ea21dc3e8889d03fe43340f08a929ee339d47cb8f6d9f2639161108e6a9443131472245f59442413c7968fcf1f460d1c2f482db0be93bae819906d0e7e3baa7b5cb73242a2ba250aca15132d3d9e83a913f01093ade7b392831d6d3d9e78c8e9f02c240c27b2cbb10dba4efc6254cab8ee642146558c4a950b00548f44a158386262a14dd0bd010a42f429940878536021c0da4883a3ae4e5c44144e193a615147a042fd942a138417e8a8485634eb41584c33890235f21adc53506b6083a5abc8cb05d52bde0af8eb2955716442cc8f7a94fb30cc1c24a1f86f2090250cc41f0945127650c8ab3153e498c5554309893a2d5c53e873e85e72bdc50f830905e51b368b286cc9eb7483c5954cb790a632da6aac37f23020df253cc0770c0d296e53c8a5d0b7e296a65bcd5516f92f165e28cb69aa741ac8734b81a52e354c5454b5796ae2df45c08b7f20e22dc27abcfe708a23f92784d13b0fca148a71fc72d21a24da26fdcff916663c2a5ffc3eb0e592d065a08e4903ee3dfa561d0d526452a8e561900515452de65bc8a58952f2a5c4294b79a00a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34fc14482230506032c077ce531d8a3ffc7d88efb0aca2edc0bb80cd83f6372a065c1cb0a760a2438c82230afa0a0c13980cd004e4e4c07781e1019607ec72740cb8a7634fc8908b3700723ec404082370aca159c0fd8bb71da650147678ed1226610ec3e2812f019601c20f0c69722f622f2077c28904e603340139393039614ec89087190afa0a0c15980ef1ffe3ec476a8f4f0aca159c5db940503c216647998c5b16aa4f9421c41e1976e0b64040857d03ce2d541f481e10bc23cf2077c28904463994077845d159e3982077d09300260a2411181cb0a76393c06687190afa09cc34b81e7115616644108e5b0ae20eb473040cd8446072c14480cd01de32bc7ff8dac81df34fc1448ddd1cca034c5e78fb102ee357a066c1cb0a764484144871904460a0c13980ef1b5a393c019929b0b2615942b380cd056303745e740cd9a7e0864a0281e715b644cc21d8441025e03348aa41e7868615f434b88a51156315c4108003113d03be1a181cb0a7634fc89082890e3215f414182731f6202042b2856704320b64a0281771b8e164c07781e10bc20f8c6ea41e18686079c57140ef9c62375c34b80ef18ae22920bbc28901a64c7c0a38d2502ee20120e5c28903be15f4141827322423ffc7d881cb0ac6159c0f081d3043e178c7888eed068619bc1588dcf13764e4c78d8309117a206440f887f115215f42db92b086133c441cc83430bc6074c2be87fb08a23c5c1f48f1500f6332440c90a710fe4af41e88591098e0fec53e8f1285633c441a182731ce63b242c983e5114a0814118c3f31e3508162be84630e2e1a5a0f0c28903be3ec42b18fff039644842be828304e63b7476c8edf0e320754337834303c237247398ec30b260f8c77085e10ac222a47b885e526523b8a0f0c28905063b6433791211dbe077c139802727260fcc77241df8bf60d2c10f82231ca1072e78e821f1dcd06266ef8e090f2a38e2092c3171285035e20f8084815f437c3fb888e810b035c042822f019e2b4c05782430826036406e8189024a258a057c243010a0b2c091923317ae108c20980d901ba090c21289d512f6273c4eb896b13421db405781e11b2e19247348f451eb10496890812323be04920c4d1210246075c0ec80110ac60e0409bc853050234da092d23303ae07646ad911c81af2bbc042c423048610940c4898303121094504818906120a3c20980cf01ba072c212832912ea280c4f185c31166149c25587690c5202bc4d580d713f21ad409981b5026e02144ad81bd1a96049443882c721be26648ce831303be131475e4085819e0ca40e58189084a25d414782430a6626e40428205098a3e9a0c4c30908260a3c06780d90486072c19486990b7a1f8425582310c4611ec83c8ae7114222640c481bd10f2212486f840323160d84278889b116608cc0ef851912ca25c44a186b502664c4c8e782b08a3313c428c89492416255244dc4ab0b7a090c4a289610a33090c0e583291ece131428c423192fa12ac5a1862512da228444c89c310f2437c0c481bd231608c44a884f1040a484c4d947e18826278418486990486260483c88a1109211ec05787e1220e0d844e5920b13ed1a661848413048628142e08af126d6228444c884921be26144f280af220e332c8db8361135a482c4fd430993b2275434c8b3d0c8e226486f88a110f2226c3fc85bf084a34c41218309082603645ae93551a9625ec278894f111e2a340c189a1058e494c396469992d610944eb841301b2090c34c89d9139e1db42fd862320f2226c45088990ff2212486f897b111e441c4d083611e4a44848744699851e104c06c80dd04862dcc5c88ae920f2226486f8f6b166a4672184c69906112cd60ef8649843e3912184c9d90826090c2128d31168a36745ae8b73171e2ba418486491b2e228459a884925d23c925aec4251a6225ec4e789d7088a02bc86b8d9706c23c944d04b4593b610944ea89d70c8e228443c918b09fe274259ec42513ad2c0610e8dfc95df0b3411749e981ce19bc943488781b2007a3e2c177186605c2135c1a704d504b62b7812c850b0a1469640838692020a3bbc57f21fd13ee27d8b748b5b02e462e429d8e8216b2123c7530539014e02982468d6306f435843b187622dda326c347193102c621280b082e705cc95d89e88c13125c99044df89be419a2f7c57f0c1109ae0cc826a87b300641ec41ad835a1932113c515044d17962bc8b3c8b5b1d345a2453989064afa197c5831a7e1684443916722c217943aa8058864f1094058909521a2187a092c87121be21f419387c50466049490e42e3837206ec4794267889a375a058c0dd016203c607891628163016405885390026458a058cc790dfa02c43bb937a81632bbc1978239046a31e437e8b01048602c416a82d7220212fa058caef065e08e411a8c790dfa2c0446c80df016217bc2c491df08f20a2c1f8841f08260b8c1338d1308ee16b2580c5ef0eaa34a42c4932694fb11f453e4aef95de31e257ace711bee3a5c0af8f0a95df0fc48ff867d04911e0651b8b008bb7081418085da8ed70b34128475d8eba1da43b58b588ebb2e443b88b5c8d9f1b3c5b347099b122d32318c3b509450ffe3aa83ff00b114c61ef872e82f3093c8ef416d8306250a08ac6310815020e0ea92e0803f1d748938289257605b40b9801f100a) (ReplayFast.packedGroup 6 0x81422e802b27260d4c0e5857d0b0e09dc1ac881f11521a4435c874f0ba616742cf88d905a33d047a484d718dd09de1c385d90baa1b6c8d0859f1e5d08162be869722f632ca077c20903ce072c07782890afa09cc1ef8e6308c608149c988ab0042009c4108dad06aa4ca406e83871cc24bb46578df484130a2410480ef22423962104c1cb07ba0a2413b8f2b05063bbc10481e7039603bc04180cb0afa17ec9948dd105a23c841a2859105ba3b7c89e83df280a060c3968f2917ba24e216ec1d50bc6446c66842d1880a0e9c2e581fb1d9509de567820984120a242fd80830e3203bc10583df0395082e0c1872d0f624b3c537420987ba072a0f3c1cb01de0a240418719019615f414185590cde394c30688931042079c659820883cf0a24141866f0396079c104c3dd1ddd079e2ac80cb051215f40418719050603bc3378e530c1a224c410866d1dea199c0e5802b03ca11741ac8ef91dee0e1c96e827708fa006c77893df03cd072e077828901061c64065857d050644840e585590cce19bc336860d1ca63bcc7778ef5111a224c03b802b214e20841e9889f06b2131c22e843b1dee11f49948ef103cf0e346e541cb851203bc89080830e32032c2be827303961a5c45588a7104243c430685e11cba32cc79141cb8512448404180cb050609cc0e58ef31e46078c22e8ee11e722b3c79e93291baa14ec0fd8ecc83970a2407791210196020c141827303963964729845d03ce39845678e6483970a2489080cb0afa020c38c85e10c1a22341418c3707f6072c62380dd253645d4859820b1dde3b2c79081d50411082e01588cd070e01ba0e5c28901de4484065857d01061c642f0860d1126208414181cb1dde372c22e800d1dee2b3c77d41cb84e615f438c85e10c1a224445486910d72224c41087a7068e07540f1879d0b1a072c29d820b05a2371c2c98ddc85a3008c67682d1001a164c76542d19e56018c67c420b8b0e49320e5c7190afa3b7c1058cf903960e1c913420b9db23b840f38ede81df0fcc07741e7868619bc0ea87190afa1784673879d112222a42db869083c71c642be85e3165e223485087ed0415072e77d8f3d1dce05de16d81e281df0f8c14480830e32032c2be85fb050609cc39681770102237c0e585550ab217847798f3b25a6079c7918697272603bc45241cb9ffe0a240418719019615f4141860d1126224441088a9039619bc77c8efb05a24b4c77742d181061c642be827308c608c61aa85c30aa5072e06582890afa020c38c860d112222a47ff85fb0e5a237c46e82730d2e1e7434892d31b4a16d42d88ab7083a2b720bbc3e30512020c141817725a6072a105c66f0415072e38c857d0396079c0f182db1dde118c77c41e79e46118c79d41cb9dca118c76f417787c60a240418719019615f413992d302ee19bc51486971dc23b7c67e88a682ef0a240418719019615f414182731dde3b647798ef9165e421c4498891098e132441088a91dea0d5444f8205070e009c3338dcb01ba01a422040ef8006315a041c0ef01060a241418eed0cde09cc8908f1113764e4c11840ef810600e414482831dda19bc0ea80cb0afa311c07781771e2a0d1c84991751e3a3b242c9879d0e2e08c20bbc3e3010503be041828918c217742f181771db9020e04191a10512395c0778f110056020c1418eed0cde09cc1c383c1077e3c7478c87fb1b2503be0418095876e128a041c2891cae0a0c776866f03aa032c2be80ef1dba178c04a8f11010602f40e585e3214232b411482d11e3a079c764859310fe0d1c1ee8f1485a30ed4331876b051d020e14480951e22395c0778edd00ea178c6e7802305063bb433781d5019615f416e8f1d07d24284656822901063b241048f130746128a104c3450f2d020e850858b051231841418eed0b4242e4104808321523b047b982d123c6308c78b8bdb0cc219542ae801b077219dc00b8dd887d3178c0e5c88d0abe072a16ec0230cde07ec76481e70f424b5a0f3d0a1195a08a47b98f13068a16441f240958512395c0778edd1b9e008c1418eed0cde032c1399393012a0b7403a857d03ce0fa491f41e78732079a1f4c0c100ea15f42f18023111623341b485ef10321c4c0b490a10613481465640ef8512395c6e7802305063bb433780cb0afa09cc10180ef22423c449c980950a763b2489e8f150bc201dc18480bd018218ac4668f2706d10c260fd923f03cf3c741cb8acf1e31072e1f58f1a81df0a2416c809501d7448478840958512395c6e7802305063bb43378c5f18c6032c2be827306a64e4c04a800d196633e478e87fb071a0eb478940959032208c3f687a904ba002c075809501da483405f80c10f8d032e144857d050609cc0658eed03aa19bc8908f11068603bc78e8caf0b0e373c3318acf1e321fec2b8839726da206440f86b91152174c34b858d0bfe21fa077c289019631840e580ef1b9e4a6c2b281e702ef05dc5db41e78512032c0e580ef1b9e4484788857d1cae00ac0f387d706b10216042806e83cf0a24065827303960a0c77681d50cde03bc6e7853b1d92164c8908f11068615f440c881f10fe22a42ff8f7126521fea077c53b03f63b22065c1cb0512088c8908d3f0a76032c7658e591ffe3ec47958565176e05dc0fd8dd08197072c29d8d3f04460a2414180cb0cde03ba065c1cb0a76)) (q (ReplayFast.packedGroup 6 0x286019808380a2156a02ac38725da33ea024c0550092034c01981db0ace159401f8caf2242288c623917500060a0c144827307c64ca41f9806f200e24c45e79155070e107420d83ab02ae071c692924b059a09340a48219177a11043a989d30c1213847eb8b0d203a17d410f8f9c80ab01240699329051244841f9803303b6159c2b2803f195e288c001828304e601bc8038931179e45541c3841b02ae071c69282cd258a492c0a482190882274c050404980921f5c02a841d12620cec1948289050600fc0198c4722ea44840ed856500921f5c02a80dd00ce013402581b5067a01448aa8bcf059a159c6578a2300ba000c139840d2652106c4ba808302ae060c4c98c9504324b147a080a19fae2c347e440839446250c51e80830d621fec0508161019602bc6ab8fba8197214448a40af82c202bc7b49021202e407462c901f16c61b1426d891515a22b5c1618ade815f039c4fe40a19d3a3a8c7408e9f069a45ec96440839286057c475897912da49944b9405580de311c548805d056610945598931059a090c22b8ab514fe080405787ce8093012420e8aea8093468406e803303b6159401f912105060a24498824d059a2f3c0248219081a501468187e5119633d41fc404981ba00cc033804d22aa00fc6239175177a1d4c994805508363df201fc03f0b12000c1418289049e02c41939121231e49f406b83f10306370404180491c3a36dc700887b1c4d020e6f98db11bda21ec6fc40499286291c10e870b1b7229a46d9403f849e00fc14480a11c8500fe01f8425049d00fe127841f0512463c890828301e2162412e824f1a0a00fc8b180150026004406b842308260fc41f0805d1676020c5bc8eb701be033c69f83f7159e2f9c2e5804881071fa44e8404996760acc5bc8eb70092274c65b4049809205540da829f268d012644184c50db2138a01fd1210b12093c68280f1000600fc4a1805d0bf60acc209842301ae0fdc56a8969065e172c190816310a500fe8908589049e34148c780f100ba104c06b83f7065e172c54b40038512000c06580f1231e162416682c90092020c14180ef22c6004400a803f049230bc16682491a7e24c416482b3049e197406783271a0a090483f81f31a6e4e5c20f83f108461fac7b287730fba127424b9143149903be1f080cba2420a2404182831dfa19bc00182cd1262377c0248f531e3e0b2435c82731e5a36840be936d01963d4422886d30db23d1c6d08f530af23c7c77e824907e60f7c07785630ada18dc0ed84d9248903be7968ddf1e7e33e440c90a101dd05f62bc81e681df35e429d81ef1dd208a416d807b1c09000e077828901060124001817d1ea615e46ef8f1f05063bf47d892d307c6158c7968da11e7e009c0fd8ed70a763ba416d807b0bd20d6440c90a103960834146822903dd05f6890808301de0a2473380491ea6000c6ef817d042235e20bec28901de000c02480831b423cb46ef80231ea615e41418efd1e3e09cc12c828d039605f212cc5791e5a008c1ac82d51e3e3bf477482db10320874850910b1e7e208c4048331063605941ef8f5083971fb40fd92af1dae14ec77440ef81de463c1448e4305120a0c02480030b12458c008803f01e2072c0418259049d0976868939705d909661398425064e035c16a8b3b051a3bb46e78f111e3a108c337800d0af6296c3ae875b14261cdc40c81e10fda140c3e182588413035c1fb41ff8af619bc0f3c71b08c607820e5c3871a6e093c32e80d7170e3cc41fb4197a11a290a001d121265201240418289050609cc93e8f4d1dfa3c7c7a98f2d144619bc36283950f564ac45e588a5000600ac3f6825d1cce426416c8ee901db34cc7d84049809203b432d85d901df107c73d40ed8092196c2c382cd059203c407691731cf634141fb40ed8cb6193c19583f680932b3c0418289050609cc7a68efd0cde01240778f2d032e1ae407691a11bbd065e024828e81df012425140ed872e032a024c663070e0a2404182831dfa19bc567827300921ae416689311bbe032c1da8f2c81971eac9b640498512020c0248caf1bbd012604182890b0e459c76b85d30b3e3cd402483450b1a0e1c1418efd0cde07546478c8b159e3d3413983b51e5a16043d58571004e4db440c881f0d7a1b0c852887f11520dbc1b886970c4e11c437686e7111202b442484011ffe0f2c7338789018203b40cb4083851209cc2be80cb01061c640e581e704120d4c077802b2726081422e81ff0c16224c448882111520d6434883870d720b742c385d704ee43642ce859f084a0b440378ca309d90b76144820901de00ac0418719019607fc3058893104209cc0f382052726072c16e932907be314c0068dda85bb0a2410480ef0056020c38c827303ce081422e939305ba072a0ffc289041209cc041871903ce03bc102845d00564e4c0e581ff05bb0f7c7a441ff85ba0824077802b06a6079c14480830e3215f4139831d03fe1ae41668691126222ac69b92f8863b0b74104828904e6020c38c81e701de0814015939303960ebc1d383df080a172c6298ddb03f63b4a0ffc2dd04120a2413980830e32079c077802b06a6072c065857d265234dc46683590bc6208c40f880911521a440ff85bf1dcd07fe31e87190bf60a2413992d503fe44f418e825285bb18f4144820904e6020c38c81e701de) (ReplayFast.packedGroup 6 0x1e243d9810881b7000c078815901b641341ef905e81b7000c0ac8223007e03c4511804903ce1c645cb8a8f17ee00a4141828904e6107c20e815b07be3f14003904703aa19bc2309049074e40f432685910f3a17747cd825322ee09344a1833b067a08e428b80da82b3088c2f08077213a486c680411589e21c7439683f90306082c20f841d083610341e38497121629ec53b8a650c7e190492b40af8af2118405740cb88d2032a04dc09b02c6057c75f409b9d4a058481c409783aa2b8c180879c805303c4024803f00060a0c2518a23041a025c014809b022a07bc0af901f1f6a408c81083df03aa039c3379019068e01dc2f090f51ed2003c42087cd193e16441fd8158801f039c0ea87f5001e299c022828d20fe405a0f7c0030092128c10680970052026c0ab803f01e2288c141827303de1cb480f905f1f964184757871903aa19bc1f1904b068e17840bb87ef1f3e1d7c040931f05b20c0417b8aa90486084a0f7c0030092128c10680970052026c01f80f114460a0c13983f307be3acc74e8eb11d063aa451c81d50cde0d1c2f087ef14ce1d7c14683010f3a164c2c88e6f04ee3a9a08ace351c3a0fcc0af8db8805300a4012811507e638d204dc283000600fc02480f10946083404b8a23051209cc04d902320c2418c71c8fcf07e60f7c0ea80e71d66413c1a3807701c620bc45692c920ba151412e87110e2a096c52881ef008601141468f77208a09de0f685ca84b709cc1598f79258e0d1c0ea8e39208a33c4022859106e2205c1fe879303f647843f8825a84bb4b2482e866f1a0e1a4482b86b9097611ac23e92ab2089026e1418003007e03c4251820d012e288c14482730136407c82f8fcb0e320754337815b07c6412c1a385e102ee1fbc7cf875f05b203b20add01f1d5e060c111894281370a0c001803f01e2128c04b8a2304e60fcc1ef809b20323ed48108e9d068e17840ea80e70cde038c42087cd193e164c2c883fb1ed205662e5901681370fcc01f804901e2128c04b809b04463ac46dc8e79042207ec737409b87be0fcc14184a3012e05647418fc500ee1784224809a82b3000c01f804901e2128c1398a2307be1c6400384610566250c6b8851d156e2b6415482cd058e035c56f8a950d3e245a071c7b90211025e106800304e6025c1f983e304ee00fc00190cb103e22a4234802d01e20a0c1398fdf1fc23ef47ea87190bc2154c2df8634812f000c86588230f7211a4139810d000600fc1418273012e09dc05fcfc102be3a2a04bc2730506000c01f80f1041a09741ef90cb103e22a4234802d04ee025c7408e851d121c642f085530c6a1ae431e8bc4812f000c86588230f5220648538469005a083401f80f10946288c024828304e605640af815b19aa38046698fbf1f720e6403b85e10c0e025c04980bf142e1c344fe915f01c6300a04bc09703f6088414dcf5d0a763e0a12ed0cb103a43c440f88a908d2097413bc0e70e4909767f08fbd1d0e09661118154841b00fc07884a3144601240018283051209cc2788259041a079c0c1827708ca097213bc1e709e21cb4511827308ce09dc8118fcf0e361d6213bc46703ce09cc38b875914be3ed47418e030446018c3d2420d8946096401f80f11446000c1398467041a00b412ec35d10461ee4086420d84e6000c01f804901e2128c511825907c60834233871b000e0a0c7e28283007e3f3c0248e031f9a1c6c001846709e21cb4139825d043e3e1429d81fb1ebd09760d385c3156d001e0ea8a690eb219bc00380250d2e38e47178e37115228a42f08df30ac2164c29d8de4841b00fc078804900060a0c10690231f82453c3ca4259807e128c0248003050609cc0b1820507c600fc078804900060a0c10690231f82453c0d4420d81e20124001828304e61c5c1068e011f6a3ee47df80250bc20e64127c9a90b7e45f2106c717007e03c4511800304e6075433788bf114a22ac453882121e2432c8109019068e178443f85b30c0908160b0816303ce3a747528ac11d010806100816302c23a8a100cce3206d03c633180f083df19bc88641e780520452078c0f10b3e161c84740f18b0e3ec431880f0835b2b942a941a78afa0a6a08ac025005a36e2078c663022a1b6c0f3841305121b5c00181a701e23d0469d841f01be033c9c48b6d16b5069e0d382b30359079e7368114835b16bc0f34115822a161c2e9859d0bb2459c9bf874f1b020a240d688d9083e076c00980150432093412081ab09264bdc04e417b838e05ea0d6cc510bb104562ec841f022a0b1c1294115807e17641419405022a0bac0e581a7051206b416a41cb87f2103446541ad9326452c8c441a783460b341e441a38846094a08ac663034e06940d181990b0e16bc14182890566072c36d86d10dae06b424985f10ade12646be8115083607ba0e5c1a7034a068c0cc858705060a243a785d322ce23642ec915d252a35f485682d4835b068c2c385af007e0a0c14482b3059a4c0c36d86d7035a072c10081a5034606b40d381991afa3d0412984230826079a100c1a70b5e215c33b841b081a07be7a081e793de27743998b7b13d9072e0d381a50332161c3a6859b271215cc2068681011229ac1fc419f8fd638fa0aac7190afa29ca078cbf708be067a077c2050ab2285a065c58101ce19bc61240af8d8a2a0a02ac0dd00a9))) (q (q (ReplayFast.packedGroup 6 0x2de69f80b6800b34fc00242339a7e206a109cd3f1009083e69f878c841b34fc245420b9a7e1d52102cd3f04a907de69f874683df34fc33b41eb9a7e19e20f0cd3f0b89077e69f854e83bb34fc29a40fb9a7e03ea0ddcd3f0a4906d669f820e835334fc0da41899a7e36320becd3f182d05e61eb872e82ef298c00190d282d734fc31d867682b71a5422b93eb1c31046e28d872d022b1e140e690d3084605e2089c1eb04910446500885281e309e41408eef1b960e6477d40ef9a7e0ffa075c2810e3203ba071c2232139036e0018b7f03b9032e001828a815703ac024c0ab1b9e032c8ad80ab1b9e32bc7648f1d0156373c46881f900923bfa055c05d01560e1c1c6839707323c4c78c8f1d075a1d8c0c380f08157036c78f857f01c6395c445881d21e2208c3d48819214e429408a802718be318c0558f150bc201dc64f8ced0eee339c1e98369015a188c060876109fa04ec37781690f761efc421885f0f36221444e8be3232a11cc955864a8157036c78f857f01c6395c445881d21e2208c3d48819214a428408a8027078e0444764853b1dba32b487b92d7165e08a4055862502261d847b982331e26437c6608c96822b036c78f81150a76077c071cfff012e038c78e41159d9204460fd8f1d001e07dc77f410980ba0162065c0db1e3e2864788857f084a037406c8dcf1cae03c467c88192142032c77f80bf001e08a478e8cad03f63b7429d8ec88197109450c8f1101ba373c07880d91cae035c06d8f1f0afe02f4084923f069614ec0654109884a01d476e81f704963b22078c38707320e3478e84171e2503b669f86591a2d036e06d927d1b9d036e06d8f1d0136038e0fe8efe81b7196c6578dcf0b06026c77f8709019707dc76440bf8492035c12640af89fa1bbc09d81bb102620343e08833112e358c0b591d909a61c7c34480e90c062fd204dc00323bd025e001912680d30b8c60d404780620f0c034811a807f000c167402984ea4ac2007c0030245001e89580038006001c016800f007e1c64234827300520e1c0788581069a207c4548f710ab218d48be82830352207487881550446011c2df8e8907e63f7a023c46902c62c9201fc273000601240788029070e001c2c0800f035211a401682831f7e00fc2ac866b0cda011c38b824e808f38047df8387069a208c3dc8819214e42847de83f307be3a047dc804700ee327c30384d303f6218c7ae87e70a7646746568f82807f0a0c139800301e200a41c380070b02003c0d48fbf069a207c454881908d200b49c98da71f7a3eec1a183df074e3ee47db85e10b22121c1f281d10535003e0148387007e001c1a9828305124544014838701e200fc003858100060d3440f88a910461ee440c87ed00920a0c13980cb1fc638240078163017e0fcc7f0400f870e0d3440f88a910461ee440c87ed01964294234802d163e351c86380e11fba3f640078fe1012e026c9a886b9015e4d7c25f40af88d611f49558fd28137199c3418c95229212dc536409783c2199c64a84410a2a29ba007c469070e2c7c070871b02fa036c9d4400781e2012401f8003050609cc0078467000e025c51190231c723f3c38d8163015d025e01f800f09e21cb400184670512026c38d8096815f00943ac409ba5a6000c003803f009238ac01282831f82039c078903b001e119c278802904e6026c08887b711564b241d99034800f00fc00784f10e5a000c233804905060a24139857d0e2e001c05792d3030629bc0b08dc101c63a02057c717007e13c4396800308ce0a2404bc16314de4b4c0c14007801e1c5c2be800308ce00a40788049007e0a0c1448273000e08140f387591f9a3ed408a8e82800f000c0078273050600fc02480f1012e058c38b857d08ce0f8c0038e03004a16e47e380af112622443db886d1152044428688bf01c2036e2638667088102be14183e304e6000c01f804901e2003c233857d0052025c0b18717000e3f142f0841d083e13c4144909d043e3e14129931f1f62071c579897f0aca14cc1bc40978e2e15f42338e1d01c63ed2007c00f012e4b4c1f9901e812f003c96980970af2003c01f8003050609cc06d8fcb20c21c641f1904b015e05dc16c80ed1f3d036e1f9800e815f17841a381d50cde1fbc3af4097801e03c496983f320bd003e0788003015e003c100809707d6408204bc00301e2057c8908eb0801f02bc014804900060a0c14482730af2036c007815f0e32025c1d983eb1d6e3704743846101c700944f4409781b61c64001815f0af20a0c144827326023a0c0ea80e70cde0f7c75483470bc2025c3f785930b22299c7378ea7051a41fa007c0af01b60124001912103ce407c74e82831f6a19bc00180e703aa012470e857900520f7c80c83470bc201dc87a8f69001e22b43e692c90b2240741d3901681b700fc001809b1696000c01f809b05120fac57b40afa24200a40788049007e000c14182731446079c06d8fb52046408480f80af03aa039c337901d07be0e9c80c8c93202e178407140db800601240f3803f01e2288c014828304e6036c7418eb11d5e0f7c75987190eb21184756866f01ce075475483a7068e178475380e38b2215843da810881b7000c02481e700520e1c078803f05060a2413980db20c606248308fcf03aa039c1ef904f068e01dc07188ad259241741d39045008a) (ReplayFast.packedGroup 6 0x4015858101da14b4294852b0a4e4f8c8cb8d771b16058c6d181e508c6206440f90a510d6064c1b68509181a01040b080dd24b2323a0b1c5290a4e151426b8b8a81db0e1c00080ed02c60ecc1de83a7077e35246958d4317f24b0c0fe882f19de1f6c00181fb194a14ec5eb853d1985058e076800102c644846a4416381da0e1c296852b02c6062c0db83b5076e3574604804506da20a441d8c9f07ba35ca0dbcd430782003c02c418b87420ea46a1416381da0e1c296852b0a4e058c36281b70742062c22c8d3d07be34bc64f883d10ba12c20dbc0ed02c61b141c3852d0a56149c0db8d2b03be12b442c90a7193e0f746a641df88b20fac6ac41b782c61b141c3852b0a4e4b0c415885d095a118422c81b7076e03746348d3d04ee455a0dbc5af22420f120b1d1211a7103b60b180ed070e16049f1802b000206dc6bb8d610652118c1ef8da2836f16049f1802b0412206440f90a510d64b0c6a683df27c235620b1c0ed00560e1c0008163077a0efc6ae8da918120824887819282c70e1c2c093e302c6062e2968527083610345cf40ed870e16049f1802b00020ea41d3816306ae03b440f8da91ae621ac9ed83df1b3d058e22e836307be35aa076c58127c600ac0008357036e207c6cd8d6b10d64f6c1ef8d90800300041f680ed0b020e1c2fd852d0a4e0f8420e83f1083e106c206818b27c635bc2318b9e826b11740db40ed80020e1c1fa852d0a5630b407683c107522fe4695804506da20a441d83e127a634ba076c0ed1a7200046a186c5083600042968527026a39ec371840d175904d620f800081db00041de83bf1a862fe40fe809b19dd005e0f782d5226211fc26c81b480030fb4000835b07c20ce41fa8c2d02c631a41f88d3d27a620f441c884f10d6209c00b8d35089a10c200bc589026a34ac296852b002e4b0c1b58d430b1a425a00bc1351a5634f40ef824f01ee110409a8d2b0ae6005c2f591dd01da4ffc6a1839317f1093e296852b0b1a0dcc0208045228a2fe20efc5290a4e15bc2b3867b049e2fe49ff81570a161c2c30f84210ca2077a127c5670a5a14ac1c980451a860dcc32c8599169a329209ac0f7255211f4155856d0ade159c1be843d080e0f6c1278549097500061ad833907c21604000832f27c6114423183f1032a35fc15f8d59255211f42b68383026a112a15fc38b071a367c6c18c0480030d6c19c816307ea304c0008463057d000600082bf87e2310a004c0dd17d1000629685290a56149c0008819103e4294853884b10d60f3c1e684310a0e00242aa8c390e160dcc1558c3080031604296852906ba00041e78c27107a1c6c43582be86b70ce41f683f50b120fc41ad858106c60cbc61f8c4306de312432c83910ae232bc5f4436f8a56149c3628395095a216c566436388ba4fc21adc5290a4e30b469c8d3d08b24f4c41e886b0a120d360b28d088673058c1f683e107ea30d46978c7106720fc46b7405180a2451219cc5290a4e07942318819103e4294425886b086214246b2815706720d2e6a6819327fe2ff219cc33908c6079440c884b08623594385802b055616246b581b71ae619649e242aba55211f42b682ab2421058e1f683e107ea14a42938163069634bc234834c836f14ac29381b686970fd41f083ed06c615e40b1834b06de0d8c2bc816306960d6a1b8c5290a4e4f420b1c5290a4e30b423483f12196310c40f886b0a12058c613436386e20d8c6168c351892160c32c83f12196310c1c8c819103e429c43583d5057e3074385931486c70dc4294852706c634bc1a6c3f1219635bc1a6881e86e311a41b7c46707e234f21b1c35b0b020cba1adc5290a4e0fc49e993ef1a790d360b093ec869711a419743398a52149c0f28463271d0cbe9e990db17990ca61c58357221e4b0a0dbc395036e0d5a15fc5290a4e141a0cac46308d232020c5c73d0a5a062c0ca87350a4e24b48678baa856f00ac104c57f06b1064e296852b008a0e341b640b381ba02ca0bed3bf22fd02ce0be80d9056e064c05982091bd6035c451905a8413109405885891a0a08220c9c2b702fa109415980d7115e0afc0c985a924b50afe0be842d20fe0adc06c905b2242447420f9146856f05f48b98425056601640e280d901ae0ef424c82b7085e424c8c291f4856f4e241fb417d856e033c15980590826107c2118e75038a12f46a98c4d086e05240be42b7856641dc02c841f2259085e6d582b7072a085a15bc2b707220e3c71b42b7856e410a0e1c41f084a27bc3998423038625bc19482b3057e26949ca899113da27442e0832f13e64fa449f432f8d5631ec995849717ca26d20e1c1c313d90ca639983391022227420989d117e227720d1c603234d046e30d811b03450b7e09c82de84cf39041338dda864f046c2119268863b34fc34942bb9a7e0aea18dcd3f0d750bde69f86ce85db34fc1b142eb9a7e32aa043cd3f010d0b9e69f8b4685c734fc1ad42dd9a7e28aa07ccd3f01f1046669f811885b734fc17342d99a7e36ba162cd3f05890b5669f8ce085a334fc58142c99a7e1b82161cd3f19c905be69f816e855334fc6a7429d9a7e137a14dcd3f094105c669f8170851b34fc14e42899a7e1ada141cd3f275909de69f937684eb34fc2f8425d9a7e4d4a12dcd3f08ed095669f8eb4849f34fc34e40579a7e015a121cd3f1881)) (q (ReplayFast.packedGroup 6 0xd40028001185a35240278d3c808b00d40028001008a30b46a48d3d0096013e09e83e31a5d012e0228bf9006a34f40028c2d00121164233844d1a7231a40258d34808b002401a804f008a118c228819506c630146bf804ba5be4ffc026804b02e501160278009006a0114028801f1901014600080351b4600b402080ec808b013c004800100a200b40238c0d005e02246d483c12652366c0b18044811300bc0168047000204d41948d9b18423582028c04f0012014400f8c7d26522faa028c00100a2007c64740518b024f6c1b7886b103e0d541c480510112007c5f54089803e0ec46364051803e321a027c581001200d40028001189e310c5f48463109a4f6c024886710d600b485290a7103e4f541aa8c35070e013c60c8175258230c41b78d1f1891002602880d9000a0022028c035000a0144002808901e6118c06c8c4281e7009c0248041008e03b61f18d6e808f16040234089800a000406c8c4e80a3036461640498b0200140008c4f1886011e43493da808b1bfc6b04041a7aa436c44f4035800a00041f983df189e30b461a857d0bc24f5441c90a7104e2064446803506ba0d540138be9195e3124050838b186100d60028001189e114422e8c39187e15146138719213a062c10f847d183a30c429d81751831001601a857d0082011401593d906ba0cbc40f886b27b600146b283df1afd00160208045005600d42be835d1032429419780ed0a5214ac2938047000a0f7c6388051009235ac2a28bbb1766145c23e834a809315f4197804880a314b42938b7d081e2dc2024c39707122ff40288d4c800b00ac2be835d103e21ac9ed885d103242941978d6f190214ac29380051b220dbc6cf8595009233fc60286c9072e12b2023c03501da0104022802b0afa0d7440f886b27b6217440c90a5008e00141ef852b0a4e36441b78d9f009230141cb84ae80930ec406e804f1ab205d46584005800a0f7c6ac819302ea30142ab8cb0808f00ac2be835d065e2074878881f1152011c12c8d10808f0a046884045808a011c6978041006a000429680491a7a1c5c9ed886b1122302c661808917ba144c1eb8ba281134ff41eb93f6809303cc023c041006a14b464f883d10d64f6c07684a31a7a14b429480470a22103c5ce40478a52149c5dd851517861c64684404181da0104023804906c6128c69e4049808e00d402483eb011203ce1ef8d2e811314b42f08c9f214e22340718d08809315f4296845d00920f7c6b58c370e32346a024c2231a35011e01a857d0a5a011404480f3008e0f7c6978c3704463422023c0ed011203cc2a280350afa14b401593d908d2062c0db804707be03dc6388c3704460122023c54502ae354463b80470a4214b4294852707be104c28a8d65126e29c40498c36808f15140ab85290a4e2e4c5ea838d0716145c2098c01008e36120dbc52d07be11f46b28c37044634520c5c5290a56149c5e88515179105d6296852b22d103de076808901e615140ab92ad08fa03da0abc52d0a52149c5d78515174d03de2a283df000203dc20590850a4e281a07bc545098a149c20480170ee6281a079c045008200d42be80ed1a7a065401593d91afe03cc9948c0481e703cc01593e306b235bc40c8005214a064c6ac4089808200d438c80891a3903ce1c683991ab2367c33182ec811303b401a8045255a0f7c38c857d265234245f98d1100564f649f18d15071a11f4686404581da128a020c0ed08c6113423380450082128c69a404588b2118c2518d38808300d427880ed011e010425180011a5600141fc40418e2e14b42948527094631a41a6850b10ce42948538041193e34ba020c0f700824ca45fc4041808a14b42958cc106e6350c2cc8ca50656194c32f829c806b03b4000852d0a5214ac0448d49006a366c07983eb1b4611342338d8b191e4fec1ee86850ace35dc6d492a900ee0f3c6b088390b22209c1b992ab00821e8c60640f3800200d46cd80891a9203b40ab8d6107ba35dc0ba8077000214b429480f3079e323c41e803d109e4244218856727cd055e000818b1b5202246a483eb1b4606dc000852d0a5214ac293807701e60f3c647883d1072213c4358827086214249558d8b02ae4ffc60640f380ee14b429480f28317000401a8d9b0112352429685291936323c1f58da307ba35dc03b80f391760dc201ac0010112352407980351ac2077c6d483dd0b0a062c6bb41df8a56149c1c786c5183e4b0a0dbc3dd1aed03ce000845902e900d600080891a920f746bb80f3006a30320c5c077000202246a480ed0a5a14a40c540f380ee00040448d4901da14b429480f3073636a42c2818b879e20f443593fb191e0dc40bac3eb1b4503ce2958527095e216485393d2811303b40008581005602246cd845d026a0cbc6d48d7702c603cc6b04163800211741c48357103242940c991a1181903ce2968d1f080a30341cb8b7081131604076800101e635840b18d8b08fa00146bb832f08c64ab46d1400588fa10141bf8ba50112152c002416380021604228832f086235dc42783df103e07946d140f38056160400080f31b161144615843081e700040b1838d181a03742c080ed0316368c2a281b708d2323c9ff9259006203cc0ba81ba836f14a4293832f1776135c6bb418b800214a429381e508c6207c435850902ae05849ff8c8e82c7) (q (ReplayFast.packedGroup 6 0x44e1c4875081f703ec089439b91a22f5c0c34397838e052441a888702fd0e561ef84ee865b008470d853b06590e4611d8f7284f709e413d80aa85ab089405582791df5089613d82811f7d08461a285790d81078e13c81e283174a1411280d082c7058c3ba80032242061c1088273021218f4393934307221bdc0fe8db91b8a36c436385e3043e062c55c8469226236b20b1c2d50006061c12285af0f06016488c816321810e460fe8db685ab042489080030492061c317821104e616bc31e86c703fa36e46e28db71b621c642f1821f03162b7c55c84690ef63e8416a8dac871f088c775410982ea1084860912700061094084438b90162d5a0b0c08f02c103de3a180f6871309f4359437581a6401a135c1a504d50dce00983d8825b1ab40964081802602021a6c00306990dc6007825880f7109403d42c588d2190a0c4c2c503110c6e18d892a863b0c74065436fa3fa4de21b6c8ef24be063c9ae887286d7468c9154363a6e611121add3cf131906ee0dd855a86b30c640de85030c06068c39c88b086af218465d4081803a02045de435588ba03421a6c03300b10d2e972878a867319b4223846d08650bde06e9154857704740e282ba857f004c00c891d1a810a8e32d82f683ff446415f416b870212dc1c2411382d6110207dd23d01f501ee317862d247900863d783ed00420a8c3d7807b08f203ba03dc7af07da01ec2c481031ace432c57a88230f720764139810c80f70fc43d740218f5e0fc43d78e7707da3a3c2c081d31d2e118c0ff80d10b120f8474885e900f6008440c881f115249ac7478581068639fc337887f0b1a044c139925282273a3c2c092b10d722d246b640219d1e0d741aa80212126044a03dc5e900f63a5c74780ef2196206485383d318ea131c749934116ca39fa0ffc7af07da0f8474b8e8f067203bc93e8589085e43b46da926b1d3209cc74681ff1cfd0ce69948e8f1d2e3a4473b90cb1032429c63a8e9302060ce466c81031d2e118c2c08af51d1a0a0459243398b12197409187090f22032a19ac66504a50cbe9199183224e477c00787d082db2e045444161820613c40b0816c8653000c468431b97322e4452e8ccd17290c1601d800324310bb61649119081a0afa164c58305920fc40fa85c915850b261a0819d2232193c5308cda857f187415f80d70c2a1de467481f4857f035c4fa42af833606ac83a831a81cb03944e842ab898a12a406842a5963646d459442a39fca08747c64109883a2892068c1091c2a034494d428b9bf62ccc227417982f2109a109c0d3042508c62308aca84131b1c73e906e81ff03fc9594107867a1e1a038c8b500e22ef2079c491091a04c455640ef81e603bc1f58f0081df03cc07783f11e1d03be07980ef07e63952077ceff044600ac1a980f301de37346578f0d0556082440f881d11a222a4878828b04e61c640aa8ce7020e3c1a077ceff044600ac2bf85fb06a6017415182311e1a161c33185d90baa4e2424c859f1e060e34104881d2126048c077830500263b6c14582e5043108c6111802b0afe003440e830503f60a92079c2311caa03cc7878eff04460aba079d1211e0208c493e865d0b12373415f8f0d04b20ef40798f0315ea060c3ef838d14a90afe93e8dcd046239548908f0100563c2c00688230f5207ec763853b1db6057477f42af84622bd40b6423187ea08c2155c399071637340508f0284633c3c7ff8f0d07c63c142f083ef1e023c2c2bf912704e61f7c38b823124ee17042df91b88463224c4488821115208c2152cec70a763b6a033c03323b6019a151c3871e0217cc7878209103a43c440f88a91dfe0a8c8938273051642740aa85e11e0e041c3ef42a3870e3c042f98f0f041220742bf80591b9a39541828edb0a763b1c0fd83bd1e1909de0e3924a820f165c78240f38b3e4ae2072c107129d027e04f917f04ee315204fc65b1c3d02261598d71011235c430e86150c36027c1598a8d01624c9c20f864f169a0fda04fc2b3151a0a8c0368521151a4e8c68980e524464a2c94c809f20ea1abc07982530c2635c2072c011003203948f942a385662a34457429d86ea02e431c82c884ef184430b932684bb4c1c1054259995e0162127d119008e1dfc6e94107820e26320efc531084d06de2cd8425270d06b624084bc832b2a1c58a86031625064e51386e883171c640d6833482eb025c20e81738cc61994210918682c71b7c61d86ab0999055e1639058827b195c0da4135826a0e5c1ca8e4c826b418c1cd8e3882570e1c25441139d1e0e5474c40f7854a16a40f9801b040903ce08982ae81db42049d74089951a4e62000c0012155015e00087c880a30004444404f88ea04aa025c43d254610ea024c05703e5011e0fa84c4808b2f7c3d88d3b08c63d22020cc3b04b900d649282a3268a2d7c491925f11de21cc0c79234804f2e4c4948a5916b22ac43b288c7031e3042004c009172629642828b7c80134c748fd8b82800b313473a90c4800300d400480050002009c62783eb07ba310c09e8c34806b009c004800509460fac1d98c4308b230fa013c3ef0013001401a8009004e01046168d3d08ce007c6344041804e002401a800508c6065400f8c42804f00d40258045004e012400083e3008e368c0208d6e808f16041ae881f10d600042948527008e141c38d8d268097) (ReplayFast.packedGroup 6 0x47406b8423049e02ac06fd32d13d903660d7872d008902ce06b8423138e011406b808d1432108c06e842512d2262c4e4876d083e104c4df89c10c46082c39984a501b21d6c4a68c1519220c4c28091710b5e02ca06cc521187902ce69b818f194102c611183ac80d7131410b4045808a02cc06b806b12d201ac21180b112e501ae06b808d08460114156806b0163023402280d71422037415985a7200901ae20f80d7011a284402282b3035e286421180dd084a02c415a8b5916d62da42098603082a27c4811404581be011403580b181ae10941e189c880d7035c0b3404581ae037c0468a11008a13c4035841f022e02c2022c413083e035c04680df1422108c0ca804512862a9455485032695011606c80d7011a286406e8425017e06dc16b84e7001e075c0ec8011008a158c4df816b10a506de0108e0b046a048c7b04195943206bc06c83f90826107c06b808d01be28440ca80dd084a06dc05f824b00423f9446582350246298c26380ef15ea236c9d48e2c8497109406b8a190846139c0228497225e045c50141b781ae037c20f842512ea250c08b923912f1037e20f842301be4bd406f80d705d9037e20980d9035e28640db83f920ea03640c180df019e06a42998149101644f42b290fd004106de27881b7032a092c12d868d0385096e2118a068497104c20f80d7084601ac4df824b19120a32125c0d7084a272439989c10c061294622420b819e023401d82ba836f065406b841f036e0c1c18a89cc836f035c21182ae832b0364125800f083e0234212820b032a06dc0d78a1901ba0a9488980df019e104c20f8a1901ba096c14c42a5883e0234212820b032a06dc06b8a190846037414c8497054a392c3018f5b16110a96508814705e90a6699b8223136d092e20f808d084a082c0ca81b71432037406c812319b2088c57d420b836e023406b8423142a109420f84130416092c1528b048497104c04680d7084628542129411241e1e04583420ba7362c4457f8b1324aa2c2a0dbc08d12c506be8ef808d800602320d6c2b7111636d2046c41f011a037402c81ad26e902c621281ae811b109404680b1035f108c501408d8162023420f80d7022f108c212830d082606bc0db8623022e170456291bd12b106de14c8aba835f104c211830d0eb6059c3b7833726f22044311889d243e2dca0b3c423138d02c606b81af02ce02340db8359016106de21281b70786293a0dbc4230eb6104c0588603036d059e046816712be023406b84230eb606bc105842516de150c43b887d113a2054663841f16be17049b5862308262d82105c41f18e506be4bc808d128610944ba925f0a0621f440a8cbb01ae107c2098a9f154217040d741b7841606dc4a1830f24aa2542105c979090649544f341b78a060c441b74167884a282a08bc167156102c621184250a72256c50191eb1391023606c80b30006035c05882d9065a037402c808d077a045c212824b09360982046c00301b2035c05980b105b20cb406e8059038a28642118425097a023408b80cf017e092c11c82610386088c7ab8481035203fc2b78a1e811b037400180590846131416c80b3038a28642128499036e1b54828820b03120ba40d4808d1e0e070a196c0dd00b2125c05982ed884636f216cc0b30006036406b80dd00b2125c21182d88163037402c8497084602c416cc0211b790abe97a8dbc85531c84010930c835b000c3b9933908460e848bf81b5077a1bf425e80cf01be0aa40d6907685530aa421780ca835b0e848bf84250655045e06e80b3065a4052046c0030c8a108c25e81ad022e125c06c82af07be0fc4046853b01b2035c50c842301ba02cc13081c3270636f41118f56858f06dc99842999756180c5d7428d940e40144e6422f8c36107c04d82ed273107c619e833b05b208dc163808681930a6419d833d019103ae23480ea83df46fc4239110806300c4225855a83c332bc00780371b12176201bc77f085e003c869819b033a07bc01b824502460cac9c3938901964454120828d03c100de3bf800f21a6066c01b91150b4207c40089092806f003c0f791a1045e42a401b41ef877a003c1e7877f085e032c2e6912126c24e2c85681ef254245221e7c3d5085e44841e78cb51ad212dc21f43d5801e173c2e685c90efe434c0cc822f085e448438282f1079e1bc497543cf877a42b21e5c6a504f20f2a1e6c18521590f2e1408eee879309cc9f543c3939a25a41ac894c8773000c16b428b851603ba18ec2c70639073e2a381ce876f103458b43b599ea12e21d8c00322310ebe39887390c950dfe23e837e820f1b6408342fd9b4a34dc23484671172331469b41cf8676073a127c2fd0dfa2842022c0450385093688888770f5a070446981fd125d07260e482c927310726129824f0dc505160e494231ae20724129833b0596093428f8521084e0fd41f08615028a30ba01ac9d1004f018c47c4009890a00240139385006a0c8452443ad9f120874745410d8f7211a408640d383822b9a017c0d3005e15aa1c6c38d1282381a1c6c38d07323f42119c33b05cd06960d2819d04650ea61f1840a841f071c13b8887227d01ee03d820e86db140c1b640f9a4a2031a03dc26900f603e2174c5f705d10e8e3bf8fa086ff0df41bf856d27b90e8668983f118a9036e00180db002232121c4c51723a5))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd49a1806f002e075c00a820d02d60272037c65d17fd005e3ba865d00de298c842872d18aa005c2a293b11ef6066c0bb406f89ce06da02ac37500b1010e1c68fcd1f860e4c70140358842010c01a82b31f0e25ac4a7804511ea01541b689d480ab011401a82b30cba23d44a7896b13b6024c0378a9b13621cb4331830100aa0fcc632406f856609141cd40558f060acc32e9343048a027c5c68aed13aa297450d85da806b00d44df807300aa01147c3896b00de13148628783048a195c0ab926d104a4d02037c06f0f0646bc32e84c3227201e41ad8083062a0bec4ed92e31361020e3c191af048a198c5eb8ebc80f3389432e8e47044604246df407380aa0b2c7c3405580aa010c0228079121a01cc4a14079859605d4010878300f101ce0218055059605d43c1804500e61a540108079848a195c2448a5305ca1862039c04300aa0b2c022806f02ea36d4049896a80ab27544a7804511ea12a44b58093037a010c4ec86e910ee1eb4904824512f5010e4df8035806a10844ea40358086483c24b80350a6e01cc02a81b280e7010c938920e808700d419882b32476198c355917e806b14dc19880352476023201ac9db0a6e0cc4355803505662d3c3319089092e401425e82f923f226c201ac77113b60c8427f863d0822010c5b880bd23920c8427f803480ab198c3548bb080131094210800880a70474067404393ae1094493402d843e078a012c1671421008e2f083df1c410006039903700023fb402280030046046402a4023805a008c4299337070e00047f6800309ce075c0ec80ab0022158c01288450705008e0298f6f1c52010c0e880011fda000c04d903b004600b4810802b0686011415b881901061e2407080791526298c0eb923303b202ac00982390aca039c10c8fbf05ca091c0f88335036901e60118e29005a40840008fed013640ec15b80531ede020c1a181d1103200ac0218789000615fc03c8369020a258a041c02300e640dc03b808280f300047f684e70155014e0008fed000601cc81b807921fa158c02990b702de047203cc0011fda036c7df802d204202ac073827b0e4901ce0008fed000601cc53180aa80e700047f6809b2076008c016902108ca32cc40f886b011e13c408183f904021c047cb85f90116060c02a87170e5a4ea42878003098e14dc51a9159039604dc52b402d80020292011cea30002025c7f64001805a40dc03c9021004602ac23280010402060c4a9402d80023a8c0508023015601e4810802d07be40b403b80c1113e20648538607098e3aac07480e700e640ba060c023015601e42349020800301e4810808f0001028681d865d004602ac03c9021008a0fc41f083f5206e40b4751820108ca0284060842707f6040413f810c820301dc41188410aa22f32060c045056640ec32e83f1004602ac1fa8201030601e4810903708ca103c88c890881430fc401180ab07ea080481b807920420e1c6c78823021a09cc8ef407991c2008c81983ef01560fac81b82010306116a032d0c3084d00a61c384d510a5008e050838700ca00a47148045003e3a8c01184792076040c15992a70a763e5c54980750bc60404810834315c20adc65c80d706d2233440c80c100be1c4c8508079061205a2080c045003e3a8c1d9912b07d640cc66b8287206e3efc22c8abe814300a423c92a7008a007c751853b1526011434a8e2880534ca404a9021008a49f481d857f003e3a8c0158029261e3efa041c3df2059015602a80aa80530acc8198cd708ba4c640144055812a408401290cb16ca40bc40c8fbf214a19fc0808045193a01bc0508f6f070e0d2c814402581d20094714805502163fb202ac09520420004019809b265240ec819805501060adc814881910960ce2085c0251c52025481090cb103e00b422a80e9112901962c0857d04964082012c10f01d240847558fed0006432c40c884b171211ac411879f0f72009402e845506921c94085822501b63dbc0e880430f12082c032838710a635540008077080a40b2105c09104163a8a087c10f04970fb481d410f814a009422a80e90cda09fc08787b7115622fc1f59036814b001c7f64055812a0152000c0451d46007c055802d08d200e469090cb1032208c40f90a70f7222a48c783e3207640b42f0820b00160f4430383f3206e1c5c4d493930996154c31186690ece0002039d3411f7d002e005807321f20292105c27f044a3d547f641c584322a720a6c14d23ba0d7a0e1c83f195906de02c84251f0e455a0d8c09b00b106be0228250832b016c13c940f079500fe0b58f4112620b5c36d85ed007e3d020b5cf41048a4ca40918bd70bd9045e9948e30807f2f5c20e803e80b74a94055403f93a61514122805b092a0a7c01f405b80b616ac1bb40df867a0cec0c440d981b237442308e3281bb1cfc22e874881b311743ff40d7805615d2067c0e5015502ce06f832118290236254920e81133dec248406d9e821b6c5aa4045819e02cc02282b3064213c406c4045819e02cc02280d7035e023406e8117011201b402c8497200a059e1278c4a822f037405980cf0b4e483a067c413083e011406b808d1432108c08b81670ee6230c25e8ccf058e06d437e81b1056a05ac0e28521019e070c0c482a682d7047406f80ee82cf0b04155411781ae023416b81af008a03642908c4b011a) (ReplayFast.packedGroup 6 0x89c06f89c517721c8c175809d032a06c408e40df8166107403c40b38556312c37b86f901661b742e3808c816708bc04682ab0166271417581450e5a312c61d822f023a46843b99343051a1be437e908502de0fac1ef81ed013a037c0ce805301ca09e46e58efb03f63b1206fd1a10496007c71880df058641f44c68ceb19e600b402140b3828a0aac3968c4b1876073c159822f023a46843b9828d09e21bdc37e8c55059e06bc25e8133038a05bc1f580b305b602ac0ce8a330642262a117c2ab210a027c00b82cf006a0acc12e872d028a04748d0877326860a342788c4b0dfa0fac05980ab1a6e28cc11782c3007e292a146c2ab0a361cb2117c537008e1cb49da809e845750141c5422782fa2aaa112c17d1ed907fe15287e481ef1d4c07b41b1836235c20f8c1bd222d074e0d8872c837b045402341b18a3e011a057c311015d056e8d0815a81d7088c075419d81e20f2c0008399003d04f6332813c82fb106c02340ed80c60402023c047033a05f415140478cba026c07682af008d055e0de81b902ad067693e81b0808f011c15391a0808f197404d804700b105f60e9809b0682067432e822b02fa1de430e83f101da1ca49ac81f1044a0dec0b740ed83fe19749088201044e11e48909163002a0fc42218632818b03b406241ff845e07fc14682b705310a36146861d0c2a026c1f8865d264e2b0c9ac859f0b92089215bc22f097507fe32e809b03fe01e2113c65d013602fc03c82b7044e07fe11581fe844f0f5c20682270b590ade1f8865d07c248442c4936723890ad6260818918990abe1d18078855b197463c424fa79a1a2412742ab8cba026c0e4421b9af6086a153c65d03e10a961f8867c8533026c101428d8cba026c0ce80b9068206ba143d027275d09fe59189ef14622c84666816684eb35b4364903e84b713d48e542558d8e03ba129c23d035d094616e8254838b0bcc0294045808a0712032c04500c9002e022800a829b01140a64067808a019a127c0450635092e022835a834b01140d24027808a009a0e7c045039d072602281c8828b01140a240fb808a03ea123c04510a901c602280708457011416441df808a077a0bcc04502f108960228cda808f01140234219808a4ee2034c04500d1056e022815a841701145644203808a2892100c0451a3107d602286b083e301140fa41e3808a22d20eec0450d4d074e0229398839701141af41b7808a4fca0d9c045263d06ae0228ca6834f011434a4175808a4b2a05dc045017505be022842682d7011447c4169808a24020b3c0451231058e022891a82c301144764157808a244a09bc04511d504660228914821f0114490410d808a23c2085c045123d0416022890e8207011447b4101808a241207cc045127503a6022890c81cf011449a40e1808a24ca06bc04511fd033e02288fa8183011448140bd808a241a052c04511d1028602288f28123011449e4083808a23f203aca1d070901ce00081fd003d00a613a840f069d007e00f8e1d00460fb47154023803e38740038e0b010600044708e250d96008c71385fb0e5a1b8c5f640238142007e00f802908d202ac1828072803f00a404d8e2b003e389c396871713e5007e01484e70156007c6db8029013638ac6598819214e0f7c71080770c0e131c4108b65004638043368074804700a404d8e2b010600042bd834316ca380406d8de303a2164c01187ca80e711447114029814a382c00f8db70106000401480ab02c2389c03984970a8a1b1c2348ac7012215345514091808a244400f8db702c2389c0418001128602441f883df13be38ac71085e11032207485390f107a6339c263836680e700a405580a51c4a117c4b7402988f238ac70580830002029400f8db706a64a9c29d802900e637c2052c01f1b6e02946f882211c560f8471080bd1c46030423c80aa8183007c6db808300020f9c22980e91032133c06040bd803e36dc0528df1044238ac1f08e21017a206485392bd098e11e40558b6526823802060c3f11c4d02f600f8db70056020c000857b06ba0fc42318e26814b382c041853b254d007e05e80830002025c7058045003e02ac1f983ef1c4e387436380a4817b463c71540a58e2e0b12050c3eb1c39023601b80788107011433183710fa600dc1294079808a094a03ad3411c4501ce2bb82210bc6074c10185c10b6616fc039808300f23872039c66f1c0217042bb822100ea178c039800701b638746f1802b056e23341b480d710321bac0dc90a1195a323411580f905bd01ce2df85b30b8215dc11080750bc6080c70581f900f238740158073056e23341b487e31032200c8508cbd191901e62bb912b04e60f7403c40838686449415b407987d638841a38df10bc6074c7138717086a069c3ce90871c46119c33384c7226202aa014c53b1be200042fd80291b6e449c0b189748053178c0008e1d0af600ac97885ef111a0e1c0148853214e388467b85ca80e715dc2e0863f056e035c45b87d480df36745438a9915622ad45cd8aae802f198c32e87e50eea109400b806f210a032c62a807300f201640199155179e32748f9820480f3000c037407380de197462a93b10fca1dd48428017019607749a1872d26821514039833b063a06ac7bd40738cba01bc39685450eea4d0c00b80cb268231549d8834103363dea037c65d210a)) (q (ReplayFast.packedGroup 6 0x27fa017c0091391009e0048a0a804b00245a9401d801202fa00bc0790013107400b80090842037a00bc0030cc644ac8d08017006a00940eb8011082200741c0402580121084035401780120b4c8d08f43030d00260048173059a005c00ec56303b1005e0048173059a005c2b281d8802f05cc004833b05960b343bd81090cae009c00b82851aea0b9a00bc02f001205cc00e82450596104404282cd0566005c2108109246607640eb8a631a1e159c0088015217a060c1c08517192a12540128f41074a095a017c00702e5009e004824502e6104416680170842009c354813d023a00bc3838215007e001c0048173059a0cec3bd82cb0e0e01ec00e8411010a042432e8025016e13944d3403f901e014a017c1090cba148c89081d707f2004c5404027801209140b982cb0676104404282cd002e1084084865d06fa00bc0139121246607640eb832f0ace02ec2d280fd04563c241fc40278842002400b8173059a0b2c042801d08220914013802f834e258c0948125003d009e084865d2242444a00ec037001310448d0801d030e172c33180092342007425181450cba009c017803f0222451a01fc6632342007425181870a76016424b842102120aa2017c9db057203b40054027803a198c4cf401da342198c21081090cba001c00182cf006a007488980d0803b195c0048003059e00d43bd80c70e96001c15991a1028a104421081090b9635542e8801d261e320c01f8183004e13c40178cdf003e0c2c399402f8822195c3bd800300120b3c2e580c7028a1d2c6aa85d1003a4c3c0038c83007e27ca012c1090cba33cc67588531b7634dc02181e70fb1002602d8663004a14ec8d084110b96002424b84210212197431e9121049208a40178003055201cc2428cf319d636ec51181c2805f44848d08411004a172c331802f1e86214c01a4025804a00d48d08045059e061a022d1a1008900968d08025008b000c0c340258cba198c8d0912b00b60094033923107320002004c05b0cc61b8c02291a108221d5c10b82b30011011600393a0803b0b8c17285f720fa432400e804481ab03b44ed40d185660b2c24f8dbc818f4cd416b402b86aa00aa054c0a9018d026612882408117233c86240679422007a017c05b142100b60de82008057002c8d0802b005a221c01781b307e6107464e8fb100ce506403c8565143e5032017c88701de46841df80d107563fc41c3803307c63ec406a81090ace06947b180bf048208c43a9874d1fea0fcc0178e5e805b002c0158e8f005a022c64e8f632342107420d83bf02fa3ff406883ab1fe20f047fd838700660ac417b809908d630a46cc812d0f1638ec22088290b7e131c41d8a7514f23fe41ef8ff2813303443718bfa8117002c8d083c1077e1b8c20d817d01a20eac0198bfb05620bdc614812d06a211043a1874b201900b68d083bf01160f7c206841d075600cc01682b105ee30a414a883500f1022e8d0817d1ffa3fcc1fc85e10a2e46841e08ffb077e05f47fe857707563fc42c88345070e00cc64e8f6303a200b4235878b104e220433391d505620bdc3a18753041a30a2016d1a1083a106c1df80d117f6153403c402b812a002e0058e0d00560fb470d402b80163834015808b1c2200b407280ee8117002c1ee8e0c805b002c706802d01164c3c6ff408b801638342c5866f0116422c70c408b801638341f58e1711c2034422c85fb279217844438db50d1e038c453402d87ba3842015c3ef1b69002e0058e1b07e2385c0058e1b01160fd46da81e510461ea401582ad0059022e0058e1b0236011a016c01f02ba37ba005c1551b6a00b40998e1708c6002a016c223003d002e0aa8db5005604cc70b889f103a43c440f886b1152208c3d4800b00760d4c016857f0bf64f242af88c1216a156431e8e1127262e1400f808b04e609e435c811702ca37fc1c385bd0132143c07a8e1920e60cac18f869b23e609b20aac887001504ce1f983df1c2217840998db519662074071d0f101c504ce6c3800b0afe0d0c1f98db5026611741ef80d11c2217849878dff003e07543378223022e1c641c38c370f3a0fec1b2837f1c1d04ce1f98db5196620741ef90f11c221784071c0e3003d045e2bf81ad103a43c46da80e30bc238440998463022d04ce2bf81ad103a43c46da800b0446207c454815501d709cc531400b86a6002c0758353026503ae29d802c8017007c0778e0d01d6002c6da41338266002e7ff800a826703bc70684692196207c40e88a921e2007c1408155043e14ec6f7400b9c1a002c443846901dd002e6f08e190b260744706857f0686221c01c912707c603bc2f982731c22178444f88191046429c43f87b90cde19b40058dff1c262a2c303402d9bde04cc01680ee826736d470680eb003d00b69878dff005a007a08bc3df1c2d03960ac801e81bf131410140b3a1d6470c39d86cc813f0dac5f1408d8ee64032036c06302d1016e02d809f044a07240468ca880b7000c059817d044e31545d883b3016605f439683df036202cc0be8c55044e2ec46258bb90e46037c04e805b023a045a02dd12701ca02cc0be822701be2714175809d18962ee43918c55176230ec1c3870b036204744a38adb00da016c0af83a702663de47778f211e46088c0ea866f0bc20842099c4511e6e3d1c2f08223242d0396059817d1896) (ReplayFast.packedGroup 6 0x24021805706da019a004c06900ca009c084800900ce020c017830f2269020e04193b7001a0444032868d004d020e0328027022201ae343806a801301a428e80170052106c08d91a101a20a3c0048e4880d30194013811109f200d4282804309e20e5c00b406582220c9c033806509e214040e9804280cb042402b832700ce0704088805b00d6232443987bd00ca06c4021406580ae0c9c03381c101264d148dd802f03fe01ea02fca0d064e281202bc0690106017c0b58095064e1df4080868d001a015c214842b019e103c35484b501e6000c3724057812a0c9c08080570142019404680690106029409d83572329025606b805f00ae028403280a52406027a02fc05700be040419380d702d6030402b80a1011a068202fc0c10176028403280690106029402f80af1975015e02b8136811b01a40418065014a13dc27e80d7064e040202bc16b0176023406b876d00ca029403480830e1e21dc44e887110020d6408084f70276016c06084a700ae043437a83010ce20b84110864680af023406b80bb00ca02941ac805702010236193810102b202ec3b08065014a0c64034808309fa4974462889d0052191c0604069811a0c9c08080690052025406040698176023420781030c4601940528137064e040418c8159014201a49bc40958d0e05aa046c08d00ca029406b813701760d64080408d81ae011c37d8515011a07c40b580a10182019405284a70d16081c553800d02ea054c0864065812a019404fc05b02010196032800d0d1a05aa04ac065001a0304345816a80cb005c0d8813702b204049db80c1017616fc001911901ae030405d816b094e13fc9aa405f8d0e030202bc0470fc901468628cbf1899011638c8d44801b00341938045131600a44cd929d133901160288161037e0034022876f081e01140b0898d132a263a028c41b001b00344b1403f80be02a2011c5df0dde1bcc3ce400d808a0584011800d00b6265c01f899b01a6263c206824a807f003402d848e8047003402d848f02c2003402d899b007e265c023819304460144994802280a3023c11183330062048c29d80231d760002026c42b031900fe01f800d801a267201fc047007e13c4396403f801a265c01f8325009a014402d85c113b501460268997007e031c192404d932e00fc8888877113a00345e98623009a016c323899a809b103458e403f801a265c0b1805b133601444cb800d02c6016c4cd85bf26a900360b0870b001a180c4cb803f13160c3c9279261076d00fe0068057081a265c02691cb09e2083c1cb803e809b265c18181c1009a068c311898e809b13c427a8397041e2be2006c057132e003427883f323960c3c181898b038e298c8c28988801b01343018057132e011c00680650fe6472c187821d13163eac909829280cb265c02383bb1d7d003602680bf07f6180c4cb81c1008e023c1f783e3001a4884587400d8c061db40e081a3064a41a4603867520c2188405393630019013605f8057132e011c0a483890a2e0f5c8f2804d014648644c38991038e0bd4927404d8a2e0524026818280af265c02b8a3500ca13fc0924065946a180c0e081a3064a188c51785c1081a28b202bc997199a2672028c4a702cd0136274870307f100fe4cb803f163a096c58c403f8c460134450803f17de2c9a026c9970eda070443c87f30a8100fe0568623132e1db40e0880711422fbc944864b11c6239457e86010bfa0c8c0a086f523ce20dc02882210ce6163c01f809f00ae158435f846f05221a8a005c02b001500f6114801c80534464166809d009a2f8425c9329096a1b4c36d840f005200f41cb84eb064e001c6aa813d0b4a086a01ec397023900a62078be1013607343c28095016a221c48e802900ca00f408f40b5839a379c57983ef03ee274a04acbe1265207343c28327023a02541258267053608fc07d4095823a02540258266812b1a3406a404d864e144428e83b50f0a013404a840f02661aa401b9278812b0c9c288851d076a12d4956404d864e144428e83b523420b3408e809d0a8a0fac06c804d00a600cc10b404da3420b3401b81450099017618b894e809b092c4a7831713b500ce01b828e80634684015c03306520efc0158caf02fa062c018837501de09d41c78cd6805703841df8329195e025402e8033193a00c401580dd03f23b42019c3290066076c2b28c9d05620bdc2ad8017003a02d4105804d038e4c22070c3bf065232bc371803302fa0174563801d002e4a6c88c856501c22ce40e387450376327450f40e1978203840888a6d048e0db433a8bc709e249d447340ef81de09543648f4a82bf04244bb8973016716fc0e080b2807f057c01f40e782222e8c5e189eb01cd057e0b18b2b13d62c720aec0031e85056e4af8603008505660808603017505564ed8603023505161f58216827b151417e413383d6502436e406d815a47bc83c4009801201b2096c00904a504a6004824e824b002413f411b8012275a032c00900c9045e00481e0820f00240834111801227ba07dc00901f50426004897481fb00240ef40f5801205e2076c00902b50396004819681c7002422b40d180120d8a063c009235502fe004816e817700240b440b78012290a03dc009137101e600489e280d7002450440678012280a022c0091331010e004895a807f002459640358012))) (q (q (ReplayFast.packedGroup 6 0x24c00480130042031418980ad001a4c4c206802913ca0af44d140218a02008200cc019000600ce01981170062004c01a801f00e63d8201ac01304c2088c00d4019806600340e3802d03b2298c2b28567008235d41bc828300310006000801c8067002c00e402f8002004c12f913d17b1008600491c100ad002e01c8013004201c43a683e307e60534000841b00163ffc018802d176a255c5a04021812e221c01c8013002e071c0ed8b390aca1d1450f83f302fd002e1f98039002600bc038800b012e013a005c039012e0f8c443800b00421d040a680328043008404b8013005e000420d84bf001611fc83b8887036a2914021400b8072004c01780810042025c000841b097e04bc1f183a70e5e221c1f784971ffe023c016828b0112044400587430e96180c39580e6805f0f8c0008021074e1cbc1f7802d012e221c24b8fff011e1d34017828b0222002c301841b176a039a019d341008500be01c83e3029a4d0404b88870085002e000800b005a004c9c0402980ae00244f080b313c9008604b80148003005c01780210d720a3c2e18033006a00a4000802d0006025c273800d1cfa28ea01ac021005e00cc8d086b9051e025c89080508067008435c828f2232011401a402f80421ae41478013005e055419380bf04be00cc022c029040500ce08d80210b7e00bc0aa8327017e004c12f86b9051e00a401086b9051e0004111832700421ae414784a9012e3ae2017c0210d72005c147811b005a004c2df802f202a0cf419d80330002276c19380bf0c7202e4022805580060032022c013005a00bc80a827305ce09e47f1402f806237aa014c0210d7213148d08017047208dc0109119067a0cec001912109ce0034173819d05aa16fc08d4021808a00840188029004a000c89084e7002e00340eb81d9138a2a140ce40298946004c02280170efe434c0cd91150a9a00dc0148887005e078c9988205008500a60108031008a005c01b80510efe00a46e94051805a26dc99b8223026a3e92021c1130085013e2a68016808b011400b4035802600d2022d1a1008a0cf419d8025004200b489084e7012e000c0ec81d7003a444c0068563002206741c08b8701720b9a022d11901bd01060178992806700c400740258066005a010c9d900b6005c04289db02aa005c00781170041003e0168013001e009201ac25f017d0096001800d062a3e4a010c03102aa006e01680131bd64e0a009c013002e04540098017039a1e140bb853b0042446406d8003001a006613d801901623f041108f82803309ec74082811ca5005601880588027011c01080190062448400b801d07f2045c11d801309ce4c3c09080590ac600540f9860f05a100564e28de88027007411e80130ada159c0ec81db00060a24008834d0432019c0f94013808e008400c853b22420fe42788017022e00c4009800300b21ebc01a8015004a006c4e280450082257a022c17b167242f407f87431ef501060238017022e00c403980410606290405b80bd0cea180c580401b802e045c018801b063201ca00dc017022e00c400d830100e5006e0238017022e00c4020801a804b011c1fc805b0a2a2cfc9fc805080372d44012810f012619d200ac013006a005413880ca802b005400d8c6b03b500d629d8021008e000c00b801922420fe489d89930b46148a009c53b0042011c00e823b047a005c08b801922420fe400681d91e86075c2b181e9002600540328c67067a0cec04c90b70352067c26e911f1a1e3c22010c3f3003a08f400b8021067e00bc8938887019603dc0da81c7036e3ffc04b81cd0062016424b8fb10aca463c890808f0e5a348c0a88ba1006a0114027821b01cd013e4af8049860226f2022c8db00e60c0c18c894a8043007411d8017005e3ec42b38563224e00e444383f3004201fc0d58143019631fc1214021910e449c00e823b047a3ec42b1853b009214bc065401987c60f7c02a83e1003a08ec00b91210062045c00c833d0676057406d84e700060a7c16e872d0596060c00681a9033a1394206812913b5006600b811700320f7c0c18031175200841f0807300823704396804512bd010603981fd141d00660188ba900420f7c1f0801d047a005c987842f0e5a365400c8b39009e112c020404f80e61a843638a0e803300c402c8e3d22422ea41f0842f223a04842b28563002e4c3c6ca83df0e5a008410c8073009e07cc00c83df002e10644d7840d0e320c0c18c871b069e41bc41a80e4809f00c42178ba907c2008410c8073002e0cfc3a1930f1b2a0f7c396803b00aa007411d81e9009e06041b9895704121a82033c2631bd1019601887af04fa01ca02ac01700aa0ec40ec4055802e01541d881d680ab0f7c00b8785039a158c00881f30052007411d823d17c2106c71e82b48087032c006402f910e3ec401c91270ac62a6c01781cb036606dc0d581f305e201f43a68241003900be89380cb04ca025c88c8a9b1f62159c2b28039005e09dc9db8b390e820074921814f02e204c425f40358c7202e41d4402f805e051c03f81b6805f025c02c802f038e084a017c09700a9009e54d800c8013042402b811100ca009c00480430126019c0348035032200bc014806a80d3019c032802702120024021831900ae024c034840f0a2201e4056882d027201ec8e883e31d41019e03280270212) (ReplayFast.packedGroup 5 0x154139833b000e298c1e282bf00160cec139899324e6004c134808b245a0272005c007067a0cec1398f430ad243842d5839104860a7c15081a9007609ac01a809c8013001c00b805504e6298c004801300160b2c04e81850bd9002e02a8009002e09cc0088a630026000c24b803f0016007201fc0550012005c139801114c6004c00384b3087e17b404e400b84e60cec1698943007e002c12f80288023139c0038055002e002400882cb04e60f34009401180aa0024009801d00aa09cc00b833b05a6001c1e2800903b2075c01f85630022097c03a401385aa004c13c8281019a3a52009c01f03f63a6a004c05504e6010c0248a630096002416a827300963d0c1658013008a0422025c1cf04e604b412482cf0476106c11a829f03d206a41dc805b020e148c26e809880930154139811d0026015400380db078a41fc00b82cb02120b54022c5bf12ed010e00b805504e63d0c16580130e5a05b2004c0c9047608f4004403f846e021a01cc0fd1c9100369db800c806b001c7a0402f8382015a014c10912e625dc573896c8043006401083b1002d008601183872342007c00c91df0a6e0a3c0688e4d00421c6402f4021870e00641938001253a25e200cc0190b860e1c010802380c6015a010c28f2342006e2548a20803304ac00e8387000204241c38001004217041c3800115ae04643b68c912386006c03189950e7221d4438887706c20a1c55e883110be1eb444e872f01ea063c053839f0032487c1e38ad10afe21940a584f3024d008656b81c10231003e43b87ad007e2274438885f09f6134402683af0de6179c2dd85b30b82003c3fe401b80c60e7200cc0630185003e21584f3222221dc3d6803f113a21c442f876d11a648ac0f7928900c201dc01184fb09a604fc3c740038006005a004c33d0465000e01480030a6e12fc004805b000614dc0148019001e0e54291400f80120274014801909d6003c166811d0096001c4e9400f801200a427580370efe4cc414d877f21a6066401b8c3b05de0274987912113a50026004805b007100260018019092e077404e801d005e003c29f84ff10e6225c0048603166228dc0858ccd147d003e4af80490041002e0dc8056800700241df80030c06003c1de801a8007010c01a841b003a0efc0228093009e00340058002809f00741df83130026002c08b8e6a8007004c001811704c1011607c805b0121010e35c8039883600a425f403580320efc01a9119064e257c0ad800e806b00644ac40298032125c25b84b3005200244ac895d081a07745738950805312cc25b849703ea015c04e8093005228140048057081a01b44f0402980ae)) (q (ReplayFast.packedGroup 4 0x3e60780048013125c0048002801b002400080212795002600b8047000200dc002854d12860c5c07592db0155000e00083c902bd000602a8017223200240008003001700ac02c40098012096400487d3002e00dc004c015092e25cc004805b003225ac017800a801325cc24b8009003200340748109023200bc573840d0209003600c8497038225ac005c40d0051002602b803112e600f400b8497001a250c0ab8109275e21c440088750ff21db446b88d512f2140c00484b7013a25c4007840d12da188c92b892f0f32093443781fb251e48044b2802712cd002608481a712d617041ce836100720072003c27301d9001600291a10016002400b833b00aa09cc04b80070046007c0ec8a630ace0104939826f01e1002e004800500aa09cc0008023003e04242e08e4d012e370c531838f1bb90026002800100120c9c02d81a701c6006a004c009000a000400b805504e6276c53181a70082007c17f8a98801300140008017067a01541398009064e016c4a187e5268601ba004c00500aa276c02e805504e6014c002c031000a002402a827314c6005c04b833b1aea264c009822d05050016004805504e6002c5318017012e05ec0a481831aea0cf419d8f4301b6151414b84bf002208f414e818900090046937840d01f5002e04b80170012) (q (ReplayFast.packedGroup 1 0x15c0238001001e001c0058009092e000a004c0090019001e004804700020014006828f000d00160128004801b016c4bc4009808e000400680090016) (ReplayFast.packedGroup 0 0x4001802d001d000e00b80330006001c04d841b0009001e00b91190007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30428 : (runProg 6 (evenMask 217) (s30428,get4 s30428 0) p30428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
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
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h12 h20 h58 h76 h82 h84 h86 h88 h94 h102 h104 h106 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30428 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7657,(R u1 Z4 1)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R Z5050 u12 12) u76 76),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R Z2001 u40 40),Z6007,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2766,(R Z6807 u94 94),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u58 Z1307 58),(R Z5326 u86 86),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2219,Z6155,Z2219,Z2219⟩,⟨(R Z2961 u122 122),(R Z6960 u94 94),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4748 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1508,Z5534,Z1508,Z1508⟩,⟨Z2361,Z6480,Z2361,Z2361⟩,⟨(R u127 Z3163 127),Z7108,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4962 u12 12) u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1814,(R Z5772 u106 106),Z1814,Z1814⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6660,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨(R u127 Z3298 127),Z7395,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R Z7694 u94 94),Z35⟩,⟨Z1086,(R Z5086 u86 86),Z1086,Z1086⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6054,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u63 Z2808 63),(R Z6831 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3831,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1376,(R Z5365 u86 86),Z1376,Z1376⟩,⟨Z2248,(R Z6252 u94 94),Z2248,Z2248⟩,⟨(R u63 Z3037 63),(R Z6988 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4848,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5568 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2394 102),(R Z6521 u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3211,Z7128,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4981 u12 12) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1845 104),(R Z5821 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2624 113),Z6692,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3372,Z7450,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3670,Z7737,Z88⟩,⟨Z1181,Z5134,Z1181,Z1181⟩,⟨(R Z2134 u106 106),Z6084,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2870,Z6870,Z2870,Z2870⟩⟩,⟨⟨Z364,Z3874,Z364,Z364⟩,⟨Z1407,(R (R Z5398 u86 86) u106 106),Z1407,Z1407⟩,⟨(R (R Z2292 u76 76) u106 106),Z6310,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u58 Z3082 58),Z7034,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u15 Z634 15),Z4903,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1655 u94 94),Z5661,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2478 u40 40),Z6558,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3248 127),Z7158,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5004 u12 12) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1863 104),(R Z5848 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u20 Z2666 20),Z6727,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3456,(R Z7586 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3735,Z7764,(R u20 Z153 20)⟩,⟨Z1264,(R Z5165 u106 106),Z1264,Z1264⟩,⟨(R u58 Z2152 58),(R Z6126 u94 94),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u88 Z2903 88),Z6896,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z406,(R Z4396 u106 106),Z406,Z406⟩,⟨Z1471,Z5430,Z1471,Z1471⟩,⟨Z2339,Z6432,Z2339,Z2339⟩,⟨(R Z3120 u122 122),Z7074,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z689,(R (R (R Z4937 u12 12) u76 76) u86 86),Z689,Z689⟩,⟨Z1765,Z5731,Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6595,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R Z7332 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5032 u12 12) u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5882,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2706 49),Z6767,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,Z7628,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3604,Z7674,(R u1 Z8 1)⟩,⟨Z1046,(R (R Z5054 u12 12) u76 76),Z1046,Z1046⟩,⟨(R u104 Z2013 104),Z6019,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2776 u38 38),Z6816,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3774,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1328 82),(R (R Z5333 u86 86) u106 106),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2230,Z6160,Z2230,Z2230⟩,⟨(R u58 Z2978 58),Z6968,(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4761 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1512,Z5541,Z1512,Z1512⟩,⟨(R Z2370 u38 38),(R Z6495 u94 94),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3175,Z7113,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4967 u12 12) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1820,Z5777,Z1820,Z1820⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6666,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3317,Z7421,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R Z7702 u94 94),(R u1 Z40 1)⟩,⟨Z1129,Z5103,Z1129,Z1129⟩,⟨Z2083,(R Z6060 u94 94),Z2083,Z2083⟩,⟨(R u63 Z2826 63),(R Z6836 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3847,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1388,(R Z5372 u86 86),Z1388,Z1388⟩,⟨Z2256,Z6260,Z2256,Z2256⟩,⟨(R u127 Z3050 127),Z6993,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4864,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5581,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6528 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3226 u94 94) u122 122),Z7133,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4987 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1850 104),Z5831,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2635 113),Z6703,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,Z7481,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,Z7743,(R u1 Z104 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5138,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2140,Z6091,Z2140,Z2140⟩,⟨(R (R Z2883 u24 24) u40 40),Z6878,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3880,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1424,(R (R Z5402 u86 86) u106 106),Z1424,Z1424⟩,⟨Z2300,Z6330,Z2300,Z2300⟩,⟨(R u58 Z3087 58),(R Z7057 u94 94),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4908 u12 12) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5688 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u104 Z2497 104),Z6563,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3252 127),Z7163,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5009 u12 12) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1885,Z5853,Z1885,Z1885⟩,⟨Z2681,Z6733,Z2681,Z2681⟩,⟨Z3464,Z7592,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3745,Z7813,(R Z189 u76 76)⟩,⟨(R Z1282 u81 81),(R Z5174 u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u58 Z2156 58),Z6131,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u58 (R u49 Z2914 49) 58),Z6917,(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4733 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1493,Z5469,Z1493,Z1493⟩,⟨Z2343,(R Z6450 u94 94),Z2343,Z2343⟩,⟨Z3124,Z7080,Z3124,Z3124⟩⟩,⟨⟨Z694,(R (R (R Z4941 u12 12) u76 76) u86 86),Z694,Z694⟩,⟨Z1783,Z5747,Z1783,Z1783⟩,⟨(R u113 Z2528 113),Z6610,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),(R Z7343 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z960,(R (R (R Z5036 u12 12) u76 76) u106 106),Z960,Z960⟩,⟨(R u102 Z1959 102),Z5955,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2719 49),Z6775,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,(R Z7638 u94 94),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,Z7680,(R u65 Z19 65)⟩,⟨Z1064,(R Z5074 u86 86),Z1064,Z1064⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6030,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2781,Z6821,Z2781,Z2781⟩⟩,⟨⟨Z249,Z3814,Z249,Z249⟩,⟨Z1357,(R Z5342 u86 86),Z1357,Z1357⟩,⟨Z2238,Z6164,Z2238,Z2238⟩,⟨(R u58 Z2987 58),Z6974,(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨Z484,(R (R Z4792 u86 86) u106 106),Z484,Z484⟩,⟨Z1516,Z5547,Z1516,Z1516⟩,⟨(R u102 Z2376 102),(R Z6503 u94 94),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u58 Z3184 58),(R Z7118 u94 94),(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1827,Z5784,Z1827,Z1827⟩,⟨(R u49 Z2597 49),Z6675,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3322,Z7431,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R Z7723 u94 94),(R u65 Z63 65)⟩,⟨(R Z1153 u24 24),(R Z5108 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2104,Z6067,Z2104,Z2104⟩,⟨(R u127 Z2846 127),Z6842,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3855,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1393,(R Z5378 u86 86),Z1393,Z1393⟩,⟨(R Z2267 u12 12),Z6279,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3061 127),Z6998,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4884 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1606,Z5597,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6540,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),Z7141,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4992 u12 12) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1854,(R Z5838 u106 106),Z1854,Z1854⟩,⟨Z2652,Z6716,Z2652,Z2652⟩,⟨Z3399,Z7573,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,Z7754,(R u65 Z118 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5146,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u58 Z2144 58),Z6106,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u104 Z2888 104),Z6886,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z390,Z3885,Z390,Z390⟩,⟨(R Z1442 u84 84),(R Z5410 u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2317,Z6344,Z2317,Z2317⟩,⟨Z3106,Z7063,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4913 u12 12) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5704,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2510 49),Z6579,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),Z7168,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),Z5859,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2694,Z6738,Z2694,Z2694⟩,⟨Z3510,Z7602,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3758,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1287 u81 81),Z5183,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2198,Z6139,Z2198,Z2198⟩,⟨(R u49 Z2926 49),Z6927,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4739 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1497 u94 94),Z5486,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2348,Z6456,Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z7098,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z706,(R (R (R Z4946 u12 12) u76 76) u86 86),Z706,Z706⟩,⟨Z1789,(R Z5761 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2537 113),Z6616,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),(R Z7351 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R (R Z5040 u12 12) u76 76) u106 106),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5984,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2738 113),(R Z6782 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,Z7643,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7689 u94 94),(R u65 Z24 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5078 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u104 Z2064 104),Z6039,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u102 Z2791 102),Z6826,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3826,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1369,(R Z5353 u86 86),Z1369,Z1369⟩,⟨Z2243,Z6244,Z2243,Z2243⟩,⟨(R u58 Z2991 58),Z6979,(R u58 Z2991 58),(R u58 Z2991 58)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4819 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1520,Z5561,Z1520,Z1520⟩,⟨Z2384,(R Z6514 u94 94),Z2384,Z2384⟩,⟨(R u58 Z3195 58),(R Z7123 u94 94),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4976 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1834,Z5788,Z1834,Z1834⟩,⟨(R u49 Z2610 49),Z6682,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,Z7444,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3663,(R Z7728 u94 94),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u88 Z1159 88),Z5117,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2125,Z6079,Z2125,Z2125⟩,⟨(R u127 Z2852 127),Z6846,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3862,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u20 Z1399 20),(R (R Z5390 u86 86) u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2285,Z6286,Z2285,Z2285⟩,⟨Z3071,Z7028,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),Z4897,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),Z5652,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2470,Z6551,Z2470,Z2470⟩,⟨(R u63 Z3238 63),Z7147,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4999 u12 12) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1858,(R Z5842 u106 106),Z1858,Z1858⟩,⟨(R u20 Z2657 20),Z6721,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3420,(R Z7580 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3725,Z7759,(R u65 Z129 65)⟩,⟨Z1257,Z5153,Z1257,Z1257⟩,⟨(R u58 Z2148 58),Z6120,(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u104 Z2897 104),Z6891,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R (R Z4093 u12 12) u76 76) u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1447,(R Z5414 u86 86),Z1447,Z1447⟩,⟨Z2327,Z6412,Z2327,Z2327⟩,⟨Z3116,Z7069,Z3116,Z3116⟩⟩,⟨⟨Z676,(R (R Z4917 u12 12) u76 76),Z676,Z676⟩,⟨(R Z1735 u38 38),Z5713,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2518 49),Z6587,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),Z7304,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R Z5019 u12 12) u76 76),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R u102 Z1906 102),Z5869,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2698 u84 84),Z6743,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3524,Z7621,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3762,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u58 Z1295 58),Z5190,(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2212,Z6148,Z2212,Z2212⟩,⟨(R u113 Z2953 113),Z6936,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4744 u12 12) u76 76) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,Z5527,Z1504,Z1504⟩,⟨Z2354,Z6472,Z2354,Z2354⟩,⟨(R u127 Z3152 127),Z7103,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z715,(R (R (R Z4951 u12 12) u76 76) u86 86),Z715,Z715⟩,⟨Z1800,(R Z5768 u106 106),Z1800,Z1800⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6624,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨(R u127 Z3294 127),Z7365,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u20 Z979 20),(R (R Z5044 u12 12) u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u102 Z1975 102),Z5991,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2745 113),Z6789,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,Z7648,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7658,(R u1 Z5 1)⟩,⟨Z1023,(R (R Z5051 u12 12) u76 76),Z1023,Z1023⟩,⟨(R Z2002 u40 40),Z6010,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2768,Z6808,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1316 82),(R Z5328 u86 86),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2223,Z6156,Z2223,Z2223⟩,⟨(R u58 Z2966 58),Z6961,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨Z459,(R (R Z4749 u12 12) u76 76),Z459,Z459⟩,⟨Z1509,(R Z5535 u106 106),Z1509,Z1509⟩,⟨Z2364,Z6486,Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z7109,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4963 u12 12) u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1815,(R Z5773 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2568 113),Z6662,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3299 127),(R Z7412 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R Z7695 u94 94),(R u1 Z36 1)⟩,⟨Z1096,(R Z5087 u86 86),Z1096,Z1096⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6056,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u63 Z2814 63),(R Z6833 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3832,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1381,(R (R Z5366 u86 86) u106 106),Z1381,Z1381⟩,⟨Z2250,Z6254,Z2250,Z2250⟩,⟨Z3042,(R Z6989 u94 94),Z3042,Z3042⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4849,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5571 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2397 u106 106),(R Z6522 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3217,Z7129,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4983 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1847,(R Z5822 u106 106),Z1847,Z1847⟩,⟨(R u113 Z2632 113),Z6695,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,Z7451,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,Z7738,(R u1 Z91 1)⟩,⟨(R u88 Z1216 88),Z5135,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2135,Z6087,Z2135,Z2135⟩,⟨(R Z2880 u40 40),Z6874,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3875,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u20 Z1409 20),(R (R Z5399 u86 86) u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2293 u76 76),Z6311,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u58 Z3083 58),Z7053,(R u58 Z3083 58),(R u58 Z3083 58)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4905 u12 12) u76 76) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5662,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2479 u40 40),Z6559,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3249 127),Z7159,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5005 u12 12) u76 76) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1864,(R Z5849 u106 106),Z1864,Z1864⟩,⟨(R u20 Z2667 20),Z6728,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3458,Z7588,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3738,Z7766,(R u20 Z160 20)⟩,⟨Z1265,Z5166,Z1265,Z1265⟩,⟨(R u58 Z2153 58),(R Z6127 u94 94),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6897,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z408 1),Z4417,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1490,Z5442,Z1490,Z1490⟩,⟨Z2340,Z6436,Z2340,Z2340⟩,⟨(R Z3121 u122 122),Z7077,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z690,(R (R (R Z4938 u12 12) u76 76) u86 86),Z690,Z690⟩,⟨Z1770,(R Z5733 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2525 113),Z6596,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z7333,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z935,(R (R Z5033 u12 12) u76 76),Z935,Z935⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5890,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2707 49),(R Z6768 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,Z7630,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7676,(R u1 Z12 1)⟩,⟨Z1048,(R (R Z5055 u12 12) u76 76),Z1048,Z1048⟩,⟨Z2029,Z6020,Z2029,Z2029⟩,⟨(R Z2777 u38 38),(R Z6818 u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5339 u86 86),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2235,Z6161,Z2235,Z2235⟩,⟨(R u58 Z2981 58),Z6969,(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R Z481 u12 12),Z4767,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1513,Z5543,Z1513,Z1513⟩,⟨(R Z2372 u38 38),(R Z6496 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3177,Z7114,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4968 u12 12) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1821,Z5779,Z1821,Z1821⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6667,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3318,(R Z7423 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R Z7703 u94 94),(R u1 Z42 1)⟩,⟨Z1141,Z5104,Z1141,Z1141⟩,⟨Z2084,Z6062,Z2084,Z2084⟩,⟨(R u127 Z2834 127),(R Z6837 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3848,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1389,(R Z5374 u86 86),Z1389,Z1389⟩,⟨Z2259,Z6264,Z2259,Z2259⟩,⟨(R u127 Z3051 127),Z6995,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4866,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5583,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6535,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u94 94),Z7134,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4988 u12 12) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1851 104),Z5832,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2636 113),Z6704,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,Z7484,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,Z7744,(R u65 Z115 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5141 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2141,Z6092,Z2141,Z2141⟩,⟨(R (R Z2884 u24 24) u40 40),Z6879,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3881,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1427,(R Z5404 u86 86),Z1427,Z1427⟩,⟨Z2303,Z6332,Z2303,Z2303⟩,⟨Z3091,Z7058,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4909 u12 12) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5689 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u104 Z2498 104),Z6564,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3253 127),Z7164,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5010 u12 12) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1887,Z5855,Z1887,Z1887⟩,⟨Z2684,Z6735,Z2684,Z2684⟩,⟨Z3465,Z7593,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3746,Z7835,(R Z190 u84 84)⟩,⟨(R Z1283 u81 81),(R Z5175 u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2189,Z6132,Z2189,Z2189⟩,⟨(R u58 (R u49 Z2917 49) 58),Z6920,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4735 u12 12) u76 76) u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1494 u94 94),Z5470,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2344,(R Z6452 u94 94),Z2344,Z2344⟩,⟨(R u63 Z3125 63),Z7095,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z695,(R (R (R Z4942 u12 12) u76 76) u86 86),Z695,Z695⟩,⟨Z1786,Z5749,Z1786,Z1786⟩,⟨(R u113 Z2530 113),Z6611,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R Z7348 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z961,(R (R (R Z5037 u12 12) u76 76) u106 106),Z961,Z961⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5959,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2727 113),Z6777,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3543,(R Z7639 u94 94),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,Z7683,(R u65 Z20 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5075 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6031,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u102 Z2782 102),Z6823,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z261,Z3816,Z261,Z261⟩,⟨Z1363,(R Z5349 u86 86),Z1363,Z1363⟩,⟨Z2240,Z6234,Z2240,Z2240⟩,⟨(R u58 Z2988 58),Z6976,(R u58 Z2988 58),(R u58 Z2988 58)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4795 u86 86),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1517,Z5548,Z1517,Z1517⟩,⟨Z2377,(R Z6504 u94 94),Z2377,Z2377⟩,⟨(R u58 Z3188 58),(R Z7119 u94 94),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4973 u12 12) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1828,Z5785,Z1828,Z1828⟩,⟨(R u49 Z2598 49),Z6676,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3323,Z7432,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3658,(R Z7724 u94 94),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1154 u24 24),Z5111,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2107,Z6068,Z2107,Z2107⟩,⟨(R u127 Z2847 127),Z6843,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3858,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1394,(R Z5379 u86 86),Z1394,Z1394⟩,⟨Z2273,Z6280,Z2273,Z2273⟩,⟨(R u127 Z3062 127),Z6999,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4887 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1628 u24 24),(R Z5610 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6546,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),Z7142,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4994 u12 12) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z1855 104),(R Z5839 u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u20 Z2654 20),Z6718,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3412,Z7576,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,Z7755,(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5147,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2145,Z6108,Z2145,Z2145⟩,⟨(R u104 Z2891 104),Z6888,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3886,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5411 u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2318,(R Z6405 u94 94),Z2318,Z2318⟩,⟨Z3107,Z7064,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,Z5706,Z1712,Z1712⟩,⟨(R u49 Z2511 49),Z6580,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),Z7170,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5015 u12 12) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),Z5864,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2695 u84 84),Z6739,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3515,Z7603,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z194,Z3759,Z194,Z194⟩,⟨Z1288,Z5186,Z1288,Z1288⟩,⟨Z2205,Z6140,Z2205,Z2205⟩,⟨(R u49 Z2927 49),Z6929,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4740 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1501,Z5520,Z1501,Z1501⟩,⟨Z2349,Z6460,Z2349,Z2349⟩,⟨(R u63 Z3136 63),Z7099,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z708,(R (R (R Z4948 u12 12) u76 76) u86 86),Z708,Z708⟩,⟨Z1791,Z5764,Z1791,Z1791⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6619,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3291 127),Z7356,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R (R Z5041 u12 12) u76 76) u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5987 u94 94),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2739 113),Z6783,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,Z7644,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7691 u94 94),(R u65 Z25 65)⟩,⟨(R Z1075 u81 81),(R (R Z5081 u86 86) u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6040,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u102 Z2793 102),Z6827,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3828,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1370,(R Z5361 u86 86),Z1370,Z1370⟩,⟨Z2244,Z6246,Z2244,Z2244⟩,⟨Z3018,Z6980,Z3018,Z3018⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4825,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1521,Z5562,Z1521,Z1521⟩,⟨(R u102 Z2388 102),(R Z6515 u94 94),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u58 Z3196 58),(R Z7124 u94 94),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4977 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1838,(R Z5817 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2621 113),Z6683,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3327,Z7445,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3665,(R Z7730 u94 94),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 Z1161 88),Z5127,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2130 u106 106),Z6080,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2855,Z6851,Z2855,Z2855⟩⟩,⟨⟨Z349,Z3864,Z349,Z349⟩,⟨Z1401,(R Z5393 u86 86),Z1401,Z1401⟩,⟨(R Z2289 u106 106),Z6288,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u58 Z3073 58),Z7029,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u15 Z622 15),Z4899,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1649 88),Z5653,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2475 u40 40),Z6552,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3241 63),Z7148,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5000 u12 12) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1859,(R Z5843 u106 106),Z1859,Z1859⟩,⟨(R u20 Z2660 20),Z6722,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3451,(R Z7583 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,Z7760,(R u65 Z130 65)⟩,⟨Z1259,Z5154,Z1259,Z1259⟩,⟨Z2149,Z6122,Z2149,Z2149⟩,⟨(R u88 Z2898 88),Z6892,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 Z397 104),(R (R (R Z4096 u12 12) u76 76) u106 106),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1452,(R Z5415 u86 86),Z1452,Z1452⟩,⟨Z2328,Z6416,Z2328,Z2328⟩,⟨Z3117,Z7070,Z3117,Z3117⟩⟩,⟨⟨Z682,(R (R Z4918 u12 12) u76 76),Z682,Z682⟩,⟨Z1736,Z5714,Z1736,Z1736⟩,⟨(R u49 Z2519 49),Z6588,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3261 127),Z7305,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R Z5020 u12 12) u76 76),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1923,Z5870,Z1923,Z1923⟩,⟨(R Z2699 u84 84),Z6744,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3525,Z7624,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3763,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u58 Z1298 58),Z5191,(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2214,Z6150,Z2214,Z2214⟩,⟨(R u113 Z2955 113),Z6941,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4745 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1505,Z5528,Z1505,Z1505⟩,⟨Z2355,Z6474,Z2355,Z2355⟩,⟨(R u127 Z3153 127),Z7104,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4956 u12 12) u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1808,(R Z5769 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2544 49),Z6654,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3295 127),Z7389,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u20 Z980 20),(R (R Z5045 u12 12) u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1977,Z5996,Z1977,Z1977⟩,⟨Z2753,Z6790,Z2753,Z2753⟩,⟨Z3577,Z7649,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z7662,(R u1 Z6 1)⟩,⟨Z1025,(R (R Z5052 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u104 Z2004 104),Z6015,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2774 u38 38),Z6809,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3771,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1317,(R Z5329 u86 86),Z1317,Z1317⟩,⟨Z2224,Z6158,Z2224,Z2224⟩,⟨(R u58 Z2976 58),Z6963,(R u58 Z2976 58),(R u58 Z2976 58)⟩⟩,⟨⟨Z465,(R (R Z4750 u12 12) u76 76),Z465,Z465⟩,⟨Z1510,Z5538,Z1510,Z1510⟩,⟨Z2367,Z6488,Z2367,Z2367⟩,⟨(R u127 Z3165 127),Z7110,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4964 u12 12) u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1817,Z5774,Z1817,Z1817⟩,⟨(R u113 Z2570 113),Z6663,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3300 127),Z7413,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R Z7697 u94 94),(R u1 Z37 1)⟩,⟨(R (R Z1098 u18 18) u24 24),Z5090,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6058 u94 94),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z2815 63),(R Z6834 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3842,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1382,(R Z5369 u86 86),Z1382,Z1382⟩,⟨Z2253,Z6255,Z2253,Z2253⟩,⟨(R u127 Z3045 127),(R Z6990 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,Z4855,Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5577,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2401,(R Z6526 u94 94),Z2401,Z2401⟩,⟨(R Z3224 u122 122),Z7131,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4984 u12 12) u76 76) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1848,Z5824,Z1848,Z1848⟩,⟨(R u113 Z2633 113),Z6696,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3376,Z7458,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3683,Z7739,(R u1 Z92 1)⟩,⟨(R u88 Z1217 88),Z5136,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2138,Z6088,Z2138,Z2138⟩,⟨(R Z2881 u24 24),Z6875,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3877,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u20 Z1412 20),(R (R Z5400 u86 86) u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6312,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u58 Z3085 58),Z7055,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4906 u12 12) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5665 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2491 104),Z6560,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3250 127),Z7160,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5006 u12 12) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1868,(R Z5850 u106 106),Z1868,Z1868⟩,⟨Z2668,Z6729,Z2668,Z2668⟩,⟨Z3460,Z7589,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3739,Z7788,(R Z163 u12 12)⟩,⟨Z1267,Z5171,Z1267,Z1267⟩,⟨Z2154,(R Z6128 u94 94),Z2154,Z2154⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6898,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z411 1),Z4419,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1491,Z5463,Z1491,Z1491⟩,⟨Z2341,Z6440,Z2341,Z2341⟩,⟨Z3122,Z7078,Z3122,Z3122⟩⟩,⟨⟨Z691,(R (R (R Z4939 u12 12) u76 76) u86 86),Z691,Z691⟩,⟨Z1771,Z5743,Z1771,Z1771⟩,⟨(R u113 Z2526 113),Z6607,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),Z7338,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z936,(R (R Z5034 u12 12) u76 76),Z936,Z936⟩,⟨(R u102 Z1955 102),Z5930,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2712 49),Z6769,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3539,(R Z7633 u94 94),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,Z7678,(R u1 Z15 1)⟩,⟨Z1049,(R (R Z5056 u12 12) u76 76),Z1049,Z1049⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6023,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R Z2778 u38 38),Z6819,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z244,Z3810,Z244,Z244⟩,⟨Z1341,(R Z5340 u86 86),Z1341,Z1341⟩,⟨Z2236,Z6162,Z2236,Z2236⟩,⟨(R u58 Z2984 58),(R Z6971 u94 94),(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4789 u86 86),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1514,(R Z5544 u106 106),Z1514,Z1514⟩,⟨(R Z2373 u38 38),(R Z6499 u94 94),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u58 Z3182 58),Z7115,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4969 u12 12) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1822,Z5781,Z1822,Z1822⟩,⟨Z2594,Z6668,Z2594,Z2594⟩,⟨Z3320,Z7424,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R Z7709 u94 94),(R u1 Z44 1)⟩,⟨(R Z1150 u24 24),Z5105,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2095,Z6063,Z2095,Z2095⟩,⟨(R u127 Z2840 127),Z6839,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3849,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1390,(R (R Z5375 u86 86) u106 106),Z1390,Z1390⟩,⟨Z2263,Z6272,Z2263,Z2263⟩,⟨(R u127 Z3056 127),Z6996,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4879,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5585,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6536,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3228 u94 94) u122 122),Z7135,(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4989 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1852,Z5833,Z1852,Z1852⟩,⟨Z2645,Z6713,Z2645,Z2645⟩,⟨Z3395,Z7486,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3701,Z7745,(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5144,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u58 Z2142 58),Z6094,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6881,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z386 104),Z3883,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1433,(R Z5407 u86 86),Z1433,Z1433⟩,⟨Z2312,Z6336,Z2312,Z2312⟩,⟨Z3096,Z7060,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4910 u12 12) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5698,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2503,Z6571,Z2503,Z2503⟩,⟨(R u127 Z3254 127),Z7165,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5011 u12 12) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1892 u38 38),Z5856,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2687,Z6736,Z2687,Z2687⟩,⟨Z3467,Z7594,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3747,Z7846,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1285 u81 81),(R Z5176 u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2191,Z6135,Z2191,Z2191⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6921 u94 94),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4737 u12 12) u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1495 u94 94),Z5471,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2345,Z6454,Z2345,Z2345⟩,⟨(R u63 Z3126 63),(R Z7096 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z702,(R (R (R Z4944 u12 12) u76 76) u86 86),Z702,Z702⟩,⟨Z1787,Z5750,Z1787,Z1787⟩,⟨(R u113 Z2531 113),Z6612,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R Z7349 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R (R Z5038 u12 12) u76 76) u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5960,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2731 113),Z6780,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R Z7640 u94 94),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7685,(R u65 Z21 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5076 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u104 Z2062 104),Z6032,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u102 Z2787 102),Z6824,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3817,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1364,(R Z5351 u86 86),Z1364,Z1364⟩,⟨Z2241,Z6236,Z2241,Z2241⟩,⟨(R u58 Z2989 58),Z6977,(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨Z491,(R Z4797 u86 86),Z491,Z491⟩,⟨Z1518,Z5550,Z1518,Z1518⟩,⟨(R u102 Z2382 102),(R Z6511 u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u58 Z3190 58),(R Z7120 u94 94),(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4974 u12 12) u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1832,Z5786,Z1832,Z1832⟩,⟨(R u49 Z2607 49),Z6678,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3324,(R Z7439 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3660,(R Z7725 u94 94),(R u65 Z65 65)⟩,⟨(R u88 Z1156 88),Z5114,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2108,Z6071,Z2108,Z2108⟩,⟨(R u127 Z2849 127),Z6844,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3860,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1395,(R Z5380 u86 86),Z1395,Z1395⟩,⟨Z2274,Z6282,Z2274,Z2274⟩,⟨(R u127 Z3063 127),Z7006,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4888 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1629,Z5613,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6547,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),Z7143,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1856 104),(R Z5840 u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2655,Z6719,Z2655,Z2655⟩,⟨Z3417,(R Z7578 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,Z7756,(R u65 Z127 65)⟩,⟨Z1235,(R Z5150 u106 106),Z1235,Z1235⟩,⟨(R u58 Z2146 58),Z6110,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u88 Z2892 88),Z6889,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4057 u12 12) u76 76) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5412 u86 86),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2319,(R Z6407 u94 94),Z2319,Z2319⟩,⟨Z3114,Z7065,Z3114,Z3114⟩⟩,⟨⟨Z669,(R (R Z4915 u12 12) u76 76),Z669,Z669⟩,⟨(R Z1733 u38 38),Z5707,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2514 49),Z6582,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),Z7295,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5017 u12 12) u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z5865,Z1897,Z1897⟩,⟨(R Z2696 u84 84),Z6740,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3517,Z7608,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3760,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u58 Z1292 58),Z5188,(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2210,Z6146,Z2210,Z2210⟩,⟨(R u49 Z2932 49),Z6930,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4741 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1502,Z5521,Z1502,Z1502⟩,⟨Z2351,Z6464,Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z7101,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z710,(R (R (R Z4949 u12 12) u76 76) u86 86),Z710,Z710⟩,⟨Z1796,Z5765,Z1796,Z1796⟩,⟨Z2541,Z6620,Z2541,Z2541⟩,⟨(R u127 Z3292 127),Z7357,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z5042 u12 12) u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5988 u94 94),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2743 113),Z6784,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,Z7646,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R Z7692 u94 94),(R u65 Z28 65)⟩,⟨Z1084,(R Z5083 u86 86),Z1084,Z1084⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6043,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u102 Z2796 102),(R Z6829 u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3829,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1371,(R Z5362 u86 86),Z1371,Z1371⟩,⟨Z2245,Z6248,Z2245,Z2245⟩,⟨(R u63 Z3024 63),(R Z6982 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4834,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1522,Z5565,Z1522,Z1522⟩,⟨(R u102 Z2389 102),(R Z6519 u94 94),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3197,(R Z7125 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4978 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1843 u40 40),(R Z5818 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2622 113),Z6684,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3352,Z7448,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,Z7733,(R u65 Z70 65)⟩,⟨(R u88 Z1162 88),Z5128,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2131 u106 106),Z6082,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2859,Z6853,Z2859,Z2859⟩⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,⟨(R u20 Z1403 20),(R Z5395 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6304,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u58 Z3074 58),Z7031,(R u58 Z3074 58),(R u58 Z3074 58)⟩⟩,⟨⟨(R u15 Z630 15),Z4900,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u88 Z1650 88),(R Z5656 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2476 u40 40),Z6555,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3244 63),Z7149,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5001 u12 12) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1861 104),(R Z5845 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2664,Z6725,Z2664,Z2664⟩,⟨Z3452,(R Z7584 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3729,Z7761,Z141⟩,⟨Z1260,Z5155,Z1260,Z1260⟩,⟨(R u58 Z2150 58),Z6124,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6893,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4309 u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1464,(R Z5416 u86 86),Z1464,Z1464⟩,⟨Z2331,Z6428,Z2331,Z2331⟩,⟨(R Z3118 u122 122),(R Z7071 u94 94),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z686,(R (R Z4919 u12 12) u76 76),Z686,Z686⟩,⟨(R Z1737 u38 38),Z5715,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2520 49),Z6591,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3263 127),(R Z7321 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R (R Z5029 u12 12) u76 76) u106 106),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5871,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2700,Z6745,Z2700,Z2700⟩,⟨Z3528,Z7625,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u58 Z1301 58),Z5192,(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2217,Z6151,Z2217,Z2217⟩,⟨(R u113 Z2956 113),Z6943,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4746 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1506,Z5531,Z1506,Z1506⟩,⟨Z2358,Z6476,Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z7105,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z719,(R (R Z4958 u12 12) u76 76),Z719,Z719⟩,⟨Z1812,(R Z5770 u106 106),Z1812,Z1812⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6656,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨(R u127 Z3296 127),Z7390,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z5047 u12 12) u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1989,Z5999,Z1989,Z1989⟩,⟨Z2757,Z6791,Z2757,Z2757⟩,⟨Z3578,Z7650,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,Z7673,(R u1 Z7 1)⟩,⟨Z1038,(R (R Z5053 u12 12) u76 76),Z1038,Z1038⟩,⟨(R u104 Z2009 104),Z6016,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2775,Z6815,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1322 82),(R Z5330 u86 86),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2229,Z6159,Z2229,Z2229⟩,⟨(R u58 Z2977 58),Z6967,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨Z478,Z4756,Z478,Z478⟩,⟨Z1511,Z5539,Z1511,Z1511⟩,⟨(R Z2369 u38 38),(R Z6494 u94 94),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3166 127),Z7112,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4966 u12 12) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1818,Z5775,Z1818,Z1818⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6664,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3316,Z7417,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R Z7700 u94 94),(R u1 Z39 1)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5092,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u104 Z2081 104),(R Z6059 u94 94),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z2820 63),(R Z6835 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3845,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1387,(R Z5371 u86 86),Z1387,Z1387⟩,⟨Z2254,Z6256,Z2254,Z2254⟩,⟨(R u127 Z3049 127),Z6992,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4861 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5580,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6527 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3225 u94 94) u122 122),Z7132,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4985 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1849 104),Z5828,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2634 113),Z6702,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,Z7480,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,Z7742,(R u1 Z103 1)⟩,⟨(R u88 Z1228 88),Z5137,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u58 Z2139 58),Z6090,(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6876,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3879,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1421,(R (R Z5401 u86 86) u106 106),Z1421,Z1421⟩,⟨Z2295,Z6328,Z2295,Z2295⟩,⟨(R u58 Z3086 58),Z7056,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4907 u12 12) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5671,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2493,Z6562,Z2493,Z2493⟩,⟨(R u127 Z3251 127),Z7161,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5008 u12 12) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,(R Z5852 u106 106),Z1871,Z1871⟩,⟨Z2678,Z6732,Z2678,Z2678⟩,⟨Z3462,Z7591,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3742,Z7794,(R (R Z188 u76 76) u84 84)⟩,⟨Z1268,(R Z5173 u106 106),Z1268,Z1268⟩,⟨(R u58 Z2155 58),Z6130,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨Z2912,Z6899,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),(R Z4665 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1492,Z5465,Z1492,Z1492⟩,⟨Z2342,Z6444,Z2342,Z2342⟩,⟨(R Z3123 u122 122),Z7079,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z693,(R (R (R Z4940 u12 12) u76 76) u86 86),Z693,Z693⟩,⟨Z1782,Z5746,Z1782,Z1782⟩,⟨(R u113 Z2527 113),Z6608,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z7341,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z937,(R (R Z5035 u12 12) u76 76),Z937,Z937⟩,⟨(R u102 Z1958 102),Z5935,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2717 49),Z6774,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3540,(R Z7637 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z7679,(R u1 Z18 1)⟩,⟨Z1063,(R Z5073 u86 86),Z1063,Z1063⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6024,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2779 u38 38),Z6820,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z247,Z3813,Z247,Z247⟩,⟨Z1343,(R Z5341 u86 86),Z1343,Z1343⟩,⟨Z2237,Z6163,Z2237,Z2237⟩,⟨(R u58 Z2986 58),Z6972,(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4791 u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1515,Z5546,Z1515,Z1515⟩,⟨(R Z2374 u38 38),(R Z6500 u94 94),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u58 Z3183 58),Z7116,(R u58 Z3183 58),(R u58 Z3183 58)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4971 u12 12) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1826,Z5783,Z1826,Z1826⟩,⟨(R u49 Z2596 49),Z6674,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3321,Z7429,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R Z7720 u94 94),(R u65 Z62 65)⟩,⟨(R Z1151 u24 24),Z5107,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2096,Z6064,Z2096,Z2096⟩,⟨(R u127 Z2841 127),Z6840,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1392,(R Z5377 u86 86),Z1392,Z1392⟩,⟨(R Z2264 u12 12),Z6276,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3057 127),Z6997,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4883 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5587,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6539,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R Z3229 u94 94) u122 122),Z7140,(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4990 u12 12) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1853,Z5834,Z1853,Z1853⟩,⟨Z2647,Z6715,Z2647,Z2647⟩,⟨Z3397,(R Z7567 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,Z7746,(R u65 Z117 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5145,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2143,Z6095,Z2143,Z2143⟩,⟨Z2886,Z6885,Z2886,Z2886⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3884,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5408 u86 86),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2313,Z6338,Z2313,Z2313⟩,⟨Z3105,Z7062,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4911 u12 12) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5701,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2509 49),Z6572,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),Z7167,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5013 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1893 u38 38),Z5858,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2690,(R Z6737 u94 94),Z2690,Z2690⟩,⟨Z3508,Z7595,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3756,Z7849,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1286 u81 81),(R Z5177 u106 106),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2197,Z6136,Z2197,Z2197⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6922,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4738 u12 12) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1496 u94 94),Z5472,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2347,Z6455,Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z7097,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z704,(R (R (R (R Z4945 u12 12) u76 76) u86 86) u106 106),Z704,Z704⟩,⟨Z1788,Z5751,Z1788,Z1788⟩,⟨(R u113 Z2534 113),Z6615,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z7350 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R (R Z5039 u12 12) u76 76) u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5968,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2733 113),Z6781,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3557,(R Z7641 u94 94),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7688 u94 94),(R u65 Z23 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5077 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u104 Z2063 104),Z6038,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2790,Z6825,Z2790,Z2790⟩⟩,⟨⟨(R Z270 u38 38),Z3823,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1366,(R Z5352 u86 86),Z1366,Z1366⟩,⟨Z2242,Z6242,Z2242,Z2242⟩,⟨(R u58 Z2990 58),Z6978,(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨Z502,(R Z4798 u86 86),Z502,Z502⟩,⟨Z1519,(R Z5559 u106 106),Z1519,Z1519⟩,⟨(R u102 Z2383 102),(R Z6512 u94 94),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u58 Z3194 58),(R Z7122 u94 94),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4975 u12 12) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1833,Z5787,Z1833,Z1833⟩,⟨(R u49 Z2609 49),Z6680,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3325,(R Z7441 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R Z7727 u94 94),(R u65 Z66 65)⟩,⟨(R u88 Z1158 88),Z5115,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2121,Z6078,Z2121,Z2121⟩,⟨(R u127 Z2850 127),Z6845,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3861,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1396 20),(R Z5381 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2276,Z6284,Z2276,Z2276⟩,⟨Z3068,Z7027,Z3068,Z3068⟩⟩,⟨⟨Z618,Z4894,Z618,Z618⟩,⟨(R Z1630 u24 24),(R Z5636 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2454,Z6548,Z2454,Z2454⟩,⟨(R u63 Z3237 63),Z7146,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z758,(R (R Z4998 u12 12) u76 76),Z758,Z758⟩,⟨(R u104 Z1857 104),(R Z5841 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u20 Z2656 20),(R Z6720 u94 94),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3418,(R Z7579 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,Z7757,(R u65 Z128 65)⟩,⟨Z1236,Z5152,Z1236,Z1236⟩,⟨Z2147,Z6112,Z2147,Z2147⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6890 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4059 u12 12) u76 76) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5413 u86 86),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2326,(R Z6408 u94 94),Z2326,Z2326⟩,⟨Z3115,Z7066,Z3115,Z3115⟩⟩,⟨⟨Z671,(R (R Z4916 u12 12) u76 76),Z671,Z671⟩,⟨(R Z1734 u38 38),(R Z5710 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2515 49),Z6584,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R Z7296 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R Z5018 u12 12) u76 76),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R u102 Z1899 102),Z5868,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2697 u84 84),Z6742,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3521,Z7618,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3761,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1294,Z5189,Z1294,Z1294⟩,⟨Z2211,Z6147,Z2211,Z2211⟩,⟨(R u113 Z2952 113),Z6934,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4743 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1503,Z5522,Z1503,Z1503⟩,⟨Z2352,Z6470,Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z7102,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z712,(R (R (R Z4950 u12 12) u76 76) u86 86),Z712,Z712⟩,⟨Z1799,Z5767,Z1799,Z1799⟩,⟨(R u49 Z2542 49),Z6623,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3293 127),Z7360,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u20 Z978 20),(R (R Z5043 u12 12) u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u102 Z1967 102),Z5990,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2744 113),Z6788,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,Z7647,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3637,(R Z7693 u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨Z1085,(R Z5084 u86 86),Z1085,Z1085⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6052,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z2801 u86 86),(R Z6830 u94 94),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u102 Z282 102),Z3830,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1375,(R Z5363 u86 86),Z1375,Z1375⟩,⟨Z2247,(R Z6250 u94 94),Z2247,Z2247⟩,⟨(R u63 Z3025 63),(R Z6987 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4841,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1553,(R Z5567 u106 106),Z1553,Z1553⟩,⟨Z2390,(R Z6520 u94 94),Z2390,Z2390⟩,⟨Z3201,(R Z7126 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4980 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1844 u40 40),(R Z5819 u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2623 113),Z6691,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3359,Z7449,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3668,Z7736,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 Z1165 88),Z5130,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2133 u106 106),Z6083,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2860,Z6854,Z2860,Z2860⟩⟩,⟨⟨Z354,Z3868,Z354,Z354⟩,⟨(R u20 Z1405 20),(R Z5396 u86 86),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6308 u94 94),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3079,Z7032,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z631 15),Z4902,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u88 Z1652 88),Z5659,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2477,Z6556,Z2477,Z2477⟩,⟨(R u63 Z3247 63),Z7150,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5002 u12 12) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1862 104),(R Z5846 u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u20 Z2665 20),Z6726,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3455,(R Z7585 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3733,Z7763,(R u20 Z147 20)⟩,⟨Z1262,Z5156,Z1262,Z1262⟩,⟨Z2151,(R Z6125 u94 94),Z2151,Z2151⟩,⟨(R u104 Z2902 104),Z6895,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4311 u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1470,(R Z5417 u86 86),Z1470,Z1470⟩,⟨Z2338,Z6430,Z2338,Z2338⟩,⟨(R Z3119 u122 122),Z7072,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z688,(R (R Z4920 u12 12) u76 76),Z688,Z688⟩,⟨(R Z1762 u106 106),Z5716,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2521 49),Z6592,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3265 63),Z7322,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z917,(R (R Z5030 u12 12) u76 76),Z917,Z917⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5872,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2705 49),Z6746,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3534,Z7627,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3765,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u58 Z1304 58),(R Z5317 u86 86),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2218,Z6152,Z2218,Z2218⟩,⟨(R u113 Z2958 113),Z6959,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4747 u12 12) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1507,Z5532,Z1507,Z1507⟩,⟨Z2360,Z6479,Z2360,Z2360⟩,⟨(R u127 Z3162 127),(R Z7107 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4959 u12 12) u76 76) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1813,(R Z5771 u106 106),Z1813,Z1813⟩,⟨(R u49 Z2547 49),Z6659,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3297 127),Z7392,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R Z5048 u12 12) u76 76),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z1990,Z6000,Z1990,Z1990⟩,⟨Z2762,Z6806,Z2762,Z2762⟩,⟨Z3579,Z7655,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30428 ok30428)
