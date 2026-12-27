import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s14271 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 891803993469665318) (lf 155655) (lf 155655)) (lf 65424633258023) (lf 16577781975) (lf 1134992876326354972)) (node (lf 10134659219) (lf 11806208975238779568160) (lf 2023615) (lf 105014500835336)) (node (lf 14698127515) (lf 8120901657) (lf 13086605328) (lf 1044943978019749958)) (node (lf 1319065) (lf 16040911047) (lf 10469212176) (lf 1062952873400696840))) (node (node (node (lf 10000375941) (lf 8707836081472738623544) (lf 10000375941) (lf 10000375941)) (lf 35188197736472) (lf 1153058410315055288) (lf 136347495432238)) (node (lf 10268876933) (lf 7047012361) (lf 3522833) (lf 12818743304)) (node (lf 85837127663781805736280076) (lf 1126020867820241050) (lf 89620398735384) (lf 115461539659858)) (node (lf 32438747488267) (lf 7181262891) (lf 14630469648) (lf 1044956066809085960))) (node (node (node (lf 5033517067) (lf 8560262136579375169606) (lf 5033517067) (lf 5033517067)) (lf 32439015923739) (lf 16846119099) (lf 12482773050)) (node (lf 12282159239) (lf 1663175) (lf 3359035) (lf 990896930777956364)) (node (lf 8117414155484147122316) (lf 2105565) (lf 100066497396790) (lf 909804095508938760)) (node (lf 1941645) (lf 1958123) (lf 10200924184) (lf 8707691942095406694412))) (node (node (lf 1171471) (lf 1548475) (lf 9445872513899808129212) (lf 138546787516480)) (node (lf 119307817394325) (lf 103367511432038939215052822) (lf 3457393) (lf 972882534281707562)) (node (lf 1564833) (lf 1892515) (lf 14631329882) (lf 1044932977064558600)) (node (lf 12550824083) (lf 1126035163082014898) (lf 1116976278525575192) (lf 8560262104693537964044)))) (node (node (node (node (lf 1138821) (lf 7453376416366379712562) (lf 1138821) (lf 1138821)) (lf 100617327796375) (lf 2039929) (lf 138548935098396)) (node (lf 12013723795) (lf 11806492703664705568800) (lf 8658067569) (lf 108858027065352)) (node (lf 14698111115) (lf 136903762043033) (lf 107214866432016) (lf 108859436556358)) (node (lf 1368103) (lf 15503777959) (lf 376848) (lf 990900775847247880))) (node (node (node (lf 11208351879) (lf 7969885255928744820796) (lf 11208351879) (lf 11208351879)) (lf 12416639129) (lf 2056315) (lf 917550)) (node (lf 1677910023) (lf 7181393995) (lf 3522841) (lf 860280996711710732)) (node (lf 103914386186389) (lf 6241869853) (lf 878301993364799516) (lf 1062968266563772504)) (node (lf 58278008938506) (lf 16040943819) (lf 138546787516432) (lf 129750157590536))) (node (node (node (lf 11476787339) (lf 8707908146763358076998) (lf 11476787339) (lf 11476787339)) (lf 7010609527555859234970) (lf 68727329366077) (lf 12483166266)) (node (lf 1253401) (lf 1630351) (lf 3440961) (lf 1062926485121916940)) (node (lf 270351) (lf 140752254075040) (lf 100066497790006) (lf 1062926485121237000)) (node (lf 61026049810471) (lf 1657395039200723052) (lf 819738702581776408) (lf 7969840193544191967244))) (node (node (lf 1171591) (lf 16980091067) (lf 1056879) (lf 14630649946)) (node (lf 972878684850667668) (lf 135804116164807) (lf 3424633) (lf 105014769909802)) (node (lf 1237135) (lf 1990851) (lf 16913031292) (lf 945857082320945160)) (node (lf 12416606357) (lf 8322482293) (lf 85766202310684) (lf 8707908114877520871436)))) (node (node (node (node (lf 1138823) (lf 7969885253729721565240) (lf 1138823) (lf 1138823)) (lf 9076653869361651925142) (lf 70926621024313) (lf 9298275991627431346204)) (node (lf 14161436819) (lf 15503909063) (lf 8657969217) (lf 118760074313736)) (node (lf 33537319477261) (lf 104576584825608357357961242) (lf 117658683621392) (lf 1062960575552520266)) (node (lf 12282290311) (lf 65978214719590) (lf 1116992771199516688) (lf 972888576092618760))) (node (node (node (lf 13356032135) (lf 8707773033276978577468) (lf 13356032135) (lf 13356032135)) (lf 136901614297241) (lf 16980599027) (lf 12214337590)) (node (lf 3691175943) (lf 15772246155) (lf 3359007) (lf 846753702135431180)) (node (lf 103914654638229) (lf 16980353243) (lf 89620667564060) (lf 1062977068226936936)) (node (lf 1053944578863022218) (lf 1941613) (lf 6862891440528599253016) (lf 8707529812508821061644))) (node (node (node (lf 7453250302387237781643) (lf 8707836091368343273546) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 9224227823600260169882) (lf 139105067180253) (lf 9298276008120105762874)) (node (lf 84626873552489231146975240) (lf 62677934825490) (lf 3547567) (lf 945860935041040404)) (node (lf 778267) (lf 7651278950) (lf 1116994973108994106) (lf 91267250044936)) (node (lf 1466419) (lf 7852679251) (lf 10201071640) (lf 7969885229540465754124))) (node (node (lf 1224996691971768328) (lf 16980091037) (lf 115457138689183988937637950) (lf 138555109113976)) (node (lf 3959660571) (lf 972895731106496662) (lf 3391869) (lf 990896933730746424)) (node (lf 2214830105) (lf 7449944167) (lf 702645106632753168) (lf 1062950674377408520)) (node (lf 12617973938) (lf 7986798679) (lf 100066027552796) (lf 8117459186528457113620)))) (node (node (node (node (lf 1597579) (lf 891813889074315320) (lf 1597579) (lf 1597579)) (lf 35737953558553) (lf 136905775325369) (lf 12482723886)) (node (lf 1879244821) (lf 1035945575395639430) (lf 3375377) (lf 127556167467016)) (node (lf 51131384569869) (lf 121510733439131) (lf 13087146000) (lf 972892981051457618)) (node (lf 1908903) (lf 7315742795) (lf 1135009369000722448) (lf 990907372917112840))) (node (node (node (lf 13195213348870) (lf 8560280145480326545468) (lf 13195213348870) (lf 13195213348870)) (lf 16711622809) (lf 16846315739) (lf 136351656640566)) (node (lf 12282175639) (lf 614413) (lf 3359023) (lf 909804096918732812)) (node (lf 121508719730837) (lf 138553297944732) (lf 1335342) (lf 666609712007053320)) (node (lf 15906349227) (lf 16980484325) (lf 702645112269930520) (lf 7453313345080875483148))) (node (node (node (lf 15394236637194) (lf 1044953868591235160) (lf 15394236637194) (lf 15394236637194)) (lf 68723570860061) (lf 139104127525053) (lf 16643981376)) (node (lf 84628054252200188107194376) (lf 1089988771729391762) (lf 3539291) (lf 972882534013272102)) (node (lf 86441664369572614215221262) (lf 1876163) (lf 10939662400) (lf 846774590507466760)) (node (lf 62676055515154) (lf 16577880243) (lf 119856968712216) (lf 8117477196528920117260))) (node (node (lf 5570207763) (lf 516151) (lf 2105535) (lf 127556167467103)) (node (lf 6107389979) (lf 1777753) (lf 3383707) (lf 972882535489667132)) (node (lf 4362346521) (lf 6912794663) (lf 10200743952) (lf 945859281344233480)) (node (lf 1499191) (lf 16712130775) (lf 9150422815860589019164) (lf 8707836061681529323540))))) (node (node (node (node (node (lf 155659) (lf 7748524317148222898218) (lf 155659) (lf 155659)) (lf 93696104730989123407855638) (lf 16577781943) (lf 119857237147676)) (node (lf 10403094675) (lf 11806492703664705601592) (lf 1958079) (lf 105015708942344)) (node (lf 12550627475) (lf 65976671059992) (lf 100066497314832) (lf 1062958376529264710)) (node (lf 1368227) (lf 16040911015) (lf 1134992876326060048) (lf 103361878130696))) (node (node (node (lf 9933258885) (lf 8560280143281303289912) (lf 9933258885) (lf 9933258885)) (lf 65974993100854) (lf 1121531562716496056) (lf 138546787123246)) (node (lf 10537312389) (lf 860249) (lf 3424531) (lf 7785406472)) (node (lf 85837127663780156267462668) (lf 1126020317460381850) (lf 13087473688) (lf 990910678095855704)) (node (lf 58827831894059) (lf 16040960235) (lf 917520) (lf 1062970465587003400))) (node (node (node (lf 9597722763) (lf 8707836089169320017990) (lf 9597722763) (lf 9597722763)) (lf 94905178124558541550665754) (lf 9298289549712696230074) (lf 102262098100282)) (node (lf 14429642887) (lf 1958091) (lf 3391803) (lf 990868890211549196)) (node (lf 8117414157133615890572) (lf 1810593) (lf 13087719478) (lf 972854491231649800)) (node (lf 15906349197) (lf 1958119) (lf 1116976278525034520) (lf 7305757406889440149516))) (node (node (lf 1140973579) (lf 12685107357) (lf 1139548160517701820) (lf 1135043453861691456)) (node (lf 119309428007061) (lf 119311441748167) (lf 3482023) (lf 972870984376451114)) (node (lf 1269911) (lf 1990891) (lf 1335408) (lf 1062947375842476040)) (node (lf 16308986035) (lf 68177774944370) (lf 1134990677303492632) (lf 8707836057283482812428)))) (node (node (node (node (lf 1204357) (lf 8560181060790966075442) (lf 1204357) (lf 1204357)) (lf 135801968418983) (lf 66528306077785) (lf 9150548916650155622428)) (node (lf 14161207443) (lf 1630403) (lf 8658067521) (lf 111063492804616)) (node (lf 14698373275) (lf 16711884953) (lf 10939269136) (lf 972888583004946506)) (node (lf 30239724199943) (lf 9076870068535266164902) (lf 136347495284752) (lf 1044943972181000200))) (node (node (node (lf 13355835527) (lf 8560181066288524214332) (lf 13355835527) (lf 13355835527)) (lf 16711622839) (lf 8389615707) (lf 16643981358)) (node (lf 3691192343) (lf 58280156684298) (lf 3440925) (lf 765688908842614796)) (node (lf 121506572230805) (lf 68725718605853) (lf 89620667170844) (lf 118760074543192)) (node (lf 12550758539) (lf 16040943787) (lf 1135043453861691408) (lf 6936642381429482881036))) (node (node (node (lf 11476885643) (lf 1044943972986585158) (lf 11476885643) (lf 11476885643)) (lf 9224227824150620029098) (lf 68727329235005) (lf 136351925076026)) (node (lf 31337759301641) (lf 130855441318030) (lf 3473729) (lf 105012756643852)) (node (lf 778273) (lf 876647) (lf 102265520652346) (lf 846758097832804360)) (node (lf 11142112669538808283150) (lf 1657395039200723048) (lf 837753097870065688) (lf 8560136003903971360780))) (node (node (lf 1224988445433233416) (lf 139100906021021) (lf 1007727) (lf 138553095848026)) (node (lf 972878685320454294) (lf 118211661586583) (lf 3449251) (lf 972882534818578482)) (node (lf 1564823) (lf 8929278100447367282850) (lf 117658683834454) (lf 972878680487821320)) (node (lf 12685041813) (lf 2023543) (lf 10469359644) (lf 7969840197942238478356)))) (node (node (node (node (lf 1204359) (lf 8117459206319666413624) (lf 1204359) (lf 1204359)) (lf 9076653869361651826838) (lf 66527500640313) (lf 12214255662)) (node (lf 1220629) (lf 14430036103) (lf 17249050873) (lf 118753631862792)) (node (lf 33537050976269) (lf 104576584825608357357895706) (lf 117660831105040) (lf 1062960569982378058)) (node (lf 15503646887) (lf 16712016103) (lf 102258876825616) (lf 1044946171204288520))) (node (node (node (lf 891803995751956615) (lf 8560235109484052758588) (lf 891803995751956615) (lf 891803995751956615)) (lf 1515673) (lf 16980599019) (lf 100063074844726)) (node (lf 5838921751) (lf 1053962173196812426) (lf 3473695) (lf 891817738975625228)) (node (lf 103914654638221) (lf 14832853149) (lf 1134996726765027356) (lf 127556167565416)) (node (lf 1548459) (lf 8389533805) (lf 702645109048705048) (lf 7305676342096147333132))) (node (node (node (lf 1155085) (lf 8560280153176907939914) (lf 1155085) (lf 1155085)) (lf 1548349) (lf 139105067049149) (lf 14362001472)) (node (lf 84628054252200188107210772) (lf 62678203260946) (lf 3539287) (lf 972882532805312532)) (node (lf 188431) (lf 1892581) (lf 1335360) (lf 846770192460890120)) (node (lf 32439284424723) (lf 7852679219) (lf 83570400428056) (lf 8560181039900245147660))) (node (node (lf 1543675923) (lf 1564735) (lf 2105595) (lf 1135043453861691504)) (node (lf 6107144219) (lf 1108004270019068054) (lf 3416479) (lf 1044940129259290680)) (node (lf 2214830097) (lf 7986815079) (lf 83565970915344) (lf 101162854842376)) (node (lf 12349489300) (lf 7986667575) (lf 9150404801462079504412) (lf 8707754996888236507156)))) (node (node (node (node (lf 1335443) (lf 7969903268128231079992) (lf 1335443) (lf 1335443)) (lf 66524816023607) (lf 141303956185305) (lf 1116994970222805038)) (node (lf 10268876947) (lf 729159) (lf 3440913) (lf 127550328922120)) (node (lf 85835946946058649289785356) (lf 138003407790235) (lf 136350381572112) (lf 972892974609006674)) (node (lf 1908921) (lf 7315742763) (lf 524304) (lf 1044953867785797640))) (node (node (node (lf 2885787659) (lf 8707908141265799938108) (lf 2885787659) (lf 2885787659)) (lf 1531963) (lf 16846315707) (lf 1116992771199991862)) (node (lf 14429659287) (lf 893021) (lf 3506479) (lf 945860934504169484)) (node (lf 6936696433977169445004) (lf 778331) (lf 1597486) (lf 828739301008310280)) (node (lf 15906201741) (lf 138554371817700) (lf 9150287705672744402968) (lf 7969822179145682452492))) (node (node (node (lf 10537246859) (lf 8707908158857985982556) (lf 10537246859) (lf 10537246859)) (lf 68723839311901) (lf 1153060609606910172) (lf 16912449600)) (node (lf 101715094462613) (lf 1089990970752647314) (lf 3514795) (lf 990896932522786854)) (node (lf 1319067) (lf 1876131) (lf 136350381572160) (lf 891810587452260360)) (node (lf 12550856883) (lf 16846315731) (lf 10201464856) (lf 8560199054298754662412))) (node (node (lf 3422773267) (lf 516143) (lf 2056439) (lf 105012755791880)) (node (lf 10537361555) (lf 8120901719) (lf 3506559) (lf 972880879981101116)) (node (lf 4362346513) (lf 16040927463) (lf 1116976278524854288) (lf 972880879511109640)) (node (lf 31339772796967) (lf 16712130743) (lf 10469507100) (lf 8560280123490093989908))))) (node (node (node (node (node (lf 1208041478) (lf 8560181056392919564330) (lf 1208041478) (lf 1208041478)) (lf 93696104730989123407757334) (lf 16577650871) (lf 10469900316)) (node (lf 12013707411) (lf 96718788228421268288241696) (lf 1153058960071049406) (lf 103360468844552)) (node (lf 14698111123) (lf 16711885015) (lf 107214597963792) (lf 1062958370959122502)) (node (lf 1400995) (lf 16577781959) (lf 102258474074128) (lf 945864778902454280))) (node (node (node (lf 2617319431) (lf 8707854095871248138296) (lf 2617319431) (lf 2617319431)) (lf 65974523314200) (lf 9445854497302006923448) (lf 14362001454)) (node (lf 702645114753925252) (lf 729097) (lf 3424537) (lf 860268902083624972)) (node (lf 85837127663781805736230924) (lf 1810525) (lf 89620399128600) (lf 1044953873624399960)) (node (lf 31888924565514) (lf 16846266603) (lf 16643981328) (lf 1062977062656868360))) (node (node (node (lf 10403029131) (lf 8560280150977884684358) (lf 10403029131) (lf 10403029131)) (lf 94905178124558541550600218) (lf 2072701) (lf 1116994970222854202)) (node (lf 14429905047) (lf 1663119) (lf 3375425) (lf 1044940126306500620)) (node (lf 270363) (lf 2105561) (lf 963877534855512118) (lf 990868890009567240)) (node (lf 129754989936780) (lf 13577380161132323242088) (lf 1134990677302951960) (lf 7453331359479384997900))) (node (node (lf 3154255887) (lf 16980091067) (lf 1153060608667254972) (lf 14362214486)) (node (lf 828750302635278484) (lf 135804250415315) (lf 3506545) (lf 1044928579018416170)) (node (lf 1269903) (lf 1925315) (lf 1597552) (lf 891813885987192840)) (node (lf 8929061901273685835922) (lf 8054022258) (lf 9298275989428408090648) (lf 8560280119092047478796)))) (node (node (node (node (lf 1335429) (lf 8560136028093227171896) (lf 1335429) (lf 1335429)) (lf 7010591510958326464662) (lf 66528306077753) (lf 1116978477548830748)) (node (lf 12013756563) (lf 1663171) (lf 8658034801) (lf 111057050353672)) (node (lf 8043618171440365453450) (lf 136354006220952) (lf 1335312) (lf 972888576562495562)) (node (lf 56628540203047) (lf 1908841) (lf 100059853537296) (lf 1062958370958917640))) (node (node (node (lf 11208417415) (lf 7748542341442337062972) (lf 11208417415) (lf 11208417415)) (lf 12416639129) (lf 8389615675) (lf 16912449582)) (node (lf 5838675991) (lf 15772377291) (lf 3490077) (lf 860285394758287372)) (node (lf 103914386186381) (lf 8389369885) (lf 10940022812) (lf 1062970465587028060)) (node (lf 15772115115) (lf 16846250187) (lf 702645107840745496) (lf 7453151215494289850380))) (node (node (node (lf 13624369291) (lf 8117540281008563880010) (lf 13624369291) (lf 13624369291)) (lf 9224227824150620029082) (lf 68726792364093) (lf 138550948364346)) (node (lf 31337759285257) (lf 1728595) (lf 3506497) (lf 76973599350796)) (node (lf 221207) (lf 942183) (lf 13087752250) (lf 990873288056143880)) (node (lf 11142328850567594852366) (lf 1657395039200706664) (lf 102264782405656) (lf 8707709956493916209164))) (node (node (lf 1224996691971784716) (lf 1548445) (lf 974959) (lf 16643981424)) (node (lf 972878685320454292) (lf 135804116066455) (lf 3473785) (lf 1062954527366152242)) (node (lf 1564815) (lf 15906709733) (lf 136350381572208) (lf 990893079265738760)) (node (lf 12685090965) (lf 8121147479) (lf 1116978477548290076) (lf 8117414150532183326740)))) (node (node (node (node (lf 1335431) (lf 8560181064089500958776) (lf 1335431) (lf 1335431)) (lf 9076653868811560468630) (lf 113643749955258445145505848) (lf 1116992771199516718)) (node (lf 1610784786) (lf 15503777927) (lf 2105597) (lf 120959097602056)) (node (lf 51129237020685) (lf 121510733439179) (lf 119857706909712) (lf 111063493148746)) (node (lf 1035927981061849222) (lf 16712016101) (lf 12482723856) (lf 1062960569982205960))) (node (node (node (lf 1677795335) (lf 8117540273311982485564) (lf 1677795335) (lf 1677795335)) (lf 2039993) (lf 16980599003) (lf 119858981978166)) (node (lf 10268893331) (lf 761931) (lf 3490079) (lf 891789698409218060)) (node (lf 103914386137229) (lf 139103053766813) (lf 107214597963822) (lf 129755190820972)) (node (lf 1400973) (lf 68177238007914) (lf 85772107743256) (lf 7305712370893166362636))) (node (node (node (lf 15944059559947) (lf 8707854105766852788298) (lf 15944059559947) (lf 15944059559947)) (lf 35738222026781) (lf 141304224653533) (lf 14630469696)) (node (lf 84628054252196339615170568) (lf 1089990970954113218) (lf 3359067) (lf 1062954525352886292)) (node (lf 778263) (lf 1925349) (lf 1597504) (lf 909820588183601160)) (node (lf 62676055539763) (lf 7718199347) (lf 1134990677303099416) (lf 8707754992490189996044))) (node (node (lf 1812111379) (lf 532543) (lf 2105591) (lf 105012756471820)) (node (lf 3959644179) (lf 1108004270018969750) (lf 3539325) (lf 1062954527768805432)) (node (lf 4362346525) (lf 7047274535) (lf 819738698689216528) (lf 891816085010481160)) (node (lf 12617924756) (lf 16712130803) (lf 102265050841116) (lf 8707773011286746021908)))) (node (node (node (node (lf 1597587) (lf 8117477220718175928376) (lf 1597587) (lf 1597587)) (lf 66524279136281) (lf 141303956054201) (lf 524334)) (node (lf 10537312403) (lf 860231) (lf 3457297) (lf 129755190755336)) (node (lf 85837127537679366701088780) (lf 1126020867820241098) (lf 138549404860432) (lf 1044950575089516626)) (node (lf 15570763942) (lf 7449960491) (lf 136347495432208) (lf 1062968266563715080))) (node (node (node (lf 5033287691) (lf 1044938475428446268) (lf 5033287691) (lf 5033287691)) (lf 33539064487979) (lf 16846250203) (lf 1135007169977909302)) (node (lf 12282159251) (lf 761869) (lf 3359031) (lf 972882532268441612)) (node (lf 8117414157133615939732) (lf 778327) (lf 837769597188259894) (lf 846753699786227720)) (node (lf 1548429) (lf 1957999) (lf 9297861658262689251352) (lf 8117396131735627300876))) (node (node (lf 10537246853) (lf 68174016389178) (lf 1153060609606910140) (lf 1135024762163740736)) (node (lf 119307280507029) (lf 1761367) (lf 3375473) (lf 1062954526560845862)) (node (lf 1319063) (lf 1925351) (lf 138549404860480) (lf 909824986230177800)) (node (lf 12282388627) (lf 16846315699) (lf 136349643374616) (lf 8707773006888699510796))) (node (node (lf 5570453523) (lf 1564859) (lf 2056431) (lf 76972189384712)) (node (lf 10537361547) (lf 5973401625) (lf 89620398407696) (lf 972886377539240006)) (node (lf 10805813401) (lf 16577798375) (lf 837755296490422288) (lf 990895278289027080)) (node (lf 31339772796951) (lf 16577880279) (lf 85769423683612) (lf 6936804525309719674918))))) (node (node (node (node (node (lf 1106053) (lf 891806192492920874) (lf 1106053) (lf 1106053)) (lf 101717107957911) (lf 9150697582724241866934) (lf 136349911810076)) (node (lf 14161191059) (lf 11806492703664705601568) (lf 8658067577) (lf 108864469516296)) (node (lf 12550627467) (lf 14564384921) (lf 102265520603152) (lf 108864469893190)) (node (lf 1466531) (lf 16577781927) (lf 4295344144) (lf 972886377069330440))) (node (node (node (lf 4765048839) (lf 7453376421863937851452) (lf 4765048839) (lf 4765048839)) (lf 1515703) (lf 1153058409375531192) (lf 14630469678)) (node (lf 1237015) (lf 860169) (lf 3490073) (lf 860278797688422412)) (node (lf 86322065875085) (lf 8389369947) (lf 1116982327987077144) (lf 1062968272133914712)) (node (lf 58277203632138) (lf 15906726091) (lf 16912449552) (lf 127551134302216))) (node (node (node (lf 13624254603) (lf 8707854103567829532742) (lf 13624254603) (lf 13624254603)) (lf 102816351084699) (lf 68727329366109) (lf 1135009369000771642)) (node (lf 7896026202252887867526) (lf 1958087) (lf 3408193) (lf 1062954524816015372)) (node (lf 270359) (lf 1777825) (lf 981891933365026870) (lf 1044912086343319560)) (node (lf 25841409253391) (lf 1657386792662171752) (lf 100065759117336) (lf 7748479264659274694668))) (node (node (lf 1171595) (lf 12685107357) (lf 1056891) (lf 136353804124246)) (node (lf 7969822190145161576596) (lf 119311441649815) (lf 3539313) (lf 1062942977796333610)) (node (lf 1564827) (lf 1925283) (lf 16644595832) (lf 909828284765110280)) (node (lf 12685090995) (lf 8322457714) (lf 837755296490569756) (lf 8707854071681992327180)))) (node (node (node (node (lf 1597573) (lf 7748524324844804292664) (lf 1597573) (lf 1597573)) (lf 9076653869361651925158) (lf 66528305946681) (lf 1134992876326748188)) (node (lf 14161240211) (lf 1728707) (lf 8658034753) (lf 115461539381256)) (node (lf 1286173) (lf 1794139) (lf 1597456) (lf 990902975072010314)) (node (lf 56078717214726) (lf 8121098345) (lf 12214255632) (lf 108859436351496))) (node (node (node (lf 13355901063) (lf 8560199080687033729084) (lf 13355901063) (lf 13355901063)) (lf 16711622839) (lf 8255135803) (lf 1135043453861691438)) (node (lf 3691175955) (lf 14698504331) (lf 3522845) (lf 860288693293219852)) (node (lf 88521223348365) (lf 68175962783772) (lf 13087506460) (lf 120959097798748)) (node (lf 15771984011) (lf 15772246187) (lf 6715317487938654404632) (lf 7969660049559096819724))) (node (node (node (lf 13624500363) (lf 8560262138778398425162) (lf 13624500363) (lf 13624500363)) (lf 9224227824150619963546) (lf 114852675792889672121417788) (lf 1135009369001164858)) (node (lf 31338296188937) (lf 62678203285587) (lf 3522881) (lf 860290892853379092)) (node (lf 221199) (lf 942187) (lf 102265521045562) (lf 945847186716147720)) (node (lf 11142328850567594819598) (lf 1990771) (lf 9297996766251510611992) (lf 846753703544717324))) (node (node (lf 1224996691971784712) (lf 2072765) (lf 909407) (lf 16912449648)) (node (lf 1269787) (lf 1108004270019068102) (lf 3506553) (lf 972882535221231672)) (node (lf 855771900466610318) (lf 15839592677) (lf 138549404860528) (lf 1044936275599491080)) (node (lf 103366442500244) (lf 8121147447) (lf 819740898383806492) (lf 8707709960891962720276)))) (node (node (node (node (lf 1204363) (lf 8707755016679445807160) (lf 1204363) (lf 1204363)) (lf 1515577) (lf 136905775456473) (lf 102258876825646)) (node (lf 1879220242) (lf 127008023044231) (lf 2105593) (lf 120952655151112)) (node (lf 51131384569877) (lf 138003542139091) (lf 10939662352) (lf 111058459811914)) (node (lf 1515687) (lf 136355080093924) (lf 102262098051088) (lf 111058459639816))) (node (node (node (lf 1677860873) (lf 8560262131081817030716) (lf 1677860873) (lf 1677860873)) (lf 16711622809) (lf 16980598971) (lf 12214730806)) (node (lf 10268893319) (lf 893003) (lf 3522847) (lf 909832137485139980)) (node (lf 121506572181645) (lf 16980353181) (lf 107214866432046) (lf 129750157590623)) (node (lf 1941675) (lf 16980484331) (lf 7895909108658213191704) (lf 7305739392490930634764))) (node (node (node (lf 1946296333) (lf 8707908156658962727000) (lf 1946296333) (lf 1946296333)) (lf 68723839311931) (lf 141304224522429) (lf 917568)) (node (lf 84628054252200188107210760) (lf 981902380672499858) (lf 3490139) (lf 105013293514772)) (node (lf 778255) (lf 1990885) (lf 119857706909760) (lf 990885382684229640)) (node (lf 62675787079698) (lf 16577880275) (lf 117657945423896) (lf 7969903243938975268876))) (node (node (lf 3422724115) (lf 516155) (lf 2105583) (lf 118760074371160)) (node (lf 3959644171) (lf 1108003719927611542) (lf 3359103) (lf 105015709433912)) (node (lf 2214797329) (lf 7986798631) (lf 83567178874896) (lf 909830483788398600)) (node (lf 12617973908) (lf 16712130791) (lf 837755300114546716) (lf 8117540251321749930004)))) (node (node (node (node (lf 7158066364012550996100) (lf 8707773031077955321912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 66524816023577) (lf 1153058410315186360) (lf 7516717102)) (node (lf 10537345173) (lf 581641) (lf 3490065) (lf 129749620613128)) (node (lf 85837127663781805736280084) (lf 990912328639266970) (lf 837759151089598488) (lf 1062964973599031378)) (node (lf 1400875) (lf 8255266859) (lf 138546787123216) (lf 118755041148936))) (node (node (node (lf 2885902347) (lf 7969903275824812474438) (lf 2885902347) (lf 2885902347)) (lf 33539064422427) (lf 16846250171) (lf 9298276005921082507318)) (node (lf 14429642899) (lf 892941) (lf 3424567) (lf 972854491702034444)) (node (lf 8117414157133615939724) (lf 1810649) (lf 878304194132918326) (lf 891789696731021320)) (node (lf 1941693) (lf 7584210991) (lf 819738698689396760) (lf 8560117989505461846028))) (node (node (lf 85771370446980) (lf 68173815037980) (lf 1153060609606779068) (lf 136347495825472)) (node (lf 101715631349909) (lf 48934106587207) (lf 3408241) (lf 909820589593149482)) (node (lf 1319055) (lf 1990887) (lf 14362894422) (lf 990889780730806280)) (node (lf 16308953267) (lf 16309182643) (lf 138548666662936) (lf 8117540246923703418892))) (node (node (lf 82814444134824463330082835) (lf 1564855) (lf 2023663) (lf 105013292728328)) (node (lf 12550643867) (lf 66526426882073) (lf 89620666875920) (lf 990900776048754758)) (node (lf 1319069) (lf 15638257863) (lf 85766202163216) (lf 1044938474622779400)) (node (lf 30239992635415) (lf 16577880247) (lf 1116978477548437532) (lf 7748524314949199642662))))))
set_option maxRecDepth 524288 in
private def p14271 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c861b181b08e0324a439046db826e017a343c6810d0e1b6c498870092830d741dd493f84de0eea49ec1f7127607c2343c6870d0124ee13e827f127302140f24937923612e4271493588960f9a499c6a1081a1a0a498c29f0d311a1e36d829d054e1a1a497c27d11070ebc02781b08aeb15d410d85768def01dc04a46db84fe104e1c480310329102e20584130e56103439244138826103c399440b8dde1bcc20586f68d4f0e9c44146818d021b6c15d82bd0d4d1b66470811e8d030cfc36c82a50d0124b618a88829257079436ec00b002e017a326c25504b61932353c6a703821b72494c27d04fe249e04883df03c924961d383ba924706f40fb465f833607c2319c65f043a18ca490c2e3114d247e171891d86fe0a6248dc3bf0791246613b842d09690f661ee83d8922f10b4227491580ae05cc0904913830202ec1a4847505e9244608584410641243e24b8420921b21ac144424381e210b4121490b82fe0d2227ac32d09e924260e881f489eb096427a41dd817a007c0ee8210822f045c08c87ae920f031417b48558fb20ae415f885490a3023c045816e8fc7214415c87e2920b03fc131813a920709f407f816e920303fc12744b3806e12ca476c0b311d923fe1cb819c8987130c26348fd866e23ee0bf884091bf05cc244805711bd236e25a88da893b127403648f9804a063a47bc03701ad23d6215844e91e711ec1ff8405114e0c82478c0bb05e923be147828d063d23b61f9820289eb03c421684f5024123ae13b84bd0946090c05381d10421234e13e88d291d31294264828891cf0e1414c48e582020ccc09f48e3850e0484470c4ad0999237e1d984f0848b03c412248dd81f603f400f424584b20912259c0ab01ad127624e84b291b713741e448c7918e01ba46cc47508f6118246bc1b1038923561fe848491a710ec12683d987b21212468c43f049d13c603283bf09e1233e0788255024112a612d84a8919b01940364245885a0912465c287089e1354263488b860e222a464c03700dd231e252849a910b053c44248c582d20392461c1810691129e14284a701ad230605e8212917f110419148bd81720842450c065110b0a1c435806c89eb113c257c4af09e9136605c82128953122c143446987120a621e6c4a909b10f1e1e68469078d21d6248828690d7127c26644fb89c20f2a27cc4cf09cd129e25384cc89ef128403744f382d203aa238c15908e113c603683c9094312842734029804200a2275c2ff10e9138e13d88a0805b09d401644db86762212144c2750511073613d81cc89a305ec435420584f208120e7c27b039d072e13d81ca850b09d4142428384ea0a0a140c27505010c4e19d83128963134425844cf89a2133a254c4d10951128626884a082b3136c0ac44ad89b612b226bc4db09ad127e26d849e894f136c25344e189c6138203fc4eb00fd135627984f0898713cc26144b589f212d2251c4f90945130627c84d4897b13e426044b789f212f2238c4fb08e112d627b847082b312d40ac44b389660562258c4b702b1128e258815880ff128c03f424384ee090a122c27704890c4619d831085c30cf417048b584fa22d2452c27d114922ae14788aa91370e8444d4883851a220a107c27f041d084e13f8212842b09fc10a42d5851e0b52128c27d04a1092e13e824a849309f4124419583060652434c18510d10b5e14782d685330a2c14c420d84fe0832108c27f042107960c381e4836306140d842b3851a0aca16dc28f05b522ee11888ba90f709fc43d44a589d6129225fc4eb097d22ee13f83fb0172084245cc435066a117a16cc28f05b122de0ba825501e2047a257c4d1095d22d621b824a916709fc05c820c89d313ac2744739916622d408b81190e7122d63a681130e8922ce3a5873d022a1df2458c47508f6116a16cc3df05b122be07e805b02750b6604882d8849b09f412648ad82b6058c07248ab810e0b6a1c1c38707061212454c17d01c9229e147808705b1229621b824c91470a3c16c486d879612e643684b8914301940e7424f84fa093a44fc27d086e093a420c0ff027d069601d81a48fcf00ec0d447dd854e0a7c42047d98fb21f7415b87e68fbb0ad43ecc7dd05761f6244ec0bb05e5226e02081a89133056c0b180ea912f01e404a489585760af43a4444386ba0d7c221489386aa0d5c2214891877e09ec03281cc911f122421583b3064e113c1e484f109e6137a016c48b050900a602d802d0052007a076c88909261212074c0e902ba03b2101c2790405223627c84b8911702ec0754889886610c41b54887886a0cd4230488581e60c4a441c0470565050e1388462828305040ad8142884f01dc04b4423884e11d42114447888e0f9a440c44907cd21fe09b887d8042017a43dc405018a084243cc079012d21de20280c505e521d605683ed01ae21ce20a84a709b613ba438c4350641119620b841b09090206041808102dd00b6093812f00b605bc040802c88c7118c2398464805b060c02f801f024e04bc016486f817208a4072486d89f2137224ec4e3093902fe05f80c3003d02f606080bd003d02de05b80b5003d21ae032806e850f09d41434869809206c2433c15d02c604fa432c2bd05722072431c2b9057e207a430c15f02ca04fa3c3c29d054e0a8c3c3485f88f211cc07f824c90bb00a4016c02d02dd) (q (ReplayFast.packedGroup 6 0x23a4259459d876e1672486c17b121908c61fd8231121d260611884d8921b243403748f782ee23da4bfc2af059525f623683ca92f70bac017829885eb0fe417a490184c624024bcc3850909206644283968b23164440c4977892e0c2c1a44975832e03924b1c17b12c525ce1df895e92e305ec143496f84da027c0a044b9877e0f2425c81ce92bf12344af496d921a01b2419c0b901c91de641982a70ef125ae1c7841492d309bc2314025804a0012307c2570c1d1dce0bb877292870ffc4a147dd843a1f723fcc3ff0ff1241e2028906909b1f7c15c884c92cf012c123808d0219259630c861d04aa17aa41bc2fb0cc913e627c895c8ccf20dc333496389f221d24b0c73f053a1d1a425c2a7053e212a27cc4f9095d17ce0fb895b03e10f9e1e983e687bf02dc075409187be02422d7c5af0be5214642882d68b5f087c2d7495f871e0f2a4aec4910511256e04280a48fa70a7c3e9485588ee11fc20f46d789f221d2328c22710621b5a257c4910791113e21680f1089d0c4621580f306560c42227c4af089d17ce2f982190b7517e6328825704b617e2328c61104aa19423ecc57d0b3d063e3ec82bd10a9009e013818e8afb15f42bf82590b25245e1d9891692b305741a4466b865a0ca4335457d84ae096c2be4953860e039a3b9c17902e215fa127c261049d16761dc836a8123024416d445b8662116a2c8c29f0ee5163604f88a88af711f423f826103b6254c12645758af615d410f821d0b1915ee2ce857b04321642149c29300650f860ef83e08fb709b404e813a8b5f16cc10d85ae8c770ad415e87da8ba7077c0f84285891e0a122e4c5c90436174a319c63b0c65255e39781dc92ab048c3ce494f867a253a41bc2a3054a1dfa333c837054e1dea2ebc5d705fa0c0433345d78bae177200ac0150022001c0c880bd006513d61d984f48c8719842fe82590c850dee1b6837a8907120c23e847712a9211614f8844808b0114021816e92ab0e0c0ca469983b61a644a9c16304212546153874289bb005c05243c589ba0f123fcc2290ff1253e1f68918929b03fc131894b83b60932418c183030e083a1bdc37b072d1c061e1870083c7078c12647cd8f9a20c24a4c235121d23961c788e4928f00840524945851e0a2c177494383be0842472c21b11c91fe60ef88bc8f5f1fe415f87ae926f015c3e844af895e047a10ac1db10f5031606282149267076c0fa4931860219b231dc21f043218ea497c1db0d3124ae0b182148fbb02ac43c47878fba1e1a491c8630f820adc3dc49138216040c16d4907818a084a424c3050849201614f880490871e9414f8848805b05d412d802c828f215c15f87e0828b048c3ce812585361e32091c29f054a210a06cc123028a049206ac0d9028e035247fc66d0cae086c31b45d785f6175a253c179094d21ce08582508f370fbc43984b28f0f1e1c3cd48fd8f1e0a743d342e7805e0b9c14c447187de02ac23848e587de10523e2c2b70f891f3615c87cc8053060c01441b987aa06e2471c3bf126d12ce0bb84b2914305ec450473586f61cd2466c17b11991cbe060872e8d1f02e434748e1860e244a121c259048512a60ba84a8919f05fc472488b8302222a465c39b034d229618a82b2910b0dec1be848490f30fbc101473587460db41b54733805605ba397c19104251c760ba817b02f215c2380c3c106d51bde0ba88ce8daf084410981df03260daa27dc28909f6132a368c495066e242a367c32d00ae05cc244825b110a238a354c4410216093a2e5c25b04b2172a352c48b0856232a234c03108d11a6613288a48d1f08b41094679886a0c7204bc113012d0ebe1d782b285bb123c23842d1812a0f9416880c905ba1024186464188f611d422e44ab880a241a135c26b11f906e603e81d880ef19040de86a5007a1ab403b86a90d0e06e4213c2b70d8d01de03b82530d021b2c1e9842706ea1bdc1a881d9012e0f9c0d18171065a12ac30e46758952128c26244ab83ae07640fd82410242238401644278d020f4c03b81d703b2109c04a83e707ca07ec100824102e20c0419684870242105427484aa8c8300f40fa422583f60892275c00303b10aa6247828881af0964320403d81ae1a3c15486cb0d1e035c15486a512521aec03c867507a213ac01e42a992520aa4367871d0e6601e433c803d012a033434c46cf8336248a277c35f06ae0e5a154c9290da206f436786d707a2220415444eb812a0f9413f8313843a087c31842d386da0e5a01ec3d100f21a0413982d105a621e404a83e507ce0bfc1f680ad08560cac0798171090e105427584ef004a135c0ac8005007a0c4a374c025019a00e2347c0d712760d5c1e7835f0d1e1b1436583e508120e5a2dfc21b043e16fa347c1e912760d5c1e7835f0dd211e424083e50d1e10840e08735067e0aec397467f8cfe1a02374c1e912760d5c1af84090d1f1a040c488fe81af035c49d83cf03d20a9c350893307c90f3620683e481af035c1e6467f831206721e6c2a70cfd0aa60e086d481af1a041ba89290dd20a9c151868f00f20f4443c809506a20b4416983e507ce05c405682a908560ca426d840d079a035a374c6e9054e19ea374c701036a1ba2380c7010d020dd413e827f00f2025c087892b079e0d44169839b07420c3c39a86a70e291a1e354892f0d6d1a0634081990d0d) (ReplayFast.packedGroup 6 0x141213bc3fb042508de43287bc821f11ec22f400f821e0a3c146800f0a9a22fc2b083990ace121c11b856508560cec29d827b05fd003e0878237021e003c1cc8567090e14bc2788561067610b413b853b0aca0bfe1df88da821f043c2b4416d891a0e3c3cd410f878a003e17f8019001e043c02f8567051a266c1d8850f0a761594246816c878b14bc19b827107890f560bc895c8733159c145828f07da0fbc27543698f120a743d04359806e141217fc01d0da50b7e13b827b0a6d048e145828f0a25007617c828b051e048c178815d003a2514092c4750691048e17c801d024a1bbc0914283892e0d22091c1230abd049616f855e82470bec2b3401d803a0064007805f05f21b441ac828b0aca15a41d98123024901f61ea807c840712441e5401d8a1e0a0c101805702e60bfc16f801d03a21584079833d05f6159c45d85430d7a14ec059810885ff19e4278852f0ad214ec46f856485bf0bf4291401d803a0a0e17c82830da214ba141c56905f20a2c1ac850f0aca14ec24483b30246246c2aa84a109a108de1d98564803b007417d82038406157a00ec2030abe007411b855504b609542b384970a9a15a421b845d07621594248850f02da14ea11bc01d05060ae411b428385160a3c3e182df0f8d090e36c8970847b1334254423785160a34147882705be20b2101c28b05f20a3c1788169051a251423f82ca803b00740f5828b051a0a6c40482b90f69007600e820303e5083e26182428407085c12982f9041e148c32782370a86080c25b84c50aaa05e4140423785160a3c255822b0abe0bfc2b34203840623b41f58642841f085c145828f046e08a42aa85670a86123c1f78283099212fc10188ed014e0bc42af401d847a148c0f38369003a083c17c80b90302039a11ec26f06d20074145828d051e08f42b382ff0abe12ac0f288bf04c60ce211ec1e705f20da400e890f07f6083e13081e483b30fec107407d80fa08f40ec427981fe0922110c27904ea08821a8c39906a11be637c87e28e171c2c42646f9856e1be2385c2b5057a1f5a37cc2bf0fad1b4e37c829f0da51be6145828d107e0adc15c895503821f42126c1db041e083423d824c8ddf125c46146eb88f611cc21046e189261082369c28d0f220adc15c879d03821d0a1bcc379004d1af613c827b0a6919e619886788a27141425585128cf30a3414786788d2302ec178409780ae025a33bc1db03e113c619984f08c1f06044bb45f787f20c144a244f1820223ba1e2c52f0c1e19dc27881010ac20cec07f854d085e09dc0b2815b0d2217dc35e85230aca0ec414588e112ee157c2b3848d07da12d41c783c48d7b05dc28745f78a1e13c407780ff0a9a09dc08085610676183c0a081650aca1a4433b83b10bee1af4327809f0a451af60ac84e5095e1552348c28b051a0ef41654677851a063a307c4f1024e056c145850f0aaa183c327852311c2157c059886f0a85183e077817b01fe153413b85f70202158419d8053093917de032853a89e315542fb86770ad2122c307852302f2014c2878565076613c429d46778bee0704231464f85160a3c05580ad09d5190e4a2855e8c1f05f404f813c8bef05fc09f421183b60842275c5430956157a205c0fb013a04f21f1c17d12050e8e22a845109090e7e39882bf0d890e7615f82b90e210bce1d183a509090b7632182dd0bee096c32742dd84aa183a139c05b09b906a611e84eb0351097e05d83f906120bca062c405018907fe1eb82da83ab015c04c41c387f626020ddc86b00d506961f682fb12d505b60b9805709e104861df886d1121044610c84f8812f03c412c812080f7025c375897d0e4e19dc34082730e560f4c0b681bb0df2102c22283e303860f4c11e81d50fce06940ec825f04ba07fc100839d073e071c03d811105b9102e4be872705721c2c1d381b90e4a0a9c34841c3836e1b820ddc97d037e1c9a0dcc36d077505b64be87270d7a05b40e186f882db25f439381bb0dc2025c37583d3047a06e438c889b0e160e9c49689350e45025e49487190e560f444be872708f2120404b893b03d20d7c21083e505a6102a04bc9290e321cac1e8803d02d605b40b0816704fe1b4c03c80970df2079c377889706260f924bec97d057e0adc15d86bd0e161c8c36dc021008e1b6a4bec2bf00ed17861ec81e482930d5c1dd40718c661782035c06b029201c248bc48d0992132c27484e112fa1052126c1630499078e21d81e2910f122448b433582020cd444381c1027d07561e9823d03a923a604884aa81ab03540bc88e8931301f44c4499d874e0aca1b0c393072a0daa1adc36106b60e5a325c6710cb2095c325436786ce0d6c1dd435986ca0d641dd435586ba0d541cb421187f608424cdc33f031d26662ce845c8213019424e4105821204124cbc10b088209324cac12b01490416082801e9327124c11b84208f3708743cd499182ca0c8a4c7c37f05ed22fe08588be887310e421e836a89bb002426e43a186fa0ff41b54041867601041d082aa931b004c05242cf86760cf41e882ce931700fc0d480f5000926261ea81d686330c6416d82d707fa23c217ac30905e9261e13f83fb09091e6e180879a875f013c1d7485d90ba0652402c2a710090f5e1ed83d709091bbe377816e930b0fdc1fa836a93070a240a984c9094a23da259c17b0432))) (q (ReplayFast.packedGroup 6 0x124c22e44fb82ca057c09e44f788f611cc20f44f190560a9c3ba44eb854e1cf226fc28d01d9103620687ce89a7021400f431d86ca0c72038c6330b9201c2268c27704260df41cb4107817e0bc2081c1070206007a176c2ed11cd130e3bd829f105112e602682b2896f0db449244b582be2312258c27f017205ba21ec6a901210ab6156843d13220b2a18bc49506620d22174c2e9062e12be16384848843060405d895286130fe418484208957012c0b74203844e080a238c28d084111b62e885df04ae1732227c1fb131110e616d842b8862117a1f9c47f08ee10821e4c5cb0b62095c2d94211803608441e4826f0a390f26108801b04da09bc1e48533085615ba1e4c01b04de1572108c2110036094c29c83c904da14c42ac8057091622821e4c3f30a720efc00d825311be0ecc4b1852a8423006c12985390a2e0efc24483b3111e0f2428a84df042213542838887065a09b427f442f89120ecc48d442b8922006c129853900ae2282214c3f90841025e0b9832d012d0fce136801a87e300bc39943ef82161104130894a87d71a9c15983ad08c104ee0be88ad02750f7e034801e84cb099400786408743017402d80be870312241d988f486f305dc01b84f712bd0dde1c08978801f003c2ce4361801e0d821b5c00f13310d960078438866b003c1d04105801e041217fc00f11b90a3600789848483003c460423f801e0f7a102c00f0ca1005600780148407003c4ab4201801e1c020f7c00f0e69077600781dc8053003c01440ed801e03b20e4c00f111102f600780bc816f003c05b40bf801e02fa00fc00f003d0696007836a830b0f4c1f2416782ce12120c1c17b051103d6245828c81a70efc10140cf891a0692062c259089d009607d87da803b0fd44a4401b8036061c0c28025116a14e413d8183018a00742a5850b0ab201941df81c9019e14842ad817f092a05dc24683350aae0cec07c842f08e208042a0401d818a14e40c180d30392033c293851b0ada05dc1df82ff003a2572069c1ef05f203140c381c9040a03d427e8179043e257426480d30a06089c0f840f5840a060c00e817b01ea14e2102c1c9091e060c28b852502f6087c14484c901a61524100c227033907be00d86d10049033e0c3823503e103160c3865e807f0efc067401b8a5a14342a9856302e6006c43a803f0a71006e00d82550aa5006e0c38185004a22d400d8183001a07bc29e8227018907be0c38185004a22d42a581c90a3e08642a7853902e603d61df80f48393061c07bc23303e103d617f895c818b07bc45980a4804b14e41bc8217004a15742b7851d077e12440bd80f4804b0de42a9802502f605e411984fc804b154c2458379042e061c0c28289004a10a4235842d0496153c17f8506804b0de41198024807f0efc17f40258aa6122c1bc82170512131429c8025007e03141df821701eb0bfc14440c5844e152201fc539030e060c28b8503077e03141b2822f0a22141c4a7851a804b154c2458379042e0a2401284c909d2133401f80f50a2e13f411a823f0a3503d614482ff0a7201942928037121900fe29c827b08de0efc28b852500ca02ac0ac4025899212fc2a98379042e14e40c38185029a03bc124803f08da0efc2a7825701ea03dc1138549040a07240128752807f061c0c280ef049205440a784c5111a154c24583790a7209ec0e781cd096a0ddc01f820107e60fb41f583ef048223e43ac43ef8a7a08bc2a843eb84ae089c29e42018a220bfc2b5403f898a22340a78539039a00fc0e78187030a03bc12482010a0e095c07a8241004a1d62100c18703060314262888d029e14e40e7827b0916054425a818501de092417f85490a9e14941008257006e1d6217fc4cb09c2133424f8539030a12bc17f88cc86f3061c0f8422f830e060c11781d886cb061c0c181850496092423d892a86b30ec40e242ff8762018217ac0bb05e90b7e1e5838d03390a3e0bd895c851b095c4b8428b886a117a108c10b042109460c3818504ca22d2069c0ab094a12fc06987dd0126242211fc30111c908c6023887c8423061c0c2844104a1033e24884fa80330a7c14e877e801f003c11a80190516033c2c883d1001e10241f241f9892212ca0e3c765053a1dba0d1c29f054e2052091c30b0461033e00c828b051e203c14f8768803b085c0ce4019803a1b4c007830b0032148a065c19f00c3014c0e240278926107a00cc01905fe07e403081990516009c3c783790ea1009e007840905160a3c1f2834d07a21d3c013878480c3003c17f83fb042e003c01ac497083d006600c80370a0100660e382ff006e00641088365036214641df81f902460cf428480350196033c16f8217047e068c0cc85550922262c03082a707950186007828b051a13940ac806110aa0b2a170c47d08bd08fe0cc828b1009071e01b821105fe032c06781f900320d940d882df0a12048c28085550a32071c14f800f08120a2c14787ff06b220020e3c33d003a0fac0e3837911f20fc417084d3099e12c411f887487d70de4007840905160a3c401880706b30f441f242ff8aaa084416f82190a7e0d64282853505fe13440bc800f093217dc2a2833d015a128c07c80f10a8e13c429442118aaa0864108854287330ecc25c4211842e003c145828d042205a41cc43c584ea03cc33a43998af60b2a17fc53500ca) (q (ReplayFast.packedGroup 6 0x8a40f24529871e245a293c17902f615e2284c71d0b6514160b48942818b0cb406240df8706065206dc0df0042036c04f8044818f06c429e8049018d13ae139887e89a71234244861089030edc26f446d90e22672123c3b708aa1412041c0831329012e025824683bb08ac0ee443f892e158220fc43f0ab10fae192818e830f061c269426587f6107a023c04707d50946128826486d7006c1b5441d8a1218821efc2ff027d0a2e24a833105150f6e43088670a5204fa014c1890d0200a21d1c47509010e2e2f88607043617ea102c41d04090cae23a895885c315d402b821c853b066448342938fb215f42cc82550b0509e614e875a82431234090424b8dba251a00fc05b00ba007a088c46910ee104a087c30105f616da071c06707bd035623b82e0814b11d4087407d86fa0e8a012c24b00fa06dc0df81c10762066c11a82270466199c28182930292038c10b8343004a029404981e904f211b406a83011262196431581110c710a4e1d883370a96015c2bc859b0b46163c088858884970cfc03e40e381c60ce2124c069003d065e2cd85a704b61602071c6a901ad0146033805080fb038c0cd81b7037e070410b8235044e08cc03e814103d209e40df81c10282024c33386d108da0354180864a80fb08cc11380e30336065c0db81bf03820ec403e81e90a96092c33381190a0501f61d881f50b42152c333850301ae046424a845f03f211ec23e8431086a0e2c455807c83f3006c1dc81c78392117a071c1bf0382071c0a080e310c2219c0cb801b046a028c186817f027e0a4c17f40d588da035432b86590b3605b431840d588da07e424580d504ae00dc2ca41c785f2066c0df81c10762085c11a82270466164427582490a961ce4125855f038e07e401b832b0bb1092e39c859d054e1fec08987e4849306dc0df81c1042e07a418682f907620f6c124855f038e149c0fc832b09161764259863483f319bc33885df03f2245c1ea42498b3a035c125824908f6058c17b807d858215bc153807c87b70f6c171856a8a4f18142da85eb022217c2275c1bf036e1aa42c8819b0382035c2ce82bd09d507e629386630bca19cc31f81f90b55149e1c7863d0cc2178c29385a88b2308cc11a819b032e06fc00d83b9092a117c23d847d039216441c545a184960924239815b069116763be82a7107101f63cc875f0efa01f43ab459185220c322bdc8b908710f6e3548091049609241ed89128adf1f9415c8852821309ec084456d80ae01aa240c47b08fe120428a44b9874e12e221ec43d124d14ce1d382c50a65158e0ed853108f6092a09dc563027515ae06b80188aaf212c47e455591a6155c2aa4569830220ca2b3c1c908b9159620e84d88ac7017402d80b7115112ae02484aa8aab234c2aa456187f22122086c29908ae004408645078a0e0afc29045038a060a9415187468abf17ec32a832b0cb5071e2c085a10656169a0d1c1a3038d149e24784b289e718e410c8658818713cc2ae876a80d3030c03443dd87ba14aa021c0430a4d157614f881080d301a4149421d8b5e17bc2d9821d0bfd02f60b480bc8ab7156c15e82bf1049156e3e082bb0f79150e2ad82bb0a85156e41282b5103d017e02e805b04810116022805e8ab306b41274557835a0692295c1f1127207da1e4c3c90a56175412a85ce888717e4221416b82c205ac075455591a20692203c48506ee101a2a0c0071319022604481e489e70a9414d87648887110c32282590cc5035e2a084f301ae196a191c3230531148e29181b3132d150632684f28a23098449942f385e606e2221c5f90bfd0c8e221837682670414191412d826604b40b740898112150211bc865046e0ad43dc450f8a1e0afc28843ad85660ea61d483ac84ff09fc1fd82f28aa70d4c4a045518d5e0afc37a454f85460a6c40a4505877214122a6c49308bd152e2f885fb0b6a181408885ea8a931f7c08987f6848f091c2a3c72103c9151613784fc83bb0fec0ee44f38bea182412b85fa82930d8c0a443c182be13ca18cc175063104460bc811087030c9c1c042ad87820ab21e2c211003d0e0e0c48382848705cc121431986760f12088c3bf0221023e047831883bb20c40ee4241906209022a1c2b7103914ce299816e8a8302340b7453f8a7e1d0415b87488a7f0afc15c87948a7b012c0d845158a2a121229dc09d0146007a29bc0a10136007a1c1c681070514d61bb8456817b058c02880bc818f031c0b74533820a12e2052c1f5120a0792040c081014914c60ed851a8a5f0afc3e2452d86fa101a295c3c90b7914a601982fe87bb0f740f84527808e0b2a21dc43b087e0d82292c771053e205a291c44110e5031e00880c687af0f5c451445787e20a62229c45308ad107e115841e8a43258415387d286bf0d7c451451f8f3a0a9c42b451d87f608ac013451b845222f228cc59b0af208642c74517874a10ec0d2451591aa10040d245138b36169410d858e88af115c242451185721fd2287c7b1056e1eb2286c6570bb6086431b450b8fe20a7c3a6441d88060ffc0d243ad875a1212063c017018d106620c841d090913ae27587ca85db00bc17645098c2a08642e1450790860a9c14e878c8a0b0a3420f44f181ba03840b74019803213c2281c9510fc1140622f847b0716072227ec4fd08f6009a27fc3fb083d103620687ca89fb) (ReplayFast.packedGroup 6 0x170430e82190c2604161fd8217006901ae30e8589020617040bb8015020a0a0426484cd098e129424f84d5092e00dc2138625060a01ac02b85eb006216043168627070218a2082c105099a127c26484a50b12040c2e081770c52030401b806f0376054c02980d10126044c2f5817f1209041608185c107aa18a2081c6290b12005430e817b092e183c1858325020617ac07380310b020304316862707661a92081c0150616187429c81050c5a007408141058d9e1622081c31513260fdc007408f8ff2094429840158c56005418085c105f6189404785890c3a18a41c7888b042e0a3c26584e1078e066c01c408f8176060416082c5011e05ba060c61d0c32259412b80310c590056314861d0b1218ac2468539073a14a42e082170436060430980b91116163443785eb0142026c07184b1020606440608015052a07440ed81eb021a1864107828b0c59040e07780a10a72024c2f58589020604144b286270652090a08ac115108d02262b785ba8007000c04441ff800607fa040c003010101f6001807c808b000c02243ff8006137a14cc0030531036e00180da863b000c18e43f180061202063c003018d0f86001853287bf000c257410d80060432191c00306450bce00182f287b3000c20343d780060f5a1d6c003075904b6001812c8753000c1d443d1800614521e7c0030a690e8e0018452873f000c22b4377800613c21bac00308310ba600182e886b7000c1f8435180060dda1a6c00308c90d2e00185e08627000c428430f80062062171c00310b90b5e001888485a3000c1ec40ed800603b2155c003090905be001816e84ff000c093853b025e0fc213ec003095606c2134c177119108960e887dc83f7060443741d7846a098433b417189860a6c152877482d71d2c0b582a50fd505ae0b887ef057605aa0eac003096e01f4012839307e612020b8c1c10e961eac15282bd0fd605ae19f87ec82c3006c249851d01fa09fc1b0407987a201e4168413984d2156203dc65b0766195a03bc5a70766168a030c0610626171c10d85d080c313cc2ee403f871e00fa01ec1710ee61422001c061000600f40df82bf0d390186001807702c219ea001c00300c201dc0b082a70d890186001803d054e014c0df839e807b000c01e8061004a070437986af057a1bc419f82a300f5018610b80030cfd00f6001868100c200f403b81610d8a1ab436386cb038a0dd41e9819f06a21a1a030c27d00a60184441835a8007000c09c803d0cbd04e60cd81390d421a0c15e8695057e0ae434e868b096e11140b5840f07d105ae19f807a8273066c00182b9053e24f41e784ef08120f9438382c10e29032619f813e800707540cd80030746032415f81eb0d021b2c33d86ad0d5e0a941e9844f053e01ec22386bb0d661b0448f81390a8103260f58681019205ac15f867b0d5a1abc227829f044a1aec359840909de2482001c1d503d606fc34086ed0d3a1bd4152829f03f601ec38188f913120d2c1a6871f03ae021c17182d700060c3c16082ab0e2107560df80770746066c3408551057e1a7436a80cd03aa1ba21d1c05302c201da08ac7f3022a1f5216dc175055106a61e981a884ef0efc0e7422b845609da01cc2b705b5000604a800100710b6e15d885305b60cfc42742db854a1e4a117c22f05b5023e183808e86f70ffc1f0408d892a0dea033c06712fd012e046804a872f006c2aa424f80360f7a0fcc1f908c5042e0858441049d0dee21a845a862b08d4137833685b70fec101417182e205cc0ba857684932494145899c83ff0e9c18a88a50586005c16d81ff06ae1154492407d86da0dec1cb807d0aa502fe05f83a281830304106416182c208cc0de8053007a07c20b0c1bd00a600f4010824b026e016c0b0847906921a040c4801b03e2027411a8249061910760c9856481cf05f404f830b0472039c0be821104ce2414457805d016d08fe108823e866f03f427e40e186c213da022c0e101ba011217bc1bd03e109c61fd802684d709ac3d382a30f3d09ae15282a710b106ee0dd828e8287017c4338212828310742df861c81fb006c2498393072a159a018c0fd00620cdc13881c1028100c62c7827100361b441a38337013e102c051857b0286219c1ef826b0062029417b830c84d709c419b86d1068e006c03483de81fb09c419b86d1068e050c09f80fd04d61254230843311ad050e19b81c1028501a6034830c8b1f163c1388495066e02944b48027072607e21edc01b07b5163e19b8025028515ee24a83370af5160e05180228a5314a4147426588760992213c0ad05fa23da1bcc065077e0de21cec177006e0c04247821f13062432107c20f0951034e36b80d286b70e7421386b6866b0d6c1aa836d05a60cd44c744df86da137c16945818666242a2bec8a3114e022c073456b854a15aa2b7c2fd0c1505b632c86310cae166c0b685d08ad70a6c3c5411d82e6015c08e45498f060a9c41e41178ad6045c2a4456b8fd61f2408a8834864f0c9c33586028ac306bc0e2455f88ee11f422e4559886e0c6e24a845c811f2384047869085330ddc14c41678c7615ba026c2cb009a0c6c0b3431d863a0d9416184648a9b23a443d431b86360aca2a5c01b039215321d1c3a305ed14be29787cc8a7b14f43f482bb0fc914f615f82bd10b50f8e234819c81f70f8c0f3813d01f6)))) (q (q (ReplayFast.packedGroup 6 0x4160bb84cd095a034c0be400b8016085c0628199120e228c003800d001214dc0388035004207ac082821302c6008400481130bae0432089c02100120d5446b410d80fa0db41aa830d077611b43854105807a0e3423a847b08060dac06c819f036e220c082810d021e14bc14981210885043629783c9043e17e2082c2dd0a5d01c613080c503320e3401a80210142085c01e824d0aea050403882e100ca01b424c849f111a139444883c7033e0d6206cc2d3038903160508113042e06740828193001a0314111836f03920c6a062c113020a085c0ce8189006a00842c182170cee00f404980c508860a4c1e482dd091a087c08780d9077e238c27183b30976191c30084ad01e20472062c0c501b2043415e87ca81b317ec196865a818b00f404980d9021e047c06286010afe134c10c40c5818a198c2cf80570819047e33080c50bf9044e0828217033a062401a802101260034004800704a606fc13785370a7609840f5803d10f6044c0ca80d983b205dc26684c5095a223406c811f116e015c0a7858504ee165a0bbc28710ea05da0ecc1d90c12122c14384c7099613542708887085e179a0ecc60d043e16e20cac03d021e0564300857f0bfe17f403284870731056606285d50cc219742cf80ad02b1031632b80c511be164a089c3eb0582141a086c10d0c0e104410f85ad0ae216e410c85bc821b0cb4338821f0bbd041601a800d0012001c29b8060806b085c0038105021a06740ca83f700690436089841708360e541c9821700420034004830b021a0764179899a83b30c54137821a820b044c082819907260e5410b890703b20b6426882e702d2106c1fd800d00120434165847d06f6080210cc3b311c5044e10b800d02260c5437083b707720a32089c007001a002429d8537007a085c0058423071a0fcc3758497121e039410c898702260f5c15683390506056c00a85190a1a107c06b80d30bf6237c32d4241892e13fa111c5d3001d086e0ea854a8433125c1ca8470821b0b0c08641ff8dc2124c137847b06fa0daa07ec3fb048101be07e806e818b12241d980c483ab07540dd84590036115401881c1076e0ee419f847100fa08742ba80570a05075622c845508a2075403e819d0ba60e0c1b541fb878e12842b641d588aa11444c3833f07e506ee22a8451034e06ec1b6830e83770cfc0d381310a9e114422c845506a20dac1a181bb08aa11441ef41bb85da0ff407585d6834f116400d824708aa11441b682d708b2006c19f83f307e104c63b581310382208414f881105820adc40d41318aba1eec15c82c1103504a6094813102dd062e3368657042e23fc10f85db02aa0b4c0cc88b303b619240e8868f00d618140fd81eb041e19043374185894209a20bec62f0b1617b404b861a82ef123c245867282b3015c46f803b01e2191a087c6210b0e187c31185e90c2e123402b84f48113043c044415788760d320aac21106a60d7420e415186ee02020a5c4951185037e4c3837501be0672096c2a505461e92089c47b07f20a62086c2ab06ca0eb2084c021010a00a44ad4103830212c201dc03b021103ee01d891881a300ec24e40b7807623aa05ac03b02b101fe01d84a280df08d427e405987f202d2020c2ef06560bc201dc06f00fe0a7c05b80590076034415d82c10e2601040da86e681a300ec39682b705821c3a05bc03b0dfe0aec382407f80de1a5c01d82bb0d3d016602c803b0d920aec361406f867e01fc349806f053e0b0437e407f80760a9434f82b705360a9434482c10d1901be01d8729056e1c3202cc2bf0076016438282c105721c4a02cc03b053e1a7a01dc1c1036e03ec01d86ab067e1afc020829b0d720b0435a403b81f606fc01d833f0df60a94342403b816e03ec0df803b004a07da01dc1b700760b3c19f86e30e3601040ff870c8077024c0db833d054a00ec1518303081201f434d403b859e0be40a5815502ae0ae415282a3060206141f283e9069e01fc01d87e700de096406888c700b101fe10886e50dbe0db40ea406f88de05440a5815502ae00ec0d387e704b2095c02c806f0936126403f888d000a073c0c5822281f7070405b810d037e044c07d810302320ad435c41138d860ae4387410d838202dc160810d0dfe0a7c34b410d837e03ec08181190d6a0a7c33e40fb81f6040e15e86b081f70cec225832e81cb0c1424b8428816f039439b80fb05721c5c05b86a281f7070436640e58d460adc38b80b7853e0b0438440b5860e2274478849705d2183a052c247014a009a035c06b067e25bc0de809f00b6017410880b500d602dc19f817d027a13ec17f8975006502d6035833f059201ac18382c1068a027c018817d01ca05bc1ad813d016a0b1c1eb831f04ce0c8a072c09f02c605f407282c102060d8c012817d013e063c07d810c820701ac1a28307006203fc0808323052a0b1c0b182c10422040c0d283bb05a2063c086c09f025a07d2081c2c7013e058c0be806b068a0c1c01880ff020203941858357112608b41ec40ed82f625b2060c787054615aa035c09f046603a200ac5890206170400a853900d6085c30e82190c260fec3148491021a0e341c98395022618b434c80ed077a0f2c27380c1099e25c2089c10d071a18a42c4861d0206170403580150432184c0eb861901ea132c27083b3078d043600a806b0206) (q (ReplayFast.packedGroup 6 0x181402e84a903fe19ba016c0050172085c01b8605042203bc0788649083e0d8402e400580aa19b4047883700aa19b4247808d099213a4047866507da10541c684bf005a00dc3028233000a01c433788ed04de013a02ac02d011e08e402e839303020c2c04480c2805b0154336823500aa19b4108802d092609bc0708140805b00dc2ed808f0cca18142d1866f005a1324252842680ab176c13a80370c0a023426484cd097e0154037807b0cdd023e13a80370c0a023c2ed80930cda023426484cd097e029402a807a814b024c336808d099212fc266808f0bb609d4337806f00ab168c01b860502e6015411380a480df176c2d180370c0a05cc02a826f00de029631b80ab00fe02d202cc0590cd1025e11c813a811f060418380bb046603aa046c03705b6181201bc08d0cae168c01b80310cde122c108808f012e199417e80ad014a05543248257004e129a052c2fd0cae168c018866f091612cc31b4097811e024e11a80e4811f195c2d1839d0cd9023603585da80df195c00a827b0422168c0bd8065011e176c037866d043e0aa426680310c0a024c04680b480df124c03780e103aa117a047c10d0cae168c0bd82290422023c1118649062a19b405c848f05521334256812f002a1814067809304aa066426c88d9064a2452049c0ef01e224bc324408d8cda087c0bc8153029a02b43328907042a10140c480150c92095414284c5111a02dc23581ce80ff04742d140058b4600b403d85db023a001203dc4c9097e133412d85a302f609d402a807b0c6e047405a80ad0cca0854202808d0c9101ee262817b04ea02ac08e807e80ab03c407986490cd209841f78997044a18da002c02d099212fc2478071000a053407880f310f2192433481d10a4500162478071005a1334256825b0b4605ec13a80b500f602bc0598665000a046c0498420800b0154002407b815202c42ed8071814e18da02ec5a3002a019413d82110812025c32b866f02f601c403d848b0c920a2412b805d099a131431b84bd014a09b4302820f01e209140e980b5034202c400240a5901a0e441b9837101f501ee03885a302f6084404b866f09160a24266849f0812005403281d704c218dc03d860504b6203413485db01a61ff40c6839080f701c42d1817b0422025c337848b0512132425280e70bb6109c21f866480bb10b412b817b09160a2426283fb016e1cbc07880f90c0a19a4136805d119d01c62d1801500ca05ec108821700e202e430280970cde096c03d84a90a1a13141fd81d70c9210b407880b6812f151413780a480f7168c00a8065042e02e404b863700f619240ce80d38952131444680150c6e062420981cb05ea067c332810b01660c6433440978b46070c1388097002902e60388605042e19b40c588ff043e123c2ed80a78172168c00a80cf0cde025c45980d303a2029a04bc66f0952131444684cd095a01940c481cb033e03d4130809681eb19bc25484cd095a158c04bc0970c91033e03287f9021a05ec108826f011e003c324825501e225c426684c5095a22340ce81890396073c0cf846b038a02dc02988d9064a1bda053c20f0c91009e013811d014d009e10b80b90b1a009c30240a7842e14342ed821f0cda0fec03881d70c0a19240788255011a19bc13785d302c102360bd842d01ea02dc262407b895213140ba8275041e03c40fe807e804f075c1fd81c3117619240cc81d1041e009c33740718cae09b4108821700e204bc286407184da168c00a806500e219240bd8211042e04bc2ed8031043e19bc336807b01ea10b41fd84c50e5e02dc02e80f9119e19a2038c26d00e101ee129825b04ae1814324807180e2027c073851111fd01c610b86770a1900ee2cd8657071a029c03885d100d617ec0fd803b00f501c60538657071a01c42fd856d03f6126424f83b100f61304272808d02b2195415b82bb09b5029e32b80370ba201ac2fd803b0cb6237c00a403b8336222c32981990cae00ec185833f0cb2029c27684e112e60052053c0cf001a043434782d3116100ee03585fb02e6015c0c080eb062e029c32a80f300760052038c6570062196c03d848900e10566233846b07950386219843101c1013e0e881f08093012402782ca811322641cf406d80da09e43b0406d853e0a9c4054061843a0224098405d80ba016c0ee400d91fe0184289806b0716015c0b9801500ca085c036800d091a124432c415780ca003446640cb911a032c0e640358cd600d200dc01b038d055613181db129a217c132414f83360a720a0c45d0376117a09dc4930611040e44c83c1020504be04f813a823f07bc1a64113912a044a04ec09d0336016c09a801b04fe030208ec0650029027611a809d013e0c3204ec1350036049c0978021074205bc04e80e282271d1415f87a2821f06cc0fb40c583ca07d2047c08f0a61022e04580c4821b08b40aa40d581aa1402026c165009901160108044820b055c1ee834c81a7076c10640c585d60d7c4bd408f8806023a038c01500ca061448d4035864e1822006c3bf0932127c44684e504ee062416f400b8042160c01a800d0012001c29b806100e2077c0054071842e03140cc8907000e0034004853700e200d404981f1071a062c1378253007a0414086821f01a615cc2d686cf0b890436137803d021e05642fd4105807a041408781590bfd) (ReplayFast.packedGroup 6 0x125c11a802d092e08d401b8469000e00440098541005e00ac07e817f12060b1c1a581f0806f00b42a0802f005604a2016c91d09ee0a6200dc01b046607da00bc12d0a3d003e04e813503e1000e00b8495000600b4007804103da117421980430062137401b88d6808308cc016c02d04de005c0078003066212540188641003613741d6402d801e00c4016801b09b900b600b800f00060cfc1a1803110fe00b402089228087005c09c4041801609bc2f9402d808603ba00bc00f0006006c07d400f8062000c198800f002e09bc0128559092a117421884330abe07d41a1802d038a1b74113834a805b02a44b38869040e05ba00bc233001f09bc0fb4009812221ec189850505a9000e137846304de038424a8031004a0edc1dc80490006011c16082b3002e10e400488c3069201042eb84dd02ba045c073806080131254024826f076e000c159800909720b14023802501c200c41a38151005a003c18685690019003e0248003075e09bc25c889f05820ee402680b3076e009424a854d07ba0312001c3b904de01340598049004a038424a805900060b2c031815f02d20d24007830d066a10e4043809103e9003e00d84b4800710dc23d826f009a003c07082c9052201940358347061a000c07b406b892a09bc01280e11186019e2eb80f280cb09bc026800f05220e2401280e1092a1364109830d12b1018e02c83b904de0134007849501aa064c21b826f004a0f7202cc26f092a117a026c26f092a10aa024c26f05150116226844b0f51010e0038011047d00de06d84ea806b019403188ca806700cc3b88035067e04c4151876f0382016201ac03301ea1dc2019c2bb056e1db401b8766803708cc00cc043067e010c185801906aa006c1b682d3037213bc49f849508be043421b852a8037010c00c8049008a0c2c0c0801b0616003200dc0dd00360d5433b827d0389006e0f581991165006600c8043008a037404d80a1111606041f1835d068a141c06983c302de0b2c02680cf070e00ca00cc043008a01ac01a801b003214840538119068a155c22581f90c11006e00d888b08d202941b74035803606fc1b7401b8092010c022801b03d601f4036855707a60f34137853d124a059a00dc0670086222c0358089003611a4052401b8032029c1a280350036035a01ac9110186117c01a408980860114283807d91160f8a033c04311160c2c16c809b0126146c00680498086011401640438142222c0c0806b078203ac44c8103047e010c307814b118611cc23b800d026201241908035054a1db2024c3130116019a021c18102062264075888b0682010c02480c1058e0f3c17683a3086e0f72024c0430302028411f806b020a222c19c83e30206019c241819c80870604050823f011201ac082888b09de01f448e857d00860ce403382af08fa038a021c06b020a222c48e8181014208fc081804304de157a021c4ef0a5a010c02483a3038902261e0888b0302125c044842307e6243c1fa82cb056202ea044c08906fe0e142124105800e00442a08181047d038611a8493066e03840d3845e803b124400e40c78756031a07cc41b01f102be13080ae820300940e2409388fe024a022c09f0089037e1a680de812b033404a40fb804a075207cc41705e503d60e0802c81e7003409840b18292154c0dc80d901620e941a640af83c6107c057401d877e0072070c21101c103c61088104803f084400f40bf842202fa077c2110a6d035610880d481db084418e40e784220812071c2110265034e10880e2819f08441f040cb8422041a062c21107a102f610880bc8187084428b400f8422003a05dc21106c102e610882fe816f084414640b58422080a059c211040102c610881ee815f08440d24021804217ca056c0ad0e7a02bc15e833f0ef902be056873d02e20ae405740ad83821e040568171056e02be1608776815b07043c0833f05761df2055c26d02fe0404199802911e604f2014c26d027e04f42058029028502a60d8801709ba031201cc03905820062046c09d046100e601c880d004a02aa01cc039042e07da01cc08d038220ec01c82bb107102363e5808d057a20e201cc0a9026e20ec1188038811b023436d81c1015700e441d408d8f960ae4417833f011902a63e582bf1075023e047834f1101029e1b482a710890296012819c812f06fc0f8409388ea0b941eb408f88920ed2046c2c1018101fe1c9842280f70444177887705e210040b182e280e30fec487406f8bae04c202ec39b0351016601681bb00de06e402c807d02920d9c1d282b900b901be01681bb096d016639d802d037606e403e814906ce0e9402c404f805a013c39d82a5067e04c2027c02d05720afc02781bb037201f40a484b706ce0e9402ec76700b3047c1528130809f218c1608524806f0b0419f80c2805b156c11b83a7058200dc0dc8495058608441ff82d7086e0db40168009033206fc01881f707ba07c42b2895a806f00dc15e87b70f7e0a8439d40379026208c150876c805b06fc12440278922055a00ec065030603b406584c4800b195c01b8605000a02e4013801d0cca025c337823d012e19bc12f82cd006e181426b831100b1009e00280b90b46009c286401d800a02e413a85a3006e18140b98123061618dc059807f003a00b405a84cd009d01561ca8422809f001405c8217006e))) (q (ReplayFast.packedGroup 5 0x12c0d580af078a0a5c283400d924e00ac004c16b0a9201e43bc40078036011c0008007001205fc0068011003e04dc0da8127069213bc009401f8036011c003800900220034051809f0002233c0488067003e13bc295401f803605fc000805901fe06ac0c3835b019500460bf808500aa01fc1f98283092e04ac057834a801b006c0bf809f000206742118109119e0244006807b00dd0026003801b008e027c000867700e202ac0bf800910ee00440cc801f026e049402f401f8062015c2eb801e8023028c04f819d002204240c88035036e02e4020401f838a220c37c401181460004010819c800f006c023809f010a001c0138011033200a4034801e8053006c0188001009a006c000817f038a012c06440118036027c0518001033a0cfc084841302fe233c420824f012214ac008836306ae02fc1864027813e009c0a7830c804f028c04f8001033a0cfc084819102fe093a003c01b008e027c0188015000200e401481990836105c1c9839501e2039400382d90086014c09b81c104e603b41d68543007600140138518808705fc051809f07b6020c05782f3018e0712014c01b008e027c0428001033a0cfc08488fb005100e605181df045e0fec02d82410332106c05d822b075206bc05e402186de082c10480b501ce016c2b0401b8002006c023800100420124021803900a1016600180d90aa60712024c0490086011c01c808500020154070839307e6243c24b80b706960e5c0d686a902b60ce414140498092000400d4049808e0004010804300720124028c00d009d0126021800101c203e400080470042010c1ca8393008e00e40428001038a012c05780508087067401c8413018200e40238019033a104c024804280a313742a3404989ee215424b854101bd00e601c80470002012433b838d000601c402880578aa60b4a028c10300060144221802100060b741498015038a067c090405180420714441852e80930064001867700920704026c1b70161012601081c51106266a01cc047002a00640008677010a00a4001802b015a0a9c01c4047800207da021c00d034500060f58000808303041608050800306f40004035841602d2017c2bf0a0500060f381bf000203a401782a5053e1ebc09886f9019a0b042bc8937013100be29f82c1028a0afc3a1829b0e7d00060df833f0002143c089829f0582142c15d87f280030cfc017804f0226063c14f80cd012a043c1108001013201d403982c102e6015c0688115006a1eca017c1bf005e00de19f853c805f0a9c016c33f022500ae221829305ba0de41e4402990aa125c120834a802711d42398029120214aa003c30b060a) (q (ReplayFast.packedGroup 4 0xc0008096800b000c00081f1037a002400282c1054a1be2004c009028a00160018001000a07c2006c00300020bda004c003000207c40de8005057e0a9414f87d105821be2002c26d000a000c0de82a7006e0cfc00c8347009e063c0058007858a0202002c003000207ca001c0250006001400381ed015a002419f879d0546066c3d240098f5200043b187a3008a0f9a003c003004a001c0cd8016800f001401280090059001600180250336005c1198001000e00340cd8004800f066c00081f5037a001601282a7006d000e003800303da003c05681b5056e0234002400f800608cc000800d0336009415f800f067e140a007c2a70a790036007824a801300040de81f48007000c0de8007800e0be40cd802e800f00940cd8007028e066c0128036800f0a9c00382bf0e85001e15380250059001600087970eba01743aa400383ea00060018007044e08cc11a8025042e00540008031000a05b41df801d0a4e01dc27c40038012001c119803d004a066c10b80150002000c11d800c8007000400480070336199c1198235002a000c015400d8cce09ac00b8449011e0fa401f825c8013000c003802503d2066c1138233046a085c00a8001061a003400881b5087a0024002816d003a065a008c1e1000e00940f4819b06de089c00080230202) (ReplayFast.packedGroup 1 0xd0012000400181f103e60014019826d00160064089853f0686001a002c0050013)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14271 : (runProg 6 (evenMask 217) (s14271,get4 s14271 0) p14271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h34 h42 h68 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u50 := (R u49 (R u34 (R u18 Z2551 18) 34) 49)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u146 := (R (R (R (R u18 (R (R Z885 u2 2) u17 17) 18) u20 20) u22 22) u26 26)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u194 := (R u146 Z3488 146)
  have u195 := (R u146 Z3489 146)
  have u197 := (R u146 Z3491 146)
  have u199 := (R u146 Z3493 146)
  have u203 := (R u146 Z3496 146)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u165 := (R Z3670 u204 204)
  have u169 := (R Z3706 u204 204)
  have u172 := (R Z3732 u204 204)
  have u174 := (R Z3749 u204 204)
  have u177 := (R Z3774 u204 204)
  have u180 := (R Z3800 u204 204)
  have u182 := (R Z3817 u204 204)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u36 := (R (R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u42 42) u50 50) u162 162)
  have u38 := (R (R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u42 42) u50 50) u162 162)
  have u100 := (R u36 Z1818 36)
  have u103 := (R (R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2082 u72 72) u100 100) u102 102) 104) u120 120)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u138 := (R Z3417 u200 200)
  have u147 := (R Z3498 u193 193)
  have u149 := (R Z3517 u193 193)
  have u153 := (R Z3553 u193 193)
  have u156 := (R Z3582 u196 196)
  have u158 := (R Z3601 u198 198)
  have u39 := (R u103 Z1977 103)
  have good : Claims4 f s14271 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7369 u122 122),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1356,(R u127 Z3061 127),(R Z5147 u96 96)⟩,⟨(R u65 Z434 65),(R Z1627 u24 24),(R u127 Z3259 127),(R Z5966 u68 68)⟩,⟨(R u79 Z648 79),(R u36 Z2262 36),(R (R Z3992 u72 72) u87 87),Z6590⟩,⟨(R u112 (R u79 Z791 79) 112),(R u113 Z2632 113),(R (R (R Z4761 u42 42) u72 72) u106 106),(R Z6837 u68 68)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7680,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1415 u20 20) u26 26) u156 156),(R Z3120 u122 122),(R (R Z5462 u87 87) u96 96)⟩,⟨(R u90 Z499 90),(R u36 Z1828 36),Z3399,(R (R Z6026 u68 68) u122 122)⟩,⟨Z695,(R Z2344 u111 111),(R Z4078 u96 96),(R Z6670 u122 122)⟩,⟨Z1037,(R u49 Z2719 49),(R (R (R Z4884 u42 42) u72 72) u106 106),(R Z6878 u68 68)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z7788,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1464,(R u127 Z3166 127),(R (R (R Z5656 u42 42) u96 96) u106 106)⟩,⟨(R u79 Z555 79),(R u104 (R u103 Z2004 103) 104),Z3589,Z6086⟩,⟨Z722,(R u112 (R u104 Z2494 104) 112),(R Z4426 u96 96),(R Z6723 u68 68)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R u127 (R u103 Z2846 103) 127),(R (R (R Z4959 u42 42) u87 87) u106 106),Z6980⟩⟩,⟨⟨Z300,(R u90 (R u86 Z1531 86) 90),Z3227,(R (R Z5751 u96 96) u120 120)⟩,⟨Z604,Z2214,Z3829,Z6330⟩,⟨(R u79 Z745 79),(R u113 Z2533 113),(R (R Z4656 u42 42) u106 106),(R Z6815 u68 68)⟩,⟨(R u90 Z1267 90),(R Z2961 u122 122),(R Z5054 u120 120),Z7028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7597,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1381,Z3071,(R (R Z5177 u42 42) u106 106)⟩,⟨(R u65 Z446 65),(R Z1631 u24 24),(R u63 Z3266 63),(R Z5995 u68 68)⟩,⟨(R u79 Z659 79),Z2278,(R Z4004 u72 72),(R Z6599 u122 122)⟩,⟨Z917,(R u113 Z2636 113),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R Z6852 u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7700,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u90 Z1423 90),Z3124,(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120)⟩,⟨(R u15 Z517 15),(R u38 Z1879 38),Z3439,Z6042⟩,⟨Z703,(R u38 Z2357 38),Z4140,Z6683⟩,⟨(R (R (R Z1048 u17 17) u22 22) u149 149),(R u113 Z2738 113),(R (R Z4902 u72 72) u120 120),(R (R Z6883 u68 68) u122 122)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7794,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1494,Z3195,(R (R (R Z5690 u42 42) u106 106) u120 120)⟩,⟨Z565,(R u104 (R u103 Z2010 103) 104),Z3616,Z6095⟩,⟨(R u15 Z728 15),(R u112 (R Z2503 u111 111) 112),(R Z4458 u120 120),(R Z6729 u68 68)⟩,⟨Z1142,(R (R Z2883 u24 24) u40 40),(R Z4988 u120 120),Z6987⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R u86 Z1535 86),(R u63 Z3234 63),(R (R (R Z5844 u42 42) u106 106) u120 120)⟩,⟨(R Z615 u68 68),Z2229,Z3860,(R Z6346 u122 122)⟩,⟨(R u79 Z751 79),(R u113 Z2537 113),(R (R Z4672 u42 42) u106 106),(R Z6823 u68 68)⟩,⟨(R u90 Z1317 90),(R (R (R (R Z2991 u26 26) u42 42) u50 50) u186 186),(R (R Z5091 u87 87) u96 96),Z7034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7655,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1390,Z3089,Z5192⟩,⟨(R u65 Z452 65),(R u103 Z1808 103),(R u63 Z3273 63),(R Z6010 u68 68)⟩,⟨Z685,Z2318,(R Z4026 u72 72),Z6622⟩,⟨(R u84 Z951 84),(R (R (R Z2669 u20 20) u50 50) u180 180),(R Z4836 u72 72),(R Z6858 u68 68)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7710,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1430,(R u127 Z3151 127),(R (R (R Z5601 u42 42) u96 96) u106 106)⟩,⟨(R u15 Z529 15),(R u103 Z1913 103),Z3460,Z6059⟩,⟨Z709,(R u112 Z2377 112),(R Z4178 u120 120),Z6702⟩,⟨(R Z1075 u87 87),Z2753,Z4909,Z6899⟩⟩,⟨⟨⟨Z244,Z7810,Z244,Z244⟩,Z1499,Z3211,Z5707⟩,⟨Z586,(R (R (R Z2107 u33 33) u42 42) u169 169),Z3620,Z6146⟩,⟨(R u15 Z734 15),(R (R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50) u177 177),Z4506,(R (R Z6778 u68 68) u122 122)⟩,⟨Z1235,(R u49 Z2920 49),(R (R (R Z5005 u42 42) u96 96) u106 106),Z7004⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R u86 Z1546 86),(R u63 Z3247 63),(R (R Z5852 u42 42) u106 106)⟩,⟨(R u15 Z621 15),(R Z2237 u111 111),Z3874,Z6478⟩,⟨(R u15 Z759 15),(R u49 Z2595 49),(R Z4733 u72 72),(R Z6827 u68 68)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R u63 Z3035 63),(R (R Z5120 u42 42) u106 106),Z7141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7659 u122 122),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1400,Z3107,(R (R (R Z5447 u42 42) u87 87) u106 106)⟩,⟨(R (R (R (R Z485 u2 2) u26 26) u42 42) u138 138),(R Z1815 u100 100),Z3392,(R Z6018 u68 68)⟩,⟨Z691,Z2328,(R (R Z4040 u72 72) u120 120),Z6654⟩,⟨(R u88 (R u84 Z1003 84) 88),(R u49 Z2706 49),(R Z4848 u72 72),(R Z6870 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u20 20) u132 132),Z7727,(R (R (R Z162 u2 2) u20 20) u132 132),(R (R (R Z162 u2 2) u20 20) u132 132)⟩,(R u84 Z1440 84),(R u127 Z3162 127),(R (R Z5636 u42 42) u106 106)⟩,⟨(R u79 Z544 79),(R u38 (R u34 Z1931 34) 38),Z3536,Z6071⟩,⟨Z716,(R (R Z2399 u102 102) u106 106),(R (R (R Z4342 u42 42) u87 87) u106 106),(R Z6713 u68 68)⟩,⟨(R u86 Z1111 86),(R u86 Z2797 86),(R Z4918 u120 120),Z6974⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u22 22) u134 134),(R Z7847 u122 122),(R (R (R Z268 u2 2) u22 22) u134 134),(R (R (R Z268 u2 2) u22 22) u134 134)⟩,Z1510,Z3223,(R (R (R Z5736 u42 42) u96 96) u106 106)⟩,⟨Z591,(R Z2133 u106 106),Z3741,Z6274⟩,⟨(R u15 Z741 15),(R u113 Z2528 113),(R (R Z4542 u96 96) u120 120),(R Z6807 u68 68)⟩,⟨(R (R (R Z1260 u17 17) u26 26) u153 153),(R u113 Z2953 113),(R (R Z5037 u42 42) u106 106),Z7012⟩⟩,⟨⟨(R u1 Z415 1),(R u63 (R u15 Z1572 15) 63),(R u127 Z3252 127),Z5943⟩,⟨(R u15 Z634 15),Z2242,Z3881,Z6514⟩,⟨(R u15 Z764 15),(R u49 Z2610 49),(R (R (R Z4744 u42 42) u72 72) u106 106),(R Z6833 u68 68)⟩,⟨Z1341,(R u127 Z3050 127),Z5136,Z7165⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z7455,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1364,(R u127 Z3062 127),(R (R Z5173 u42 42) u106 106)⟩,⟨(R u65 Z437 65),(R Z1628 u24 24),(R u127 Z3261 127),(R Z5982 u68 68)⟩,⟨(R u79 Z656 79),(R (R (R Z2265 u42 42) u48 48) u172 172),(R Z3998 u72 72),Z6594⟩,⟨(R u113 (R u65 Z853 65) 113),(R u113 Z2633 113),(R Z4767 u72 72),(R (R Z6838 u68 68) u122 122)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z7682,(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,(R (R (R Z1416 u20 20) u26 26) u156 156),(R Z3121 u122 122),(R (R Z5463 u87 87) u96 96)⟩,⟨(R u90 Z502 90),(R u36 (R u34 Z1832 34) 36),Z3405,(R (R Z6027 u68 68) u122 122)⟩,⟨Z696,(R Z2347 u111 111),(R (R Z4096 u42 42) u106 106),Z6674⟩,⟨Z1038,(R u113 Z2727 113),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R Z6879 u68 68)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7789,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1470,Z3175,(R (R Z5660 u96 96) u120 120)⟩,⟨(R u79 Z556 79),(R u104 (R u103 Z2006 103) 104),Z3591,Z6087⟩,⟨Z723,(R u112 (R u104 Z2495 104) 112),(R (R Z4444 u42 42) u106 106),(R Z6726 u68 68)⟩,⟨(R u86 Z1122 86),(R u127 (R u103 Z2849 103) 127),(R Z4964 u87 87),Z6983⟩⟩,⟨⟨(R u15 Z302 15),(R u90 Z1532 90),(R Z3228 u122 122),(R Z5752 u96 96)⟩,⟨Z607,Z2217,Z3830,Z6331⟩,⟨(R u79 Z747 79),(R u113 Z2534 113),(R (R (R Z4662 u42 42) u106 106) u120 120),(R Z6816 u68 68)⟩,⟨(R u90 Z1268 90),(R (R (R Z2987 u26 26) u50 50) u186 186),(R Z5055 u120 120),Z7029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7602,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1382,Z3085,Z5181⟩,⟨(R u65 Z447 65),(R u113 (R u65 Z1701 65) 113),(R u63 Z3268 63),(R Z5998 u68 68)⟩,⟨(R u79 Z660 79),(R u112 Z2287 112),(R (R Z4006 u72 72) u96 96),Z6610⟩,⟨Z934,Z2645,(R (R Z4811 u72 72) u87 87),(R Z6853 u68 68)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7702,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u90 Z1424 90),(R u63 Z3127 63),(R (R (R Z5492 u42 42) u87 87) u106 106)⟩,⟨(R u15 Z518 15),(R (R (R Z1897 u33 33) u39 39) u165 165),Z3454,Z6043⟩,⟨Z704,Z2358,(R Z4146 u96 96),(R Z6686 u122 122)⟩,⟨(R u86 Z1057 86),(R u113 Z2739 113),(R Z4903 u72 72),Z6890⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7795 u122 122),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1495,Z3196,(R (R Z5691 u42 42) u106 106)⟩,⟨Z573,(R (R u103 Z2029 103) u111 111),Z3617,(R Z6098 u122 122)⟩,⟨(R u15 Z730 15),(R u49 Z2514 49),(R Z4470 u96 96),(R Z6737 u68 68)⟩,⟨(R Z1150 u24 24),(R (R Z2884 u24 24) u40 40),(R Z4991 u96 96),Z6989⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z1536,(R u63 Z3238 63),(R (R Z5846 u42 42) u106 106)⟩,⟨(R Z616 u68 68),Z2230,Z3861,Z6430⟩,⟨(R u79 Z752 79),(R u113 Z2540 113),(R Z4682 u120 120),(R Z6824 u68 68)⟩,⟨(R u90 Z1320 90),Z3018,(R (R (R Z5095 u42 42) u87 87) u106 106),Z7123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7656,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1392,Z3091,(R (R (R Z5436 u42 42) u87 87) u106 106)⟩,⟨Z459,(R u103 Z1809 103),(R u127 Z3291 127),(R Z6011 u68 68)⟩,⟨Z688,Z2319,(R Z4028 u72 72),Z6623⟩,⟨(R u84 Z952 84),(R u84 Z2682 84),(R (R Z4838 u72 72) u96 96),(R Z6860 u68 68)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z7720,(R Z139 u68 68),(R Z139 u68 68)⟩,(R u90 (R u84 Z1434 84) 90),(R u127 Z3152 127),(R (R Z5605 u96 96) u120 120)⟩,⟨(R u15 Z531 15),(R Z1922 u102 102),Z3464,Z6066⟩,⟨Z711,(R u112 Z2378 112),Z4186,(R Z6706 u122 122)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R u38 Z2767 38),(R Z4910 u96 96),Z6937⟩⟩,⟨⟨⟨Z247,Z7812,Z247,Z247⟩,Z1500,Z3213,(R (R (R Z5732 u42 42) u96 96) u106 106)⟩,⟨Z588,(R (R (R Z2108 u33 33) u42 42) u169 169),Z3724,Z6150⟩,⟨(R u15 Z735 15),(R u113 Z2525 113),(R (R (R Z4526 u42 42) u96 96) u106 106),(R Z6782 u68 68)⟩,⟨Z1247,(R u49 Z2921 49),(R (R Z5009 u96 96) u120 120),Z7006⟩⟩,⟨⟨(R u1 Z408 1),Z1553,(R u127 Z3248 127),(R Z5872 u120 120)⟩,⟨(R u15 Z622 15),(R Z2238 u111 111),Z3875,Z6482⟩,⟨(R u15 Z760 15),(R u49 Z2596 49),(R (R Z4736 u72 72) u87 87),(R (R Z6828 u68 68) u122 122)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R u63 Z3037 63),Z5125,Z7143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7662,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1401,Z3114,(R Z5452 u87 87)⟩,⟨(R u90 Z488 90),(R u36 (R u34 Z1820 34) 36),Z3394,(R Z6019 u68 68)⟩,⟨Z692,Z2341,(R Z4042 u72 72),Z6655⟩,⟨(R u88 (R u84 Z1014 84) 88),(R u49 Z2707 49),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R Z6875 u68 68)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7730,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1447,(R u127 Z3163 127),(R Z5650 u120 120)⟩,⟨(R u79 Z545 79),(R u38 (R u34 Z1941 34) 38),Z3542,Z6078⟩,⟨Z718,(R u63 (R u15 Z2417 15) 63),(R (R (R Z4344 u42 42) u87 87) u106 106),(R Z6719 u68 68)⟩,⟨(R u86 Z1112 86),(R (R Z2800 u102 102) u120 120),Z4919,Z6977⟩⟩,⟨⟨⟨(R u86 Z281 86),Z7849,(R u86 Z281 86),(R u86 Z281 86)⟩,Z1516,(R Z3224 u122 122),(R (R (R Z5737 u42 42) u96 96) u106 106)⟩,⟨Z594,(R Z2134 u106 106),Z3763,Z6278⟩,⟨(R u79 Z742 79),(R u113 Z2529 113),(R Z4546 u96 96),(R Z6809 u68 68)⟩,⟨(R u90 Z1262 90),(R u113 Z2955 113),(R (R (R Z5039 u42 42) u106 106) u120 120),Z7013⟩⟩,⟨⟨(R u1 Z423 1),(R u63 (R u15 Z1573 15) 63),(R u127 Z3253 127),(R Z5954 u68 68)⟩,⟨(R u79 Z645 79),(R u36 Z2250 36),Z3885,Z6515⟩,⟨(R u15 Z766 15),(R u113 Z2621 113),(R Z4749 u72 72),(R Z6834 u68 68)⟩,⟨Z1343,(R u127 Z3051 127),(R (R (R Z5141 u42 42) u96 96) u106 106),Z7167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33) u129 129),Z7458,(R (R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33) u129 129),(R (R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33) u129 129)⟩,Z1366,(R u127 Z3063 127),(R (R (R Z5175 u42 42) u106 106) u120 120)⟩,⟨(R u65 Z440 65),Z1629,(R u127 (R Z3263 u111 111) 127),(R Z5987 u68 68)⟩,⟨(R u79 Z657 79),(R u112 Z2274 112),(R Z4000 u72 72),Z6595⟩,⟨(R u113 (R u65 Z856 65) 113),(R u113 Z2634 113),(R (R Z4801 u72 72) u87 87),(R Z6850 u68 68)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7683,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1418 u20 20) u26 26) u156 156),Z3122,(R (R (R Z5488 u42 42) u87 87) u106 106)⟩,⟨(R Z507 u106 106),(R u36 (R u34 Z1833 34) 36),Z3434,Z6030⟩,⟨Z697,Z2348,(R Z4110 u120 120),Z6678⟩,⟨(R (R (R Z1044 u17 17) u22 22) u149 149),(R u113 Z2731 113),(R (R (R Z4887 u42 42) u72 72) u106 106),(R Z6881 u68 68)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7791,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1471,Z3177,(R Z5661 u96 96)⟩,⟨(R u79 Z557 79),(R u104 (R u103 Z2007 103) 104),Z3614,Z6090⟩,⟨(R u15 Z726 15),(R u112 (R u104 Z2497 104) 112),Z4448,(R Z6727 u68 68)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z2880 u40 40),(R Z4965 u87 87),Z6984⟩⟩,⟨⟨(R u15 Z308 15),(R u90 Z1533 90),(R Z3229 u122 122),(R (R (R Z5840 u42 42) u106 106) u120 120)⟩,⟨(R Z612 u68 68),Z2218,Z3831,Z6339⟩,⟨(R u79 Z748 79),(R u113 Z2535 113),(R (R (R Z4664 u42 42) u106 106) u120 120),(R Z6820 u68 68)⟩,⟨Z1287,(R (R (R (R Z2989 u26 26) u42 42) u50 50) u186 186),Z5056,Z7031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7640,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1388,Z3086,(R Z5190 u120 120)⟩,⟨(R u65 Z449 65),(R u113 (R u65 Z1704 65) 113),(R u63 Z3269 63),(R Z5999 u68 68)⟩,⟨Z669,(R (R Z2292 u100 100) u106 106),(R (R (R Z4022 u42 42) u72 72) u106 106),Z6611⟩,⟨Z935,Z2647,(R (R Z4827 u72 72) u96 96),(R Z6854 u68 68)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7706,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u84 Z1428 84),(R u63 Z3128 63),(R (R (R Z5493 u42 42) u87 87) u106 106)⟩,⟨(R u15 Z519 15),(R u103 Z1911 103),Z3456,Z6050⟩,⟨Z705,(R u38 Z2368 38),(R (R Z4162 u42 42) u106 106),Z6695⟩,⟨(R u86 Z1058 86),(R u113 Z2743 113),(R Z4906 u87 87),Z6893⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7808,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1496,Z3197,(R (R Z5692 u42 42) u106 106)⟩,⟨Z579,Z2083,Z3618,(R Z6099 u122 122)⟩,⟨(R u15 Z731 15),(R u49 Z2515 49),(R (R Z4488 u42 42) u106 106),(R Z6744 u68 68)⟩,⟨(R Z1153 u24 24),(R (R Z2885 u24 24) u40 40),(R (R Z4995 u42 42) u106 106),Z6990⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R u90 (R u86 Z1543 86) 90),(R u63 Z3241 63),(R (R (R Z5850 u42 42) u106 106) u120 120)⟩,⟨(R Z617 u68 68),Z2235,Z3862,Z6442⟩,⟨(R u79 Z754 79),(R u113 Z2568 113),(R Z4722 u120 120),(R Z6825 u68 68)⟩,⟨(R u90 Z1326 90),(R u63 Z3024 63),(R Z5100 u87 87),Z7124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7657,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1393,Z3096,(R Z5441 u87 87)⟩,⟨(R (R (R (R Z483 u2 2) u26 26) u42 42) u138 138),(R u103 Z1810 103),(R u127 (R u112 Z3293 112) 127),(R Z6014 u68 68)⟩,⟨Z689,Z2326,(R Z4030 u72 72),(R Z6626 u122 122)⟩,⟨(R Z969 u87 87),(R u84 Z2688 84),(R (R (R Z4842 u42 42) u72 72) u106 106),(R Z6861 u68 68)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z7723,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u90 (R u84 Z1435 84) 90),(R u127 Z3153 127),(R (R Z5633 u42 42) u106 106)⟩,⟨(R u79 Z539 79),(R u38 (R u34 Z1929 34) 38),Z3465,Z6067⟩,⟨Z714,Z2384,(R Z4320 u87 87),(R Z6710 u122 122)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z2775 u22 22) u50 50) u182 182),(R (R Z4914 u42 42) u106 106),Z6962⟩⟩,⟨⟨⟨Z249,Z7813,Z249,Z249⟩,Z1503,Z3217,(R (R (R Z5733 u42 42) u96 96) u106 106)⟩,⟨Z589,(R Z2130 u106 106),Z3733,Z6162⟩,⟨(R u15 Z737 15),(R u113 Z2526 113),(R (R (R Z4528 u42 42) u96 96) u106 106),(R Z6785 u68 68)⟩,⟨(R (R (R Z1257 u17 17) u26 26) u153 153),(R u49 Z2932 49),(R Z5011 u96 96),Z7007⟩⟩,⟨⟨(R u1 Z411 1),(R u63 (R u15 Z1563 15) 63),(R u127 Z3249 127),Z5879⟩,⟨(R u15 Z630 15),(R Z2240 u111 111),Z3879,Z6486⟩,⟨(R u15 Z761 15),(R u49 Z2598 49),(R Z4738 u72 72),(R Z6830 u68 68)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R u127 Z3045 127),(R (R Z5131 u42 42) u106 106),Z7150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7663,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1404,Z3116,(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106)⟩,⟨(R u90 Z491 90),(R u36 (R u34 Z1821 34) 36),Z3395,(R Z6022 u68 68)⟩,⟨Z693,(R Z2342 u111 111),(R Z4046 u72 72),Z6662⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u49 Z2713 49),(R (R Z4857 u72 72) u96 96),(R Z6876 u68 68)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z7731 u122 122),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1452,(R u127 Z3164 127),(R Z5651 u120 120)⟩,⟨(R u79 Z550 79),(R u38 (R u34 Z1942 34) 38),Z3572,Z6082⟩,⟨Z720,(R u63 (R u15 Z2420 15) 63),Z4422,(R Z6720 u68 68)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z2806,Z4920,Z6978⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z1522 u22 22) u26 26) u158 158),(R Z3225 u122 122),(R Z5742 u96 96)⟩,⟨Z595,Z2189,Z3826,Z6286⟩,⟨(R u79 Z743 79),(R u113 Z2530 113),(R Z4550 u96 96),(R Z6810 u68 68)⟩,⟨(R u90 Z1264 90),(R u113 Z2956 113),(R (R Z5040 u42 42) u106 106),Z7014⟩⟩,⟨⟨(R u1 Z426 1),(R u127 (R u79 Z1595 79) 127),(R u127 Z3254 127),(R Z5955 u68 68)⟩,⟨(R u79 Z646 79),(R u36 Z2251 36),(R Z3974 u72 72),Z6583⟩,⟨(R u79 Z785 79),(R u113 Z2622 113),(R Z4756 u72 72),(R Z6835 u68 68)⟩,⟨Z1344,(R u127 Z3056 127),(R (R Z5145 u96 96) u120 120),Z7332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7460 u122 122),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1370,Z3068,(R (R Z5176 u42 42) u106 106)⟩,⟨(R u65 Z441 65),(R Z1630 u24 24),(R u63 Z3265 63),(R Z5994 u68 68)⟩,⟨(R u79 Z658 79),(R u112 Z2275 112),(R Z4002 u72 72),(R Z6598 u122 122)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u113 Z2635 113),(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z6851 u68 68)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7697,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u90 (R u84 Z1422 84) 90),(R Z3123 u122 122),(R (R (R Z5489 u42 42) u87 87) u106 106)⟩,⟨Z512,(R u36 (R u34 Z1834 34) 36),Z3437,Z6038⟩,⟨Z702,(R u38 Z2356 38),Z4114,Z6682⟩,⟨(R (R (R Z1046 u17 17) u22 22) u149 149),(R u113 Z2732 113),(R (R (R Z4888 u42 42) u72 72) u106 106),(R (R Z6882 u68 68) u122 122)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7792,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1490,Z3194,(R Z5662 u96 96)⟩,⟨Z562,(R u104 (R u103 Z2009 103) 104),Z3615,Z6094⟩,⟨(R u15 Z727 15),(R u112 (R u104 Z2498 104) 112),Z4452,(R Z6728 u68 68)⟩,⟨Z1141,(R (R Z2882 u24 24) u40 40),(R (R Z4984 u42 42) u106 106),Z6986⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R u86 Z1534 86),(R u63 Z3232 63),(R (R Z5841 u42 42) u106 106)⟩,⟨Z614,Z2224,Z3832,Z6343⟩,⟨(R u79 Z749 79),(R u113 Z2536 113),(R (R Z4668 u42 42) u106 106),(R Z6821 u68 68)⟩,⟨(R u90 Z1315 90),(R (R (R (R Z2990 u26 26) u42 42) u50 50) u186 186),(R Z5090 u87 87),Z7032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7654,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1389,Z3087,(R Z5191 u120 120)⟩,⟨(R u65 Z450 65),(R u113 (R u65 Z1705 65) 113),(R u63 Z3271 63),(R Z6006 u68 68)⟩,⟨Z671,Z2295,(R (R (R Z4024 u42 42) u72 72) u106 106),Z6615⟩,⟨(R (R (R Z941 u17 17) u20 20) u147 147),(R u36 Z2664 36),(R (R (R Z4831 u42 42) u72 72) u106 106),(R (R Z6855 u68 68) u122 122)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7709,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u84 Z1429 84),(R u63 Z3140 63),(R Z5508 u87 87)⟩,⟨(R u15 Z524 15),(R u103 Z1912 103),Z3458,Z6054⟩,⟨Z708,(R (R (R Z2371 u42 42) u48 48) u174 174),(R (R Z4164 u42 42) u106 106),(R Z6698 u122 122)⟩,⟨(R u86 Z1059 86),(R u113 Z2745 113),Z4908,Z6896⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7809,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1497,Z3201,(R Z5706 u120 120)⟩,⟨Z582,(R (R (R Z2104 u33 33) u42 42) u169 169),Z3619,Z6126⟩,⟨(R u15 Z732 15),(R u49 Z2518 49),(R Z4502 u120 120),(R Z6773 u68 68)⟩,⟨(R Z1154 u24 24),Z2912,Z5001,(R Z6991 u122 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R u90 (R u86 Z1544 86) 90),(R u63 Z3244 63),(R (R (R Z5851 u42 42) u106 106) u120 120)⟩,⟨Z618,(R Z2236 u111 111),Z3863,Z6474⟩,⟨(R (R u79 Z757 79) u111 111),(R (R (R Z2593 u82 82) u98 98) u122 122),(R Z4726 u120 120),(R Z6826 u68 68)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R u63 Z3025 63),(R Z5116 u96 96),Z7126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7658,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1394,Z3105,(R (R Z5443 u87 87) u96 96)⟩,⟨(R (R (R (R Z484 u2 2) u26 26) u42 42) u138 138),Z1811,(R u127 (R u112 Z3296 112) 127),(R Z6015 u68 68)⟩,⟨Z690,Z2327,(R (R Z4038 u72 72) u120 120),(R Z6627 u122 122)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z2694 u100 100) u120 120),(R (R Z4846 u72 72) u120 120),(R (R Z6862 u68 68) u122 122)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z7724,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u90 Z1436 90),(R u127 Z3154 127),(R (R (R Z5635 u42 42) u106 106) u120 120)⟩,⟨(R u79 Z543 79),(R u38 (R u34 Z1930 34) 38),Z3467,Z6070⟩,⟨Z715,(R u112 Z2390 112),(R Z4324 u87 87),(R Z6711 u122 122)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R u86 Z2788 86),Z4915,Z6973⟩⟩,⟨⟨⟨(R u38 Z262 38),Z7846,(R u38 Z262 38),(R u38 Z262 38)⟩,Z1504,Z3219,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120)⟩,⟨Z590,(R Z2131 u106 106),Z3739,(R Z6166 u122 122)⟩,⟨(R u15 Z739 15),(R u113 Z2527 113),(R Z4534 u96 96),(R Z6789 u68 68)⟩,⟨(R (R (R Z1259 u17 17) u26 26) u153 153),(R u113 Z2952 113),(R (R Z5036 u42 42) u106 106),Z7011⟩⟩,⟨⟨(R u1 Z414 1),(R u63 (R u15 Z1569 15) 63),(R u127 Z3250 127),Z5935⟩,⟨(R u15 Z632 15),(R Z2241 u111 111),Z3880,(R Z6490 u122 122)⟩,⟨(R u15 Z763 15),(R u49 Z2609 49),(R (R Z4740 u72 72) u96 96),(R Z6831 u68 68)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R u127 Z3049 127),(R Z5135 u120 120),Z7163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7665,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1413,(R Z3119 u122 122),(R (R (R Z5461 u87 87) u96 96) u120 120)⟩,⟨(R u90 Z497 90),(R u36 (R u34 Z1822 34) 36),Z3397,(R Z6023 u68 68)⟩,⟨Z694,(R Z2343 u111 111),Z4074,Z6666⟩,⟨Z1023,(R u49 Z2718 49),(R (R Z4858 u72 72) u96 96),(R (R Z6877 u68 68) u122 122)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z7771,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1455,(R u127 Z3165 127),Z5652⟩,⟨(R u79 Z551 79),(R u38 (R u34 Z1943 34) 38),Z3575,Z6083⟩,⟨Z721,(R u112 (R u104 Z2491 104) 112),Z4424,(R Z6722 u68 68)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R u63 Z2815 63),(R Z4953 u87 87),Z6979⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z1525 u22 22) u26 26) u158 158),(R Z3226 u122 122),(R (R Z5750 u96 96) u120 120)⟩,⟨Z603,Z2191,Z3827,Z6319⟩,⟨(R u79 Z744 79),(R u113 Z2531 113),(R (R Z4652 u42 42) u106 106),(R Z6814 u68 68)⟩,⟨(R u90 Z1265 90),(R u113 Z2958 113),(R (R Z5041 u42 42) u106 106),Z7027⟩⟩,⟨⟨Z429,(R u127 (R u79 Z1598 79) 127),(R u127 Z3257 127),(R Z5958 u68 68)⟩,⟨(R u79 Z647 79),Z2252,(R Z3978 u72 72),Z6587⟩,⟨(R u112 (R u79 Z788 79) 112),(R u113 Z2623 113),(R (R Z4757 u72 72) u96 96),(R Z6836 u68 68)⟩,⟨Z1355,(R u127 Z3057 127),(R Z5146 u96 96),Z7364⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14271 ok14271)
