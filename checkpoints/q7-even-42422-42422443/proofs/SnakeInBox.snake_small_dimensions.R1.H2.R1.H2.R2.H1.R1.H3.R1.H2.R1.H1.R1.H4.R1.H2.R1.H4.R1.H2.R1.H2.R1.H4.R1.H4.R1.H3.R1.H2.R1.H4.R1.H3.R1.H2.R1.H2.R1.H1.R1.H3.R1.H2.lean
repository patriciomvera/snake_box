import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s34302 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17249050873) (lf 90117) (lf 90117)) (node (lf 1319055) (lf 1116999922186387510) (lf 1319055) (lf 1319055)) (node (lf 1876165) (lf 837768491032854580) (lf 1876165) (lf 1876165)) (node (lf 136905372803303) (lf 7231790286609372577804) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 4899282953) (lf 3391797) (lf 4899282953) (lf 4899282953)) (node (lf 1941675) (lf 1117012567442522202) (lf 1941675) (lf 1941675)) (node (lf 1810629) (lf 1117002666804314176) (lf 1810629) (lf 1810629)) (node (lf 8855513644349823500462) (lf 127554489745446) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1224988445433233416) (lf 3260771) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702859460787) (lf 1116978477548240924) (lf 134702859460787) (lf 134702859460787)) (node (lf 65426781003847) (lf 122605479329812) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147495) (lf 14764703832) (lf 8121147495) (lf 8121147495))) (node (node (lf 5973155849) (lf 837759151358033948) (lf 5973155849) (lf 5973155849)) (node (lf 103916399648923) (lf 100059853537320) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 5460866824533992112136) (lf 942181) (lf 942181)) (node (lf 70926889558109) (lf 1098981670956761148) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1204363) (lf 3326217) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 109955995164736) (lf 319523) (lf 319523)) (node (lf 7896134315035445444742) (lf 7896134304032744914996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960523) (lf 747674509863337996) (lf 7449960523) (lf 7449960523))) (node (node (lf 9597722763) (lf 3506497) (lf 9597722763) (lf 9597722763)) (node (lf 16040452267) (lf 810727101253877776) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 1135043453861691456) (lf 16040714439) (lf 16040714439)) (node (lf 2105585) (lf 115460666966066) (lf 2105585) (lf 2105585))) (node (node (lf 82814444134824463330082835) (lf 3178869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 9150404801462079504412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 14966882372) (lf 8120901705) (lf 8120901705)) (node (lf 16577650871) (lf 1044926379995103270) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 102265520603176) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504349) (lf 136347495432232) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 101164197019656) (lf 1925283) (lf 1925283)) (node (lf 141304224719037) (lf 8560280150977884684358) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 13221601413) (lf 13221601413)) (node (lf 127005338427527) (lf 136347495432227) (lf 127005338427527) (lf 127005338427527)) (node (lf 12101532535098123534344) (lf 927841584031465526) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13429788193594314408036) (lf 91269397528596) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206980094170578948) (lf 3457353) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 92487031319405306755432466) (lf 837748699823554576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12470512453668972421186) (lf 8855401038958056620110) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315731) (lf 107764756545596) (lf 16846315731) (lf 16846315731))) (node (node (lf 3557007381) (lf 3506557) (lf 3557007381) (lf 3557007381)) (node (lf 35737953558581) (lf 8043681221830785957916) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855771) (lf 16376127604) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456441) (lf 9002857885863061717048) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478164980977407000588) (lf 819750800632234030) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091037) (lf 1135024762163740712) (lf 16980091037) (lf 16980091037)) (node (lf 1099008067021611204) (lf 7231952413996934955016) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 1007735))) (node (node (node (lf 13355835527) (lf 3424553) (lf 13355835527) (lf 13355835527)) (node (lf 58827831894059) (lf 963883583041880142) (lf 58827831894059) (lf 58827831894059)) (node (lf 12175328513094792527882) (lf 1080966172667019322) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2072813) (lf 7305757411287486660628) (lf 2072813) (lf 2072813))) (node (node (lf 1140973579) (lf 3424599) (lf 1140973579) (lf 1140973579)) (node (lf 31339638579221) (lf 8855401004873196158992) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832672917) (lf 1004413776705437704) (lf 14832672917) (lf 14832672917)) (node (lf 16712114419) (lf 134153572876356) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691175955) (lf 837759150552727568) (lf 3691175955) (lf 3691175955)) (node (lf 8120639529) (lf 837765192095219752) (lf 8120639529) (lf 8120639529)) (node (lf 16980353243) (lf 1004413780866187334) (lf 16980353243) (lf 16980353243)) (node (lf 8255332443) (lf 7453367414664683094076) (lf 8255332443) (lf 8255332443))) (node (node (lf 121508719730837) (lf 98966985769012) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 963865983540789294) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 891787498916200456) (lf 16577781959) (lf 16577781959)) (lf 2023615)))) (node (node (node (node (lf 155659) (lf 3162371) (lf 155659) (lf 155659)) (node (lf 1269903) (lf 900822190994817082) (lf 1269903) (lf 1269903)) (node (lf 56630687948871) (lf 900818886352961588) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388489) (lf 101164465455116) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 900799099506311300) (lf 3424567) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1941645) (lf 1117024662070427760) (lf 1941645) (lf 1941645)) (node (lf 1810573) (lf 1080977167783411776) (lf 1810573) (lf 1810573)) (node (lf 1657386792662171752) (lf 101166478721066) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 149534722326536) (lf 3178861) (lf 149534722326536) (lf 149534722326536)) (node (lf 134702591025301) (lf 7895990175650529263644) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 12819152934) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896951) (lf 127558113624156) (lf 7986896951) (lf 7986896951))) (node (node (lf 1261056277933637640) (lf 963859940924637212) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 138001260109995) (lf 102258876825640) (lf 138001260109995) (lf 138001260109995)) (node (lf 942115) (lf 7231754255613330292744) (lf 942115) (lf 942115)) (node (lf 68727329235005) (lf 8707755023276515573828) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7158066364012550996100) (lf 3260685) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 113254932701248) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 8855401024664405458996) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 6936804511016068513804) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3195205) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1116971880478474256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1695945) (lf 9150512912042392404040) (lf 1695945) (lf 1695945)) (node (lf 7852679219) (lf 129754318340146) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 3309941) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 8855274910680699322396) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 14966931530) (lf 1794139) (lf 1794139)) (node (lf 70926621122649) (lf 828755795830571050) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14698111123) (lf 13086752808) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311925) (lf 981894675969933352) (lf 68723839311925) (lf 68723839311925)) (node (lf 8929278100447367282850) (lf 111059801817096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104664527069) (lf 1044956066809086040) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 1006706695) (lf 1006706695)) (node (lf 1035923583015338118) (lf 138549404860480) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 1135007169977516086) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639378441600868452) (lf 103364025614356) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10537246859) (lf 3260747) (lf 10537246859) (lf 10537246859)) (node (lf 133602945179827) (lf 927820693310537744) (lf 133602945179827) (lf 133602945179827)) (node (lf 16309215443) (lf 9150666042126304673878) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 12617187388) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 3441023) (lf 10537312403) (lf 10537312403)) (node (lf 4362543159) (lf 8043708243428550230044) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029675162) (lf 1004410480989077554) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956185273) (lf 891813887195267128) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86322065875085) (lf 900815593925050414) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 1117024657037197352) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 8560117987306438590472) (lf 7047274567) (lf 7047274567)) (lf 14093889000144529899582))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 1117005968225271886) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893197963) (lf 8855337977568157040698) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 1044916484390453268) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154239495) (lf 3539291) (lf 3154239495) (lf 3154239495)) (node (lf 64324987412501) (lf 9150666003643397701648) (lf 64324987412501) (lf 64324987412501)) (node (lf 120960373522580) (lf 14966423564) (lf 120960373522580) (lf 120960373522580)) (node (lf 139104933028069) (lf 120959567364166) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159251) (lf 107212047908880) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475188) (lf 963865983540641832) (lf 136351858475188) (lf 136351858475188)) (node (lf 1810589) (lf 122609103208522) (lf 1810589) (lf 1810589)) (node (lf 16980599019) (lf 7453376421863937851452) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939732) (lf 963869287243235380) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 7600959373956556062766) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 8707773004689676255240) (lf 1908841) (lf 1908841)) (lf 9445859000902036996286)))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 1138821) (lf 1138821)) (node (lf 1564823) (lf 963877535123947578) (lf 1564823) (lf 1564823)) (node (lf 118211393167559) (lf 1080962874132135988) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621465828) (lf 111060070252556) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1138699) (lf 3391803) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 6641530507245635469328) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 1080981565829988416) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 111062083518506) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187981) (lf 3342701) (lf 1187981) (lf 1187981)) (node (lf 1098979476296319124) (lf 7379508363183486566428) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108007568553951382) (lf 12819251250) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130803) (lf 134155988795496) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378251) (lf 1080953531236483100) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 1080966172666970152) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 8559919828922833928200) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658288700) (lf 1062957271447437380) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630585349) (lf 3408145) (lf 4630585349) (lf 4630585349)) (node (lf 25841275035655) (lf 119852807749667) (lf 25841275035655) (lf 25841275035655)) (node (lf 57730333745223) (lf 9150566944242804670516) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846250187) (lf 882782498684698636) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107552912) (lf 810727102059282448) (lf 16107552912) (lf 16107552912)) (node (lf 1974473) (lf 9150548940839411433544) (lf 1974473) (lf 1974473)) (node (lf 8255332403) (lf 108863999754296) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 927827290380304412) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 1826904) (lf 50033349713947) (lf 50033349713947)) (node (lf 66527500640313) (lf 9003074050948594499626) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8043618171440365453450) (lf 113262784528424) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399665309) (lf 963883575726948392) (lf 103916399665309) (lf 103916399665309)) (node (lf 7852630117) (lf 127552476479496) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345131196) (lf 8707908158857985982556) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764917767) (lf 3473695) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999399) (lf 963880284506996808) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012101) (lf 9150485880549023481910) (lf 15638012101) (lf 15638012101)) (node (lf 16980484331) (lf 115458653700116) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537279629) (lf 3457359) (lf 10537279629) (lf 10537279629)) (node (lf 133603213598867) (lf 1116971880478670864) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056095482002) (lf 14965997631) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867061) (lf 134153036005436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147990677) (lf 98966985793588) (lf 12147990677) (lf 12147990677)) (node (lf 35737953542185) (lf 9150548916650155622428) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369947) (lf 1044940129259290680) (lf 8389369947) (lf 8389369947)) (node (lf 1121531563521933496) (lf 990893079266000952) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121508719730843) (lf 981880387217866798) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564847) (lf 7379508373079091216430) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 8117414143935113560072) (lf 7986798631) (lf 7986798631)) (lf 2105567))) (node (node (node (lf 2751537159) (lf 3359023) (lf 2751537159) (lf 2751537159)) (node (lf 12550758539) (lf 981902379597906006) (lf 12550758539) (lf 12550758539)) (node (lf 129207314768011) (lf 9150548933142830039098) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194347) (lf 101166210285606) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3408225) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299797) (lf 819740897712603164) (lf 64325524299797) (lf 64325524299797)) (node (lf 134155184144532) (lf 14966489108) (lf 134155184144532) (lf 134155184144532)) (node (lf 136905641205941) (lf 115462277578826) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429905047) (lf 981874338628845584) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 98960341893160) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 1004423677276291154) (lf 1827031) (lf 1827031)) (node (lf 16846315707) (lf 909830484728037436) (lf 16846315707) (lf 16846315707))) (node (node (lf 221207) (lf 1135006073083625524) (lf 221207) (lf 221207)) (node (lf 1459221259681833026) (lf 9150485876150976970798) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 62129454227497) (lf 1098953083654438920) (lf 62129454227497) (lf 62129454227497)) (lf 1056893)))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 1138823) (lf 1138823)) (node (lf 8191210140627507527822) (lf 1116999922454822970) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 8043681235024925491252) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621449416) (lf 127552744914956) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5033271307) (lf 3375425) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 7895909104260166680592) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1504262753983479822) (lf 1117012562409111616) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1974509) (lf 101167015591986) (lf 1974509) (lf 1974509))) (node (node (lf 3422724115) (lf 3457393) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 8855247889082935050268) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901719) (lf 14966784056) (lf 8120901719) (lf 8120901719)) (node (lf 16577880279) (lf 6936804525309719674918) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107127827) (lf 1135014318951071772) (lf 6107127827) (lf 6107127827)) (node (lf 1548349) (lf 113254932676648) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 8707529810309797806088) (lf 1990887) (lf 1990887)) (node (lf 139105067245789) (lf 909835982286176326) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 9463472261) (lf 3522833) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 131948912050211) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 9298276004821570879540) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 8560181039900245147660) (lf 1941613) (lf 1941613))) (node (node (lf 9887580933094851559428) (lf 3260743) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 32439284424723) (lf 9150395787665754980368) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728595) (lf 9298140907827865796680) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 120958627840056) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946329107) (lf 3219847) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 1116978477548437532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 15571083368) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445145505848) (lf 7748479288848530505784) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 33537050976269) (lf 131954482479144) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 1135020364117164072) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 7453250292487068925960) (lf 16443580645) (lf 16443580645)) (lf 9445872510601273245884))) (node (node (node (lf 10134560903) (lf 3211559) (lf 10134560903) (lf 10134560903)) (node (lf 1333122668064743462) (lf 1117002671837872200) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 1974509) (lf 129752305074196) (lf 1974509) (lf 1974509))) (node (node (lf 10537246853) (lf 3227987) (lf 10537246853) (lf 10537246853)) (node (lf 8929061900174174208146) (lf 8855337954478412857360) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443400389) (lf 860288693024784392) (lf 16443400389) (lf 16443400389)) (node (lf 13724918087124272316468) (lf 13154058308) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 188435) (lf 734172510832263184) (lf 188435) (lf 188435)) (node (lf 8120639541) (lf 9298239962830412316700) (lf 8120639541) (lf 8120639541)) (node (lf 1567320846287716380) (lf 107758045659199) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8389615731) (lf 9003002001051137835064) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506840682637) (lf 1135002774548742190) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441222253865320508) (lf 837765192497971246) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15638257863) (lf 882780299661443080) (lf 15638257863) (lf 15638257863)) (lf 2056415))) (node (node (node (lf 40134925950981) (lf 3227955) (lf 40134925950981) (lf 40134925950981)) (node (lf 129204361715851) (lf 1135024764781297750) (lf 129204361715851) (lf 129204361715851)) (node (lf 1941707) (lf 927851479636181056) (lf 1941707) (lf 1941707)) (node (lf 16040943791) (lf 111061815083046) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 3514795) (lf 13892968591) (lf 13892968591)) (node (lf 103916265447603) (lf 927827290380107804) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106587159) (lf 1004410478975811604) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443547829) (lf 129755928952906) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972877321) (lf 89620666974236) (lf 5972877321) (lf 5972877321)) (node (lf 67623924949035) (lf 1080962874132037672) (lf 67623924949035) (lf 67623924949035)) (node (lf 193522637176920) (lf 122610311200856) (lf 193522637176920) (lf 193522637176920)) (node (lf 9298289549712696230074) (lf 9002956967253887303740) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 516111) (lf 107214598045750) (lf 516111) (lf 516111)) (node (lf 1459221259480481796) (lf 819754092523339828) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129453998121) (lf 8707908112678497615880) (lf 62129453998121) (lf 62129453998121)) (lf 8658034753))))) (node (node (node (node (node (lf 155653) (lf 17249050865) (lf 155653) (lf 155653)) (node (lf 1564833) (lf 1135007172595253302) (lf 1564833) (lf 1564833)) (node (lf 1613957) (lf 7379535397975390371892) (lf 1613957) (lf 1613957)) (node (lf 132506789404873) (lf 666609716570521612) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 79791760605864921497911300) (lf 3424565) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906349227) (lf 1135026963804553306) (lf 15906349227) (lf 15906349227)) (node (lf 1941701) (lf 1135017065582231616) (lf 1941701) (lf 1941701)) (node (lf 1974385) (lf 129753513033766) (lf 1974385) (lf 1974385))) (node (node (lf 1224988445433233416) (lf 3309923) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702322573461) (lf 1134992876326158364) (lf 134702322573461) (lf 134702322573461)) (node (lf 12617969311018801217558) (lf 1004423673115541524) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8121147479) (lf 15570108504) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261038683465875464) (lf 89620667170844) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 138001394393267) (lf 900819985864507432) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 76974940848136) (lf 876647) (lf 876647)) (node (lf 70926889492573) (lf 8560280145480326545468) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1335435) (lf 3178765) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 109964249595968) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 8043708256622689763380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255266891) (lf 6789167508031340363788) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 11745419407) (lf 79169132494864) (lf 11745419407) (lf 11745419407)) (node (lf 13893165199) (lf 7896134315027861192776) (lf 13893165199) (lf 13893165199)) (node (lf 1990771) (lf 11946098738) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 3195253) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 837755296893321244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729161) (lf 13289119814) (lf 729161) (lf 729161)) (node (lf 9150697582724241866934) (lf 1098969576328855590) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 4295295011) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 138546787123240) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 103363220307976) (lf 1990851) (lf 1990851)) (node (lf 141304224653533) (lf 9003002008747719229510) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298439) (lf 136350381572160) (lf 127005875298439) (lf 127005875298439)) (node (lf 12101532535098123517960) (lf 981884780365217846) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1639371844329750628) (lf 93468420816916) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1206980094371930116) (lf 3162443) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 92487031319406406267060242) (lf 7379535378184181071888) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12470512451469747699730) (lf 9150548944137946316878) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315699) (lf 108864268189756) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004465157) (lf 3539325) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772813353) (lf 8855337961075482624028) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407790235) (lf 16376389748) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283625) (lf 7305793459875714990136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10478164998020038606868) (lf 837765199141748782) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1135011022429913244) (lf 1080983764853276712) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1892455) (lf 7305739390291907379208) (lf 1892455) (lf 1892455)) (lf 1007727))) (node (node (node (lf 11208417415) (lf 3506473) (lf 11208417415) (lf 11208417415)) (node (lf 10994520702000933650442) (lf 1080977167783411747) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175328519691862294538) (lf 1116994970222854202) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 846758099712180244) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 3359067) (lf 1140973575) (lf 1140973575)) (node (lf 64325255864371) (lf 9150548910053085855760) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443482261) (lf 1004418174752014344) (lf 16443482261) (lf 16443482261)) (node (lf 16980549875) (lf 111063962566726) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838659603) (lf 79169132453904) (lf 5838659603) (lf 5838659603)) (node (lf 136901614297269) (lf 95661806960680) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853149) (lf 1004418178912763974) (lf 14832853149) (lf 14832853149)) (node (lf 8255266907) (lf 7748515319844572790844) (lf 8255266907) (lf 8255266907))) (node (node (lf 121508719730829) (lf 98960543318068) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 1080959575597252654) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 8117459179931387346952) (lf 16577781927) (lf 16577781927)) (lf 1958111)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 1564827) (lf 900827140340645946) (lf 1564827) (lf 1564827)) (node (lf 47834057990151) (lf 927840484519837748) (lf 47834057990151) (lf 47834057990151)) (node (lf 136904835899593) (lf 103363488743436) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 109960357789828) (lf 3506487) (lf 109960357789828) (lf 109960357789828)) (node (lf 15906349197) (lf 1135039058432458864) (lf 15906349197) (lf 15906349197)) (node (lf 1941645) (lf 1117005965339246656) (lf 1941645) (lf 1941645)) (node (lf 1657395039200723052) (lf 103365502009386) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187983) (lf 3244397) (lf 1187983) (lf 1187983)) (node (lf 134702859460757) (lf 9297942725255005323292) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 14966636582) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 129757136912476) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261056277933621256) (lf 963877533110681628) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 138001260109979) (lf 900822184887795752) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 7305541231908302716936) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68726792364093) (lf 909834882774548548) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1089541) (lf 3293453) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 113262784528448) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 9150548929844295155764) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 7453313345080875483148) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3227973) (lf 11476885643) (lf 11476885643)) (node (lf 1433745) (lf 1134986279256391696) (lf 1433745) (lf 1433745)) (node (lf 1974479) (lf 9298086864632337252424) (lf 1974479) (lf 1974479)) (node (lf 7986896979) (lf 134152364916786) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 9150422815860589019164) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 14094426194) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077785) (lf 7453331375972059414570) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550627467) (lf 109962102112296) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 1080973869248479272) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 115457848393736) (lf 7315726437) (lf 7315726437)) (node (lf 139104664527037) (lf 1062970465587003480) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981061849222) (lf 138551552344128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638012103) (lf 7600959378354602573878) (lf 15638012103) (lf 15638012103)) (node (lf 139104396091627) (lf 107762072190996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537246859) (lf 3293515) (lf 10537246859) (lf 10537246859)) (node (lf 133603213615283) (lf 963849490866372624) (lf 133603213615283) (lf 133603213615283)) (node (lf 14430134419) (lf 9298276023513268551766) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867123) (lf 120958896275516) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12147925139) (lf 3506559) (lf 12147925139) (lf 12147925139)) (node (lf 66524816023607) (lf 9298086840443081441308) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 1004423675128807474) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315284712) (lf 8560181064089500958776) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914386186389) (lf 927848737299611694) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 1135039055815114792) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 7231970428395444469768) (lf 7047274535) (lf 7047274535)) (lf 2105595))) (node (node (node (lf 1122313) (lf 3260715) (lf 1122313) (lf 1122313)) (node (lf 12550791339) (lf 1117005970372755534) (lf 12550791339) (lf 12550791339)) (node (lf 15772377291) (lf 9150485882748046737466) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 1062930883168370708) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3277149) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286613) (lf 9298239956233342550032) (lf 33538930286613) (lf 33538930286613)) (node (lf 134155184259220) (lf 1004418175020449804) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980582645) (lf 127556637229126) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 900809545336029200) (lf 14429642899) (lf 14429642899)) (node (lf 136351858475188) (lf 1080959575597105192) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980353181) (lf 1004423676739420234) (lf 16980353181) (lf 16980353181)) (node (lf 16980599003) (lf 891816086218522684) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615939724) (lf 963877534721294388) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 7896107279136445759534) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 990866690986934280) (lf 66528037642343) (lf 66528037642343)) (lf 2105473)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 1826967) (lf 981886984287633466) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 1116991671687970868) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461640) (lf 115458116829196) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739467) (lf 3506491) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 6862891436130552741904) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556295) (lf 1117010363385823296) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194345) (lf 11409227818) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187977) (lf 3285391) (lf 1187977) (lf 1187977)) (node (lf 1098981675319574676) (lf 7600869292068403839004) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108007568553853078) (lf 14966734898) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130791) (lf 134156257230956) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959660571) (lf 1116982328255512604) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 1116994970222805032) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 81372987424776) (lf 1876163) (lf 1876163)) (node (lf 114852675792889672121417788) (lf 1098986069003272260) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3440913) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 119857706909760) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 9298140896832749518900) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250155) (lf 8117450174931155845132) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7379508356586416799760) (lf 1466419) (lf 1466419)) (node (lf 1646737) (lf 9298122893429356281928) (lf 1646737) (lf 1646737)) (node (lf 7718199347) (lf 111063023042616) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 3449251) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 963856087936139292) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696388745191374922) (lf 14765514844) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 113643749955258445950943288) (lf 6936804531906789441586) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286173) (lf 117660831105064) (lf 1286173) (lf 1286173)) (node (lf 139100906021045) (lf 981897974504865832) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315693637) (lf 129751499767816) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513900345000124) (lf 9003056064037875679324) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 981894683016511560) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490495625) (lf 9298059833138968330294) (lf 13490495625) (lf 13490495625)) (node (lf 1941739) (lf 9932832788) (lf 1941739) (lf 1941739))) (node (node (lf 10537279629) (lf 3490127) (lf 10537279629) (lf 10537279629)) (node (lf 6863008549520194945170) (lf 1134986279256588304) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832787653) (lf 1004384089891045384) (lf 14832787653) (lf 14832787653)) (node (lf 68727329300533) (lf 108864805060676) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12147925125) (lf 100066497421366) (lf 12147925125) (lf 12147925125)) (node (lf 4362543157) (lf 9298122869240100470812) (lf 4362543157) (lf 4362543157)) (node (lf 6241869853) (lf 891816085010505788) (lf 6241869853) (lf 6241869853)) (node (lf 1153058410315186360) (lf 1044936275599753272) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88521223348365) (lf 1080959579020197934) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047702584) (lf 9150395804158429397038) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 8560136001704948105224) (lf 6912794663) (lf 6912794663)) (lf 2105535))) (node (node (node (lf 1140924421) (lf 3506479) (lf 1140924421) (lf 1140924421)) (node (lf 15772115115) (lf 1080981569252753494) (lf 15772115115) (lf 15772115115)) (node (lf 8634058124478159274122) (lf 9298122885732774887482) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 103365233573926) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3440993) (lf 13892706443) (lf 13892706443)) (node (lf 11363464596172608782356) (lf 837755296490520604) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1761367) (lf 1004396185324437524) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 13556711498) (lf 16712114357) (lf 16712114357))) (node (node (lf 1543675913) (lf 1080953530431176720) (lf 1543675913) (lf 1543675913)) (node (lf 33539064487979) (lf 900818886352863272) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 1098993765584617535) (lf 1827023) (lf 1827023)) (node (lf 16846250203) (lf 8707773033276978577468) (lf 16846250203) (lf 16846250203))) (node (node (lf 221199) (lf 1135014320561684532) (lf 221199) (lf 221199)) (node (lf 1459205866317692932) (lf 9298059828740921819182) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 57731139051561) (lf 8560280116893024223240) (lf 57731139051561) (lf 57731139051561)) (lf 8658067521)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 1135009371618508858) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 8855337974269622157364) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 129751768203276) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 3408193) (lf 2885804043) (lf 2885804043)) (node (lf 11142328850567594819598) (lf 8043483056850111528976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1504262753983447054) (lf 1135026961187029056) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 17248952553) (lf 103366038880306) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 9150395794262824747036) (lf 30239992635415) (lf 30239992635415)) (node (lf 729175) (lf 12819333180) (lf 729175) (lf 729175)) (node (lf 16577880247) (lf 828753596807315494) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107127819) (lf 95668450738216) (lf 6107127819) (lf 6107127819)) (node (lf 35738222026805) (lf 117653516058664) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 91268592222216) (lf 1892547) (lf 1892547)) (node (lf 139105067245757) (lf 990900775847395398) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10000343173) (lf 3391763) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 131952334995520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 837769590544482358) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930667) (lf 990868890010189836) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887580933094851559428) (lf 3293511) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 63225878470707) (lf 9297969740255699828752) (lf 63225878470707) (lf 63225878470707)) (node (lf 63228026216531) (lf 9150666034429723279432) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 127555697705016) (lf 16443662515) (lf 16443662515))) (node (node (lf 3556941843) (lf 3375485) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651826838) (lf 1134992876326354972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139035) (lf 15838576703) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955257345633878072) (lf 846777890921480248) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51129237020685) (lf 136350381572136) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685058205) (lf 981902372551442472) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 6789203534629336137736) (lf 15638241477) (lf 15638241477)) (lf 1056891))) (node (node (node (lf 11208302727) (lf 3227943) (lf 11208302727) (lf 11208302727)) (node (lf 1333122668064743432) (lf 1135017065582231587) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 58829979639883) (lf 900822184887844922) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 134150351650836) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155205) (lf 3277139) (lf 1155205) (lf 1155205)) (node (lf 8929061901273685835922) (lf 9150485859658302554128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14161584277) (lf 1004410478170505224) (lf 14161584277) (lf 14161584277)) (node (lf 13724936101522781798452) (lf 120959433146436) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 188423) (lf 89619861667856) (lf 188423) (lf 188423)) (node (lf 4362543145) (lf 9298275991627431346204) (lf 4362543145) (lf 4362543145)) (node (lf 1810651) (lf 122608700555332) (lf 1810651) (lf 1810651)) (node (lf 8389615723) (lf 8707908139066776682552) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719763613) (lf 819754099167117364) (lf 121508719763613) (lf 121508719763613)) (node (lf 1441222253865320504) (lf 7379535394676855488558) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15638257831) (lf 8560172030501967134728) (lf 15638257831) (lf 15638257831)) (lf 2056383))) (node (node (node (lf 2751602697) (lf 3277107) (lf 2751602697) (lf 2751602697)) (node (lf 8633913991695749628042) (lf 1135024766928781398) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663117) (lf 963880277192015936) (lf 1663117) (lf 1663117)) (node (lf 16040911055) (lf 115459861659686) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 3539297) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973740181) (lf 963856087935942684) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 1004411578487455764) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040563618513076) (lf 134153975529546) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3825377289) (lf 783715955829489692) (lf 3825377289) (lf 3825377289)) (node (lf 94905178124558541550665754) (lf 1116991671687872552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 23623368796) (lf 129757338239064) (lf 23623368796) (lf 23623368796)) (node (lf 2072701) (lf 990895278289256508) (lf 2072701) (lf 2072701))) (node (node (lf 1288063580033433614) (lf 900819991971561526) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1646789) (lf 7379517383576880857140) (lf 1646789) (lf 1646789)) (node (lf 66527500509225) (lf 9003056017858387312648) (lf 66527500509225) (lf 66527500509225)) (lf 1056881))))) (node (node (node (node (node (lf 286725) (lf 17249018097) (lf 286725) (lf 286725)) (node (lf 1826977) (lf 102265520652346) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 9150422829054728552500) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 91268860657676) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 79174032212100) (lf 3359031) (lf 79174032212100) (lf 79174032212100)) (node (lf 1548429) (lf 1135026965952036954) (lf 1548429) (lf 1548429)) (node (lf 1613965) (lf 963883575726948416) (lf 1613965) (lf 1613965)) (node (lf 70926084186217) (lf 134151559610406) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 149534722342924) (lf 3342691) (lf 149534722342924) (lf 149534722342924)) (node (lf 103916265447573) (lf 783712101364776988) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788950) (lf 1062972117538930708) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147447) (lf 15838576728) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261056275651919880) (lf 107212853215260) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 138001394393259) (lf 1116992771199516712) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 6789032397843495747592) (lf 942187) (lf 942187)) (node (lf 68727329366109) (lf 891820484265033796) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 417827) (lf 113254932676643) (lf 417827) (lf 417827)) (node (lf 8486466154191170060422) (lf 9150512901047276126260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 6936741460621285212172) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 16040452263) (lf 900799095143464976) (lf 16040452263) (lf 16040452263)) (node (lf 16040714383) (lf 8043708267617806041160) (lf 16040714383) (lf 16040714383)) (node (lf 7986913395) (lf 120958225186866) (lf 7986913395) (lf 7986913395))) (node (node (lf 10403094675) (lf 3228021) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 7379535384781250838556) (lf 101717107957927) (lf 101717107957927)) (node (lf 991321) (lf 14966898758) (lf 991321) (lf 991321)) (node (lf 2039929) (lf 8707664936990316838954) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 10939269160) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 927851479636181032) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 107761266884616) (lf 1990819) (lf 1990819)) (node (lf 141304224653501) (lf 8707908146763358076998) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 882786900221427845) (lf 3375389) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 819750800901554310) (lf 136347495456832) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512069) (lf 1080963973643763766) (lf 13490512069) (lf 13490512069)) (node (lf 1639378441600868458) (lf 97866467393556) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731940491) (lf 3195211) (lf 9731940491) (lf 9731940491)) (node (lf 102816619602099) (lf 9297996761853464100880) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470512453668770955282) (lf 9150566962934502342742) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16309182643) (lf 111063291478076) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182836931262867980292) (lf 3359103) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3825655861) (lf 9150485866255372320796) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029675210) (lf 122606687289382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283577) (lf 882806687940509752) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10478164998020038606860) (lf 95668450885678) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 532543) (lf 1117012562409111592) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 828737104132898824) (lf 7449944167) (lf 7449944167)) (lf 974959))) (node (node (node (lf 13355901063) (lf 3162411) (lf 13355901063) (lf 13355901063)) (node (lf 10994736881380318601250) (lf 1080977171206242382) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14698537163) (lf 1135009369000771642) (lf 14698537163) (lf 14698537163)) (node (lf 7584211051) (lf 8117450179329202356244) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154255887) (lf 3391835) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834773) (lf 8855419019271705673744) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443285653) (lf 1004423672310235144) (lf 16443285653) (lf 16443285653)) (node (lf 139104664576181) (lf 115462009143366) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838659591) (lf 89619861864464) (lf 5838659591) (lf 5838659591)) (node (lf 12416630964) (lf 900815587817930792) (lf 12416630964) (lf 12416630964)) (node (lf 139103053766813) (lf 122608834773062) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255135803) (lf 882808886963765308) (lf 8255135803) (lf 8255135803))) (node (node (lf 6936696433977169445004) (lf 107214463828020) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 1116988373153087534) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 8560181037701221892104) (lf 15503777959) (lf 15503777959)) (lf 1958079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 927843788759089210) (lf 1826971) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 963869282075672628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 107761535320076) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 109960827576454) (lf 3522871) (lf 109960827576454) (lf 109960827576454)) (node (lf 129754989936780) (lf 1135043458626453624) (lf 129754989936780) (lf 129754989936780)) (node (lf 15906611397) (lf 1135020364117164096) (lf 15906611397) (lf 15906611397)) (node (lf 1657395039200723048) (lf 107763548586026) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731940489) (lf 3260781) (lf 9731940489) (lf 9731940489)) (node (lf 846777897163571348) (lf 6862999529118679597084) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1108007568553951430) (lf 12819185706) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 134155183489116) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 981874339434151964) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 927843783054671912) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 630578720528236552) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672658419804) (lf 990899676335767620) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 872488965) (lf 3326221) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 117658683621440) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 9298122882434240004148) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 828739303156154380) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3260741) (lf 13624369291) (lf 13624369291)) (node (lf 1974447) (lf 783705504295010320) (lf 1974447) (lf 1974447)) (node (lf 1695889) (lf 8043744296414825070664) (lf 1695889) (lf 1695889)) (node (lf 7986896947) (lf 103366441533496) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 3277175) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 9297996768450533867548) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978131) (lf 14966997074) (lf 67626206978131) (lf 67626206978131)) (node (lf 66528306077753) (lf 8117414162626811232298) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111115) (lf 109964249595944) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810909) (lf 1117002666804314152) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852597349) (lf 9127526408) (lf 7852597349) (lf 7852597349)) (node (lf 139104664395965) (lf 1062977062656868440) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 927851485340483656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 7896107283534492270646) (lf 13490512009) (lf 13490512009)) (node (lf 16175177963) (lf 108861583835156) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155211) (lf 3342667) (lf 1155211) (lf 1155211)) (node (lf 102816619585683) (lf 981863889644290064) (lf 102816619585683) (lf 102816619585683)) (node (lf 16309248211) (lf 9298276037806919712880) (lf 16309248211) (lf 16309248211)) (node (lf 68727329415221) (lf 127555966140476) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516339626117) (lf 3539327) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655849) (lf 8043744272225569259548) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956382669815962) (lf 1099000916571226162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 909828285704781880) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572230805) (lf 963865988708352046) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564859) (lf 1135043453861691432) (lf 1564859) (lf 1564859)) (node (lf 7449927751) (lf 7305757404690416893960) (lf 7449927751) (lf 7449927751)) (lf 2105591))) (node (node (node (lf 1140924423) (lf 3309867) (lf 1140924423) (lf 1140924423)) (node (lf 11745452171) (lf 1135020366734786638) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 9298059835337991585850) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 93469628776486) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956875) (lf 3318163) (lf 9731956875) (lf 9731956875)) (node (lf 64325524332597) (lf 783712100156768284) (lf 64325524332597) (lf 64325524332597)) (node (lf 134154513055892) (lf 122604942458892) (lf 134154513055892) (lf 134154513055892)) (node (lf 139104933028021) (lf 129755660517446) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282159239) (lf 927831143100301328) (lf 12282159239) (lf 12282159239)) (node (lf 16644513974) (lf 819754091852234792) (lf 16644513974) (lf 16644513974)) (node (lf 16980353181) (lf 1099000918181838922) (lf 16980353181) (lf 16980353181)) (node (lf 16980598971) (lf 9002902924058358759484) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414155484147122316) (lf 981883685752750132) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 8043681231726390607918) (lf 1728707) (lf 1728707)) (node (lf 62129454243881) (lf 1044909887320686600) (lf 62129454243881) (lf 62129454243881)) (lf 8658067577)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 1564815) (lf 1080966176089964602) (lf 1564815) (lf 1564815)) (node (lf 118210990497927) (lf 1135006070465888308) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020816129425608) (lf 9395961868) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1812045835) (lf 3522875) (lf 1812045835) (lf 1812045835)) (node (lf 11142112669538808283150) (lf 702640711002193936) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 43435743043599) (lf 1135024762163740736) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974511) (lf 127554758180906) (lf 1974511) (lf 1974511))) (node (node (lf 1319057) (lf 3375473) (lf 1319057) (lf 1319057)) (node (lf 1098981675520925844) (lf 7896017197248293535772) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 9076798001593970114710) (lf 12348547128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 7453250308979743342630) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107144219) (lf 1116999920441557020) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 1135009369000722472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 6936642379230459625480) (lf 1876131) (lf 1876131)) (node (lf 114852675792886373586534460) (lf 8707908145663846449220) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 4630618117) (lf 4630618117)) (node (lf 56628540137479) (lf 119852807774272) (lf 56628540137479) (lf 56628540137479)) (node (lf 57729259986953) (lf 9150666023434607001652) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 8560172032700990390284) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559947) (lf 3211591) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439284441139) (lf 7896017190651223769104) (lf 32439284441139) (lf 32439284441139)) (node (lf 1974417) (lf 8855419050058031251528) (lf 1974417) (lf 1974417)) (node (lf 16577896691) (lf 115461069619256) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 981870486714056732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388745191374874) (lf 14967079004) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 113643749955258445950812216) (lf 7231970454783723536440) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944730714125) (lf 119857706909736) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 1080977167783411752) (lf 12685107357) (lf 12685107357)) (node (lf 7852564549) (lf 134149546344456) (lf 7852564549) (lf 7852564549)) (lf 9445872513899808129212))) (node (node (node (lf 79187223900077411688054791) (lf 3522847) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57728185999369) (lf 1080973872671359048) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638012041) (lf 9150512902146787754038) (lf 15638012041) (lf 15638012041)) (node (lf 16980517101) (lf 120956211920916) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187981) (lf 3539279) (lf 1187981) (lf 1187981)) (node (lf 8929061901273753084066) (lf 7896107262643771342864) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443482323) (lf 12818907144) (lf 16443482323) (lf 16443482323)) (node (lf 13724936103172250681444) (lf 111063828348996) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 810733704834072708) (lf 102265520676922) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023605) (lf 9150566931048665137180) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605853) (lf 1004411581708681284) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410180968632) (lf 1062950674377670712) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 103914654638229) (lf 1116988376039227438) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705601592) (lf 819750793988456494) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040927463) (lf 9002857859474782650376) (lf 16040927463) (lf 16040927463)) (lf 2056439))) (node (node (node (lf 22541129293829) (lf 3522863) (lf 22541129293829) (lf 22541129293829)) (node (lf 15771984011) (lf 1117010366271782998) (lf 15771984011) (lf 15771984011)) (node (lf 1663173) (lf 9298239979323086733370) (lf 1663173) (lf 1663173)) (node (lf 16175194287) (lf 107763280150566) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 3473761) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 85766202261532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 1004400583371014164) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 120959835799626) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825393685) (lf 1116982327450206224) (lf 3825393685) (lf 3825393685)) (node (lf 67624059232299) (lf 963869282075574312) (lf 67624059232299) (lf 67624059232299)) (node (lf 193522637176920) (lf 1098993770618060882) (lf 193522637176920) (lf 193522637176920)) (node (lf 16846250171) (lf 9002920938456868274236) (lf 16846250171) (lf 16846250171))) (node (node (lf 188431) (lf 837769597188259894) (lf 188431) (lf 188431)) (node (lf 11953940559313576148996) (lf 9298086850338686091310) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 8707854069482969071624) (lf 66528037642313) (lf 66528037642313)) (lf 8658034801)))) (node (node (node (node (lf 1335431) (lf 3490055) (lf 1335431) (lf 1335431)) (node (lf 10805805200) (lf 109955995140131) (lf 10805805200) (lf 10805805200)) (node (lf 127008023044231) (lf 9150485879449511854132) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742795) (lf 134149814779916) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885902347) (lf 3440961) (lf 2885902347) (lf 2885902347)) (node (lf 11745452199) (lf 9150287701274697891856) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1117024657037197376) (lf 13893198023) (lf 13893198023)) (node (lf 17248952553) (lf 107764085456946) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570256915) (lf 3506545) (lf 5570256915) (lf 5570256915)) (node (lf 65424633258023) (lf 9297969746852769595420) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401673) (lf 14966816828) (lf 5973401673) (lf 5973401673)) (node (lf 16577781975) (lf 7453331373773036159014) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 98959536488483) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 119852807749672) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 93467615510536) (lf 1892515) (lf 1892515)) (node (lf 139105067049149) (lf 1044943972181147718) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13221568645) (lf 3293461) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 131948912074816) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 7379535399074901999670) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930661) (lf 1044912086343942156) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1206973497100812292) (lf 3342663) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 63225878437907) (lf 819734301314039824) (lf 63225878437907) (lf 63225878437907)) (node (lf 50033618214931) (lf 9298239987019668127816) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 129754720993336) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 3391869) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 7600959364060951412764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 15839256684) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554793) (lf 8117414170323392626744) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569877) (lf 138549404860456) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091061) (lf 1080981565829988392) (lf 16980091061) (lf 16980091061)) (node (lf 16443613413) (lf 801715506368626696) (lf 16443613413) (lf 16443613413)) (lf 1056887))) (node (node (node (lf 13355786375) (lf 3309863) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 1135017068199903304) (lf 1400875) (lf 1400875)) (node (lf 50033081278475) (lf 927843783054721082) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484325) (lf 8707628896098669903892) (lf 16980484325) (lf 16980484325))) (node (node (lf 1286285) (lf 3293523) (lf 1286285) (lf 1286285)) (node (lf 1482805) (lf 9298059812248247402512) (lf 1482805) (lf 1482805)) (node (lf 16443400341) (lf 891817738707189768) (lf 16443400341) (lf 16443400341)) (node (lf 13724936103172250566708) (lf 127556503011396) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 450583) (lf 810737552788455440) (lf 450583) (lf 450583)) (node (lf 66524816023593) (lf 810743593928343592) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353243) (lf 1004423676336767044) (lf 16980353243) (lf 16980353243)) (node (lf 8389615707) (lf 9003074058645175894072) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386137229) (lf 837768497676632116) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 900815587818078254) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 8707745983091911983112) (lf 16040911047) (lf 16040911047)) (lf 2023663))) (node (node (node (lf 4899086345) (lf 3309875) (lf 4899086345) (lf 4899086345)) (node (lf 1548459) (lf 1080983768276009050) (lf 1548459) (lf 1548459)) (node (lf 15906611403) (lf 981894675969933376) (lf 15906611403) (lf 15906611403)) (node (lf 16040911023) (lf 11140792358) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 3162467) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 981870486713860124) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106488855) (lf 1004413777510744084) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 14093582418) (lf 2023543) (lf 2023543))) (node (node (lf 5972860937) (lf 810737553593761820) (lf 5972860937) (lf 5972860937)) (node (lf 94905178124558541550600218) (lf 1135006070465789992) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 23623368792) (lf 134155384815704) (lf 23623368792) (lf 23623368792)) (node (lf 68727732084829) (lf 1044938474623008828) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1319067) (lf 981884785264377910) (lf 1319067) (lf 1319067)) (node (lf 15369576645) (lf 8855256909476329340980) (lf 15369576645) (lf 15369576645)) (node (lf 108807751488355205487820872) (lf 81373255860236) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 8657969217))))) (node (node (node (node (node (lf 90119) (lf 141304157634800) (lf 90119) (lf 90119)) (node (lf 1269911) (lf 107214866481210) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 9297996781644673400884) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803301) (lf 97865930522636) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 900799099506311300) (lf 3408183) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1941693) (lf 1117024659922944112) (lf 1941693) (lf 1941693)) (node (lf 1941725) (lf 981897974504865856) (lf 1941725) (lf 1941725)) (node (lf 13577380161132323242088) (lf 97867943788586) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 149534722342920) (lf 3211625) (lf 149534722342920) (lf 149534722342920)) (node (lf 134702859493557) (lf 7600842270470639566876) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104419557713690646) (lf 1099000914557960212) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986896983) (lf 16375513176) (lf 7986896983) (lf 7986896983))) (node (node (lf 1261056277933637652) (lf 927831143905607708) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 102816351084699) (lf 1135007169977434152) (lf 102816351084699) (lf 102816351084699)) (node (lf 876579) (lf 6936606350433440595976) (lf 876579) (lf 876579)) (node (lf 68727329366077) (lf 8560181070686570725444) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 113260637044800) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 9298086853637220974644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 6936777489418304241676) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3178821) (lf 11476787339) (lf 11476787339)) (node (lf 16040452239) (lf 963849490866176016) (lf 16040452239) (lf 16040452239)) (node (lf 8781650092016033906830) (lf 8855365006862502707272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 127555295051826) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 3277173) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 7600896313666168111132) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901705) (lf 13557555274) (lf 8120901705) (lf 8120901705)) (node (lf 66528440295513) (lf 7453313361573549899818) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12550627475) (lf 4496818216) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977629) (lf 963880277192015912) (lf 35738221977629) (lf 35738221977629)) (node (lf 1597603) (lf 108860778528776) (lf 1597603) (lf 1597603)) (node (lf 141304224522429) (lf 1044946171204403274) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1105927) (lf 3391773) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652258) (lf 136352529055808) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128106595147973) (lf 1116992771199598646) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639378441399517284) (lf 101165002326036) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731940491) (lf 3244363) (lf 9731940491) (lf 9731940491)) (node (lf 100617462112403) (lf 900799095143661584) (lf 100617462112403) (lf 100617462112403)) (node (lf 14698602707) (lf 9298140915524447191126) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056519836713138) (lf 115461338054716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558569) (lf 9298059818845317169180) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 1099000916034355242) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641238713) (lf 8560172056890246201400) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478164998020038557708) (lf 107214061174830) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 516155) (lf 1135026961187029032) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 8117396129536604045320) (lf 7986815079) (lf 7986815079)) (lf 909375))) (node (node (node (lf 13356032135) (lf 3195179) (lf 13356032135) (lf 13356032135)) (node (lf 10994736874783047434250) (lf 1080977167783411779) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15772278987) (lf 7600959380553625829434) (lf 15772278987) (lf 15772278987)) (node (lf 7584211047) (lf 8707773011286746021908) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 3490139) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299827) (lf 9298140877041540218896) (lf 64325524299827) (lf 64325524299827)) (node (lf 134155184259268) (lf 12818939916) (lf 134155184259268) (lf 134155184259268)) (node (lf 16443662517) (lf 13288276038) (lf 16443662517) (lf 16443662517))) (node (node (lf 5838921751) (lf 79169334018064) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475188) (lf 927837185984806952) (lf 136351858475188) (lf 136351858475188)) (node (lf 2072797) (lf 1004423676470984774) (lf 2072797) (lf 2072797)) (node (lf 16980599027) (lf 8560172059089269456956) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117288054694580748428) (lf 900827139937992756) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 1135002771931004974) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 8707754990291166740488) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1827007)))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 1106053) (lf 1106053)) (node (lf 1237135) (lf 963872585778118714) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 981883680853590068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 108861046964236) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 109960827576452) (lf 3359035) (lf 109960827576452) (lf 109960827576452)) (node (lf 1433647) (lf 702640709391581200) (lf 1433647) (lf 1433647)) (node (lf 1062970471896088716) (lf 981902372551442496) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1657395039200706664) (lf 108863060230186) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731940489) (lf 3309933) (lf 9731940489) (lf 9731940489)) (node (lf 1098981675520925874) (lf 810733699129049116) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 999917328870719638) (lf 14966669354) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113038991888536552793096246) (lf 129757942218856) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1946378259) (lf 981891931620196380) (lf 1946378259) (lf 1946378259)) (node (lf 7010609527555859234970) (lf 963872580610506792) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 8117197971152999383048) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658419772) (lf 1044942872669519940) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409359877) (lf 3375377) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 117660831105088) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 8855419039062914973748) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 7231970430594467725324) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3293509) (lf 13624500363) (lf 13624500363)) (node (lf 1974417) (lf 6862999522521609830416) (lf 1974417) (lf 1974417)) (node (lf 13893181585) (lf 8855401035659521736776) (lf 13893181585) (lf 13893181585)) (node (lf 8255332435) (lf 107764488110136) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013756563) (lf 3375481) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 900805692213428252) (lf 135802102669463) (lf 135802102669463)) (node (lf 67626206978123) (lf 1564760) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528305946681) (lf 882798991359115306) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698373275) (lf 113260637044776) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 1135017065582231592) (lf 12685107381) (lf 12685107381)) (node (lf 7047258181) (lf 120955406614536) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513900345131228) (lf 1099005860212703320) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174537) (lf 963880282359513160) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 8855337975369133785142) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980484331) (lf 111060607123476) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940485) (lf 3359055) (lf 9731940485) (lf 9731940485)) (node (lf 133603213631667) (lf 1080943082922835984) (lf 133603213631667) (lf 133603213631667)) (node (lf 14698569875) (lf 1826879) (lf 14698569875) (lf 14698569875)) (node (lf 68727597867109) (lf 129754989428796) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537312389) (lf 95668450910254) (lf 10537312389) (lf 10537312389)) (node (lf 8120639543) (lf 8855401011470265925660) (lf 8120639543) (lf 8120639543)) (node (lf 1810525) (lf 101160975851576) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284664) (lf 945857082723811384) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230797) (lf 963877534318641198) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564855) (lf 810743594733699118) (lf 1564855) (lf 1564855)) (node (lf 7986798663) (lf 846751502642413576) (lf 7986798663) (lf 7986798663)) (lf 2105583))) (node (node (node (lf 22541129293831) (lf 3326251) (lf 22541129293831) (lf 22541129293831)) (node (lf 15772016811) (lf 981902377450422358) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 9298086856935755857978) (lf 15772246155) (lf 15772246155)) (node (lf 7449731119) (lf 97867675353126) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 3375457) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864341) (lf 810733698323644444) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269451923604) (lf 12819005460) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712114405) (lf 134153707094086) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642887) (lf 963859940119330832) (lf 14429642887) (lf 14429642887)) (node (lf 16644513972) (lf 837768490630152232) (lf 16644513972) (lf 16644513972)) (node (lf 1827035) (lf 122609640079442) (lf 1827035) (lf 1827035)) (node (lf 16846315739) (lf 7748542341442337062972) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615890572) (lf 981891933230809140) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 8855337970971087274030) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 1062924286098604040) (lf 66528037642341) (lf 66528037642341)) (lf 8658067569)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 1826959) (lf 1116994973108994106) (lf 1826959) (lf 1826959)) (node (lf 127007083520135) (lf 7896107282434980642868) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117024664621465800) (lf 120955675049996) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 2885787659) (lf 3350935) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852390) (lf 7379400270195359711248) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1504262753983479878) (lf 1080983764853276736) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16175177961) (lf 134151828045866) (lf 16175177961) (lf 16175177961))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 8043591149838238384156) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 12819300408) (lf 5973401673) (lf 5973401673)) (node (lf 16712130743) (lf 8117333095634495160358) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644179) (lf 1134996726765027356) (lf 3959644179) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 109955995140136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 8117233999950018412552) (lf 1925351) (lf 1925351)) (node (lf 139105067245805) (lf 9003056050843736145988) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630683653) (lf 3490065) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 119859854393408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 9298239976024551850036) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444023324234301610) (lf 891789697939456012) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15944059559941) (lf 3227975) (lf 15944059559941) (lf 15944059559941)) (node (lf 32439150206995) (lf 8043591143241168617488) (lf 32439150206995) (lf 32439150206995)) (node (lf 131955221397648) (lf 9150566955237920948296) (lf 131955221397648) (lf 131955221397648)) (node (lf 16846332147) (lf 12348751928) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1080949679992602652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696388745191309338) (lf 15570821224) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 113643491687329514818043960) (lf 7305757431078695960632) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537051025421) (lf 131952334995496) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091067) (lf 1117005965339246632) (lf 16980091067) (lf 16980091067)) (node (lf 15906709733) (lf 747672310840082440) (lf 15906709733) (lf 15906709733)) (lf 9335178535360133824700))) (node (node (node (lf 9597689991) (lf 3162407) (lf 9597689991) (lf 9597689991)) (node (lf 1333096278779019272) (lf 1117002669690388552) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1044945627757707400) (lf 9150548930943806783542) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980517101) (lf 127553281785876) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537246853) (lf 3162451) (lf 10537246853) (lf 10537246853)) (node (lf 8929043885775664726162) (lf 8043681215233716191248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832787605) (lf 14966390792) (lf 14832787605) (lf 14832787605)) (node (lf 13724936103172250681396) (lf 115461874925636) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1237015) (lf 10939293760) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 9150666010240467468316) (lf 3825639465) (lf 3825639465)) (node (lf 8389369885) (lf 1004418178778546244) (lf 8389369885) (lf 8389369885)) (node (lf 2056315) (lf 8707854095871248138296) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682645) (lf 1116999921649516590) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601592) (lf 9150404811357684154414) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577798375) (lf 7305793433487435923464) (lf 16577798375) (lf 16577798375)) (lf 2056431))) (node (node (node (lf 2751537157) (lf 3162419) (lf 2751537157) (lf 2751537157)) (node (lf 129205167055019) (lf 1117010368419266646) (lf 129205167055019) (lf 129205167055019)) (node (lf 1810635) (lf 9298276008120105762874) (lf 1810635) (lf 1810635)) (node (lf 16040943823) (lf 108862791794726) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 3490145) (lf 13892706439) (lf 13892706439)) (node (lf 11363716799950966136852) (lf 900805692213231644) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 65426915254355) (lf 1004406080929234964) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980549813) (lf 127556905664586) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972877333) (lf 1134996725959720976) (lf 5972877333) (lf 5972877333)) (node (lf 32439015923739) (lf 981883680853491752) (lf 32439015923739) (lf 32439015923739)) (node (lf 23623073880) (lf 1099000918718709842) (lf 23623073880) (lf 23623073880)) (node (lf 16846119099) (lf 8707809062073997606972) (lf 16846119099) (lf 16846119099))) (node (node (lf 516119) (lf 100066497396790) (lf 516119) (lf 516119)) (node (lf 11953940559313576148996) (lf 9150548926545760272430) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642281) (lf 9003001974662858768392) (lf 66528037642281) (lf 66528037642281)) (lf 1056889)))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 109962102112320) (lf 1335331) (lf 1335331)) (node (lf 8486466157489772093634) (lf 9298059832039456702516) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 6936723446222775697420) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3473729) (lf 5033517067) (lf 5033517067)) (node (lf 11745452175) (lf 9297861653864642740240) (lf 11745452175) (lf 11745452175)) (node (lf 16040714443) (lf 1135039055815114816) (lf 16040714443) (lf 16040714443)) (node (lf 1974505) (lf 108863597101106) (lf 1974505) (lf 1974505))) (node (node (lf 5570453523) (lf 3539313) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 819740898383806492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901719) (lf 13154902084) (lf 8120901719) (lf 8120901719)) (node (lf 16577781943) (lf 7748515307749944885286) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 98960543219752) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 131948912050216) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 97865662087176) (lf 1990891) (lf 1990891)) (node (lf 141304224719085) (lf 1062958370959065158) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3326229) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 131954482479168) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101460469257547055112) (lf 900819985864589366) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13429788193594314408036) (lf 1062926485121859596) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206980094371930122) (lf 3424585) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 92487031301390908245950482) (lf 9150404794865009737744) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 63227757748243) (lf 9298276015816687157320) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880243) (lf 134152767569976) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946329093) (lf 3416479) (lf 1946329093) (lf 1946329093)) (node (lf 1515577) (lf 7896107269240841109532) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 15839518828) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554745) (lf 8707709980683172020280) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51131384569869) (lf 810743601377476654) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905971869) (lf 1117010363385823272) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443547845) (lf 6936804508817045258248) (lf 16443547845) (lf 16443547845)) (lf 1056879))) (node (node (node (lf 11208351879) (lf 3326247) (lf 11208351879) (lf 11208351879)) (node (lf 32438747488267) (lf 963883580894396494) (lf 32438747488267) (lf 32438747488267)) (node (lf 12175256455500754599946) (lf 981886979388473402) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941733) (lf 6936804515414115024916) (lf 1941733) (lf 1941733))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 33538930286643) (lf 9150512881256066826256) (lf 33538930286643) (lf 33538930286643)) (node (lf 16443482309) (lf 1004411577682149384) (lf 16443482309) (lf 16443482309)) (node (lf 139104933028083) (lf 129755526299716) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 712727) (lf 819744752043212816) (lf 712727) (lf 712727)) (node (lf 8120705081) (lf 819750793317302312) (lf 8120705081) (lf 8120705081)) (node (lf 14832853149) (lf 1099000917779185732) (lf 14832853149) (lf 14832853149)) (node (lf 8389615675) (lf 7305793462074738245692) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 98960341893155) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 927837185984954414) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 9002893888271801679880) (lf 16040911015) (lf 16040911015)) (lf 2023647))) (node (node (node (lf 40134926016521) (lf 3326259) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400973) (lf 1117012562409111587) (lf 1400973) (lf 1400973)) (node (lf 15906463885) (lf 1080973869248479296) (lf 15906463885) (lf 15906463885)) (node (lf 16040714415) (lf 120957419880486) (lf 16040714415) (lf 16040714415))) (node (node (lf 9346855575561) (lf 3228003) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996995733) (lf 1080949679992406044) (lf 103915996995733) (lf 103915996995733)) (node (lf 65426915254295) (lf 1004418175557320724) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121147507) (lf 134154512400466) (lf 8121147507) (lf 8121147507))) (node (node (lf 5973155861) (lf 819744752848519196) (lf 5973155861) (lf 5973155861)) (node (lf 103916399648939) (lf 837769590141796392) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 1099008066416705644) (lf 876645) (lf 876645)) (node (lf 68727732019293) (lf 1062952873400926268) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319063) (lf 1080963977066709046) (lf 1319063) (lf 1319063)) (node (lf 13490495621) (lf 9150404814656219037748) (lf 13490495621) (lf 13490495621)) (node (lf 108807751456828358694338600) (lf 6789068428839538032652) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 1056833))))))
set_option maxRecDepth 524288 in
private def p34302 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c4287454d8ade15322a4c56f0a91151e2b785468a9715bc2a545a787d2432200fc5a7003d40462b8901083df08ac0f7501d879e4072324c2270c9143a601d909f02a9439e2dc86faa1cb061c871c8f3108324cc42050e18e12092c2ed8456909f213c0fd50df806e0fda86ec14510b60fda86dc5b90c22166437d4877857e21dc49b89210db1436644e825710c324cc4304889926622227fdcffb057d435e135838ea1ab068c0f250d38db20fdc868c8af1251433e41e8928a19b178c2ed874ca197016c0338456a193019c2f2842681e303d4078802887ef0f7c1fb50c78ffe15e2862d0c506b60d245c150c5987e0d345cb50c3873a43060c981c2a17f16dc30a50bd91f6070c425c8a5109542ee3b68390a173176c30a46718ce619c42d44d9791e624c649989309b1f0d841af834f1701361e6c38d8f037a06fc6c04d8f9b2e06e46c74d958bb618426c3cd951b0e06ec6e850b780b642d601d8084a1671f343ea87aea1630fb41f384eca15f200c32b87b0a15b15c438e84130a2542ae03d8adaa153115c24e8426a14f1ffc2bc903f07b142961f586350b51007e2cd801f04950e4e1e68392a147187c04b858b04ce2414437c89710dd2e16851835b06922e12851cba1069a311a850c017003e021284fc01b0109427602d824aa137178c2ef87e8a13309ac1c842bf844a0afa84bc76d0725425630f8223205540de4019036936326c41ad8a2aa127089c2ed8246a123039414d45d18ba21ab418e858b0472206c4824395879a0e52847c3cd0eda0e52846c1a303d5422e3f686d10f2142268408f8ea10f16bc2ff42638446025c13150858cfa19e42d44f8f8446025c1344e039c063e3c21a8f849f833f0422b4e03887610bc7ce4dff9c0606040be8dfe9c0738b40bd8e02a10710ec2d783f6893f127c23950819fe6208a5ffcfc321022fe41af8bfea1030d241a78c12a0ff1f5483ec7cb0ea541ee3f787909fd30f8c3128fe920e941e601a83f8a0ef0f3435b86bb072141d6111809f04d10fe62d983f8901716cc30f83df0446025c01a880a915f23b4457483d91da20f27e4c69d0d261fa2438c3610db121a61ef81bb202e40c442dc8b1107f225c41f48358b2e16643bc47098bca3f220b0c7fb0cd60f2c072837111de23d44a3891b109a21c44a28835123241cc14d8105020e1a2c346825d0b96012c04b802d0c3e16ac134886d10d223b4495881511fe216c006858b0472058438481fb0f9206343ab8394a0e719ac1e580e50531245e3c9868b127a24fc48b43d78fe60f5a838c7fb0af540b62d8902ca0df414c40087e8a0db0fa42b98571084d41ae3a087490fd141a604f8266a0cf24dc43b50659d5e093c73a50639dbe16c4770506182661342190c3c90641207e40f88a887b70f141ed43f580620fd282fc3e900c203e4213505d864a3f22824c3c50ff640f4824905b913241664a38870a0af23c482ac93f108d3fe63468ff9119d414e3b487670b51092611382489f93089c7e450518b721bac308504f8b721d1c308504d832a14da825c66b0d194126335822f0535411e3b784cd0a9141161e087b6a0870f6c820c57b207f228447bc8f911ed40f61e4834707b540ee3b2819d06f540e61e68775206f19c43f450358ade0f343bb87e8a0671bac3d941ef8d8a04cc16b41ed83da07f40f7502b8b1640ac323503185d204640a249398ba6014c207481f9272207a3aac76d0fd11d463aa87cd0ea140be3c2864687e30f7c1f8502d8f0e191a815c909126e23f2814c7850db5409e1ef83f8a04b187c321502387ea4086323901f9156242e495890aa0371e1c36d4865a0362192409c813124e1b6a405c26910ca202c45383f8a03b1c840b883389187230c80dc937114d40660878086a02f16d401b83f8a02b1b0c3bb82d8a027046c0a250118e4205c4288500f83f615e4426894711dd40363c88107127a24fc418500b83f6239449f884ea013230c49b8822a00f1cf43a187e8a00b06ec061408f8ed61522046c08f001e0232324c5db0656018c12546458c9215fc32250039ffa0552800c61d0c8d3ffe3ba839090bf0014001885e9ffb049409182189ff721dc49b89208f7315cc33f84a68f6f1edc3e587b89f7f08ac1818fbe90bf1aa415f481b9036217a45dc8ed11753f8e7f188649ff3251c48a4ff7926e230a459c80b11653fb6002800305ce3fb27fac61f0c3a3a427f9c93710c93fc63c586469fd7187c7f54fef800a000430f826691b7204c46d49078b921032406c80d120d3fb61b986a9058121ee409887a916b203445a48d9918e24ac46c4feb9212191a7f4c4611fcf205c4364fe591863f8e49b890890b324e442c4fe18b7216ec77048cb8d3e184a40bc81711953f7e7258eaf060a3b0242bc93710ad3f7643c8fdb925621a27ecc5cb0bfd3f5e0848fd591ea3f4e48d88349fa305ac0b780289f9f05b40b480289f9b1dac0d285489f9703940834fc980ce092a7e3c88f128e24ea1ecc3c507b13f1617d812705ad3f0e1ac8353068a311a7e0c4250952109a7dfc1270d760b5a7dec1ff040e07aa7ddc201041207aa6f0c42d087610dc6f04fb9844e1664167824c9f6f3edc7dc8fbb1da13ede7db82ed05be3aaa7ddc2e31d353ee67568fb79d7e0b9c74c43f387be0fca7dacfb51f6e00b46fe4fb79b263ed601780331b05) (ReplayFast.packedGroup 6 0x2104419518380fa148c08491819faa15f28bfd059105d45f61378636a2f70f544218188a2f33f3c19d517781d6126a8a5c4290a2e452c25b40cf8eee1532062c0cf018a00a28bac4070e1a059c283466d8ebe064c1e385570fe223bc478888f20aa24141be837b038607143c987911b1e025c30f86a90232190c4848ff320ce214c13382bf0e1619b447e51738a9630948b8c459225319a4894516f81ce126c21a868ca2db03948b5c3d9222a04128b4c66b2272459e88c868aa2cb1e4c425c84b1285458e0ce876506f9458637187aea2bf12c42558c1d184a01fc818515d8aae43b28adc56922b30fec2735157833a14da8aac35b04b5454e2328546a1f343e42bd51518bb609228a7c7f307b145360d2854aa29730ac23284c70a8945263348498a28f17942125145832a15548a1c75d0a6d45062548c1ca27f11942a5513d88d202c289dc4650f7f06bc3bb854a8d1f1f7428946898d1e1efc34451398ffa0f6289bc0e707b2041c88ac837114140ce81983c1222944d63ff83d8a26702cc22c848ea263196c37a87aea25f11642028496a25b41c4895d0570389447e47b8872a1db1ffc876511596f6448455c807b223e10a40469114a253039c24c5115a22a2dea88fd0331636447c2a98c310ed6153c5bd9121157201ec60e84b1095230d461287fb01ce19a4083882f1fa6233c47a84990afa116428d8545098e30aa893cfd3020d44865bd91210a4612d42568c35184a17e4892c7fb0cd2445c346512392261a32888c7ff222144862598c1ca23f447c5bd8c1306de0d6c75c511f96f6153c60987ff223b0d6c49e511b8cd2101c24d51199146247a889c809114d40ce5bd8c3920661fc41cc8523222615f288bd10b0af94456609836f06b63682421c8431141444e47d88a3182644461ad83d4a21f19a4346510d8af6442e47b891ca213233c417510782260232882c5f92095440e337829aa203041c87fd0830d1943f646d88aca1f71d7429a50f98f2643de48288f0a1eb41c4879cfd5020d40ce6099033183943c606981e6a0672dec1cc8c390fe60d6c1ea88a1106e12cc55c807b095240ca877c0e71849410682083d4a1db41041ec50eb91ee15ea428c86f10a1438647e88eea1af069461850d380ae016410c50a9902a2132851c5b70c213f5e7eb9070a13307ec4805091820a1a2c841c839123d41a600c8084a08716d4869503d8b6e365281bc54f09e140ce612903181ce041a817c1710e424044264833d02660b62814c5570af1225644a88faa04709741be500582663fa636282d89b1f1e442d8879282c30f340b04b8587d642a24a6c2232145127e1f5849e92970f7c8114949844e43822e8c2210ba1251e0199004928b16c4814493f8b6240ba49ec3c5208524de1e690d6926700c484147698ed240da496c09f1fd124ae1e59090924f0f4484c491b9b1e2e121ebc3c507ad0fe61ef83f887eb0f7c1fa4869806e21a248cc62520d1241e1f0890691f31ffc81e48ed806e40c2473c80120650a661e5829884cb088c1324269844609a2133c22304cd103e1f0840e86470f241914239844208e211bc221046d08ee110823a85370f2c14d429587960a52230c3e308c10c7e1e4831e852f0f2c14b42c3844a0b0a160c22505810f561e283d487a70f141e948a5806e0fca261c3e5098510361f0840c89830f94260481d914a2072451c8a5114522564528894911b22944464875914a21d241cc8a5107107ee47c81fa80ab23e402a484991f22122469c8f911a5225e47c88e6906f23e441b484391f2210a006c897001920b644b882c9043225c410487f912e21fa40ac8ed102920ae476882a91bb23b446e491392362462468c91b11a1230648d88c0910724cc44148e19266238245fc933117d048649f8120920b24fc49e48e5927e2392448c93f1121220649f888091fb251c47e4819928e2062471c94711c5237e4a388de919f251c467488f928e223a442c94711091c3e489870e9207244c49348eb922623aa463c92b118d209e495882690a724dc4294809926e202246bc93711ad1f264a687c89203252c3e448ff92921f2247ec9450f911c3e496870e8b1724042c5485591fe162a429c8fd0b152146482858a909b240c2c541fb90a607ea41dc85103f5207642a81fa903321340fd41219076048202ac81d00a9003640c800c902b2054006481190220032407c80f00192026404800c908f15ec478893f108e064c0e1893d0ebe1e444778947111e0ba41bdc3c706f50df61e3837c88bf0f8c22f446387c6118a262c3e5098942ee1e690ba811f15bc047509d844e4272852c2292149425e1e69096a0bb179482e50c98ffe0f6a83ac62520e941863629060a02f0f7c80b50158456405281dc3c7207524e61f08938a08f15bc8234fff879a3ffa7e6c5651f990aa61e882a8894f15cc25345458ade1512239c3eb08e53f161158fc4866f0f3c19b433b879e0cea19ec3cf06790e5e1e6839687230f341c8438f879a0e3a125c2270495091e1138246849b089c12642d384560b4a16bc22b05ad13461f684d0848b089c122442587d2109228ac5710a29144e2b885128a2315c42884335879e0cd219cc3cf06710b6e11582da85ab08ac16a42d984560b6213dc22904f5109e1f4842688470fa4211441f87d2107a210c3e9084114362b8850c8a1f)) (q (ReplayFast.packedGroup 6 0x1836306874aa4f310ac1fb527780ba109293ac09f0c4a118a939c099018149c64579026a4df1cac36c526d879a0f3c935c1330d8a0b6a934c3d12499499e64e834f188921c63548119069a0afc833892110e1499635d82d4a4c70e746035261812e030292fc61f1f1d2c7621c83f6961b2c3c586839f163949763928368a4b710d42e4804d081d49663e987e10ea5495e2ec8424a4ab1acc08f84c2a4a72fec1a48c08a4a31aa436c524f87a2044c926c69f0561492e1a6834916e149261e78364a48f1f4c3f0874aa48b1bac1e15243879e0f4402d8244a48319ac345523f87520f5a91ec3c70ebe23f28d8d1b118120e7c60151b187460ea462d51218ffa45aa361c6c3236141363af87928dc71b8c37a90849cd315a4591923d18c6137c2a786c90fee159c2ad8c6518be0eb40ca875d18021b9c37c923f158239a4630907111de23d446788e31fa6244c82684592242317433480e7093610145608c5d01ce318433484b70d1a47562f491d508ad448683888f3117e23bc5028a07092244845ec908501f212a42538c5b080a14842fa807d088139a6364854f09c615a4591923d0ace319491f8ac118c62e24255869f0962317462d91ff0a4217ec734523f855e318c6308b890bee1fdc29283610af2365c39d4e69837239a28d9c0eb236548f637586f318ca0eb460051e58aa21d743f891a9075a47928f7c0e723de15f291dc0d3043607aa91cc437210d48de0c3884111e615f291ac1af0eee1522919c8010dd61d3a8f3c7f123cd48c603e8b1aa45f03b40778028a45b44541ed522b83261d7c1bd52298e3e0cf2913c7f10aa215ea912c7ff11aa233c45188ef219206042be41678e1a059c19152238aae07128b2c3a522c9223644688faa443149428d8ccaa43f19a4345521da25615e290dc34f02ba1c1419152158a464852887c5f7221d32de90d921d0a3232dc2a88cbea43b2cfc2ab8cb2a437148428b8cc50aa2332a90cc1710a29485e3ae90f8a42b146c2928cb0a4271c0c39a412d826204b410c52118bf21102907c453007a022a906c4c70a19482e22a8616a4131fdc2929188a40f0ea43f9835307a948161e681a304313ee60d2846b0a952f4e7dc8bd2833f15a48c3819f0051480e86886d4a403068489ec0f32279477e0b391de91230df4448889aa3271d948ab50978ac2464a30cc1a3212d185e30b858d0c3147fe07391a923fb3f540825033834640ca8fdc26b072947e6083882f1fa6206447a81770af947de2638510a3e347c40d482d2a3eb16f437d4239809608e28f8c1ef23e20b528f9c141038547468e881c2a3e31b0c2a451ef8932234646888f4a3db03741da908c833f067c0a481e6a3d7049c16951e982e2144a8f3c57923cb43dc3c851e3911a1f2287cc7f121f147768ee84c70faa15228f0c3ed07d6151a8efc70d0641477626385470a2211b47e851db803605528ecc81d11a9475e0d48218a3ab01ac0835109a212041a8e9c55b2275448682c88e3224241ca8e8c849112545960c9875f22ca0712423c557108d473e2639010a39b02f48e5c82d11614726134804b238f205443651c5901a22a28e1c03b21a600a28e0d0d3010946fe87b8578a27f1dac89f44f9912e06543ae81fb09f214d28dec51b02be15f428188e111e546ee2bd8fd521dd46e647288f0a3474454864518580f6041a8b9c3d922bf07148aac849114145060738104a24324b429b41fda24207f2819c26b211d30e60ad8159057e30d643d8810983b064c60e4c25833e06840144c1d874a468a609c5230af92f4e19882d696f717e403f91009573461408341fd957207f41568bd316f6304c25884ab22be30746128833105e3f4c03f866f10c2416444f892b219209448aa4b1b8afa438c0c541fd986a07f461c82b118262dec3fd8ab9163640cc06e86610ada1edc146826d04de0d6c1ed88a111ee234c2be9141034a464c3b59172a28340cc0f684e5091e148c8a08472a23b1f343ea87b4986320b44884c0584f60a320fecc350ff62c6c81980dd05622dec609911d03da07f41cf8c05034624dc1358127072a40541ad8c310aa224f288ecc1316f6153c88e51b78fe60e7c8b551b58e321fa28d9c66f093146c635f87e8a35f19bc14c41fda1da44d40fe90d7914223dc2be4c2b806a0302043c05d010d07f6819854f1f7a435c2a881fd1862146c61591ab898e15243ea8510a1af40cc2a7855121ae07aa848c0e50cd642428a7c3ab229d452e47988bf088119b61d2866ca1df03940824b1b96362dec55c91ab187243bc25886a10d32457c60e914b1fa623d42918576a1df2dec8d58c39206630d43fd8c13056243bc1ce8c0504d6423c0d78c310aa644728d6c7dd055146ae8c68c12a353155c8d3c7f10af5469647a89131fa623bc82c80e50cd6412c4958253020d46361d5915ca29740cc2a785530f6a1dac61850ef957230d43ff90ed2272153c2a988a1113e30c447b88d312261dac2be914b231a307405984a921dd468e3af837ca3431c3c2c5519f8fe646761ec87932337241444d5199918223d2877d0ef22d523fe47f88e10a0d465e03e8106a32b03042ff880d1049464e3b59191834a44fa8c7d1170d15463655c8c350ff6148c60e83fb0952309433480e709321a2c22c8639091d462e03e8523231315f48718188a30f03640a781e6a30b) (ReplayFast.packedGroup 6 0x189497d8d570a56319c46688c910de236c23f8d491f1e4be297dc6250b5e00d481388a71fee319c69652f98d76049c18182d89f1f0dc47c752f789ca02cc140848ea5eb06fc06052f3916220b406052f1a4c2472c1fc52ef8b0a118a087c039021e0212661c52519852d262958b49169a101c5a0481191b62042407c80f118e1182976c7f70af24bae6cb8738a5d3057c28d87f121ca15e2973c7f7201d4b9622692aea5c715c42b992e29027204c45652e380ba112421052e18b3e134296fc4e30f614b762b7857325b702bc31a8472a5b31aec16c519ba3361e3a96bc0dd03d54b562b8856f25614b4e2b8856f0ae6107c2108597003211ca968c6eb06dd4b3e33087b4a19f433c36d51af81d646ba966c11b0d4e42a2965c7fd0cd24b2695f83daa58f1fec83892c5a2161a32961c827101d4b063fe83d4a57f448c44f52bd8ffe1d742a883a9247e4aee8cd8790a573016c01d92b78226021295ac12909a14ace1928364a5630fb483052af80ba10823cac7f10f294ab628384350e714aa63bb81af0729217e2da89211252419c457885f07ed46763f9875d233940ee1cd82e92075451e0339146a53f20143a9475590061d5294dc4370b5e1cc412885fea5271494571528b80a608da688c5db1a2149c614e824898cf0264633526d9b3e0ba46c9521986e2497a8dbc5d90845416e3b58544a037166412550138e5617f2734c099017934f61f2811d012a20221bfc37f05b1118604c84609a57172421a804d0819118630e84609a4f0bc480d81b9125220f48094d23886a3e7a688c325049534362e58238921b172421a85fe90ff0c9416b487d8e4248620d5c27103560e3a315c7ff0af511fe08f86b309890c6600482c083c7228c49a40a383c6347c673831910fa028c9248d168147346c68b8d1105ba21fc67783091a8216d4354847f1a1a18ac0518d3d0c36348a43cc903121911fe68b83091a821aa42da82dd1a3611fc001811f1a5621e436d9271125121e63c484d71a6511fe1b986a9058221e48338fdb12421b6c3c38d3d20ea11fc693487f9a2204dc43f83129aeb228c1ed4bd78ff20f6a43fc11905ba21fc2c28581255239a468d487f9a360b7408c8d751a1a0dcc01b82c110fe2f5a6bac62b014634f430d85b31cd12f5e45883f9255121f61428ce68c8314ac26243199a224a4c6738cef0c82085418c833f0fa60f3c3f0887d1a8234bc3a7872f03022ffc6238cd5061e1ffc1cc83cf188e0f445eb8ce7021e45b455f487d842a0c6426e8d2b1a5e1acc08f82bf10fa237428d84c28c830b7c3204c0781ca46da40dc81b1161078e82d8d1f19ce078c16e8c071a820c0c1808cef1aea0a246778d1b04fe343469e861f1cd300dc1e69027116222ac41f890b028a191c0de83ab074a39a46994c0799ce4aa49368d2b20b6339c0f182dd1a3e301c94d8cef253e406c3204c07a552167c0518d0d0c3e49b469586a705ba301c67782ff1a36348e3c386db124a242c8164c07a4da34ac35382dd251624a436d87870c830a1468d41e3a4da347c1e683cf07a20b4c8f582d5022e008467785990d46167c2c886bb04f635046868c071a460f0c0f1828b0c8234cc3c28d3c9a47350468f8cef0ef619061458d3d0c3e4a2c1ef82150442243c494884d0c821b542e985cb0d061c946918d372513112c3074c079a8234ac68f8cef1a364a2460392a9851234f2944c7db0fa60a243d84c07806e0f3417887872036301c60a8929073a4a2294fd28b1251416e82d85b51a3d416e1e683cf1a821aec16a830319de416c68b929382fe34ba945c8af202d49f62cc85910c29490e87e84c29aeb045c6ba505b879a0f3c35d82fd05a9406e353901aa0330abc30940a3879a0f440514d0980724062315c3cd07a218ac0514c3d921630f266ec61f127d319e2958462987b118c060855520012e2e1e882b09587035415842bd8132118210acd0924860af410a8cd5005a339a15ed29f042a4a9c2428d1e842b337468f8483079a0f4468483cf048e165c122801904f633746868047251634dc93e8d231a3e490c66a8435090a339c04b92931a2208941f085c30fca085469e85ab0c3e11d425382bd0d0612c425a864317162b0a15ec22507a20ac495484b310460af49564bdb90da20ac9304b8b857a2422561c3cd079e0f445618b8b18b630f45ed8c670cde24ac82d88f8857b202415e8852a55b0f341e783d11716316c61e8bdb18d2319c824c0eb209133769458cdd1a6d4aae1e7836c99bb0f341e88d09079e091c2cb8245003209ec2e185af24fa490c66e83f711522034458882d1a1a4aa434185fd0e4a4a5a954c3d1056203f406a929119cd4a9e0188cd49aeb046c1e683cf24da0b6c35d8d74a54b34449368d2a903f00c41fb881f01054a8e312885120e94a8643283f699bb10b421d8cdca53f490c684529d823e202294dc3cd079e4a6609382daa52f0f3c48d836d1a2d492e379874c96db492c5b652958b3e1bea949c3cd079e0f44122801b05b6166412340a3814609ea948c09701794a3e31a80af04f54a3630f8852a51749ec6845289907a0512943c62508c14a1616e8364a4df16b4174926ea507236c45c4ae38a362b8a93fc7d3079e1f8493f528181d607ea93fc36d06ca1bcc3a5526f8d5249ba93ec3cf07a209362f28067049949ee1e783d12125))) (q (q (ReplayFast.packedGroup 6 0x15ec468849aa5ff131c97ec1a50a914bee040834d03114bde2fd85f5136d4bce0328420a5c7081c0ff81e6a51b1774211524380c2086291cce5305ca3a8a909c363048d483e36182d8969314645a44a758a3629d28ebc2b505e945be33480e71142227c41b88d3122645bc0834d7981ca47f4838493d8ffe24f26b7c0e70cd2126a6b4c7cf0fae1eba6aec8010e95352e2b791d699db1bcc3a84ce58cd24b1a671c19503892d263fb9212857f1aa415f4a9985d2344a499ccf9040a08342f4893309b22a646718ced1ade002c09b84df03ce17a40058d79037615c42b7857307f611d45a48d6899c724cc272893309be33c44998ce31a16352c0be8ce499c733e42188a991266338c27a854f0ae20814106920f1aba13940f3520f89ea15c42b783fb0aa632b26aec3fb167d338e54c893309b2342c2f48ceb0016338c6a5c05b241d338e0be8ce295331214499464182361902499cd310bd22a640058ce91aba17a454c8cf109ba33e46908d0b080a24cc6a58456926733c467c8d0b07c234146898d2d126613d4359811f2485476646b84c29f7f13d492a49339266335a6aec5e91532002c6748a9919e2342c7df83251a3233e42f48a9919e213746858fbf064a11ec69887df0fa21d4c6968d291aba14ac8e2c4e31a69333e2b8856f19631ae42684a999a1647142b8856f15321ae42688013199d2a666988cf9153213d46964a99a3b247146908cf9026e351c2d7803707ee22a4406806b114e22cc67e840f009e13a42b885250bfa1fec2bd88f51fa6041c54c8cb10de6305c2b48141167d2a6609b84e9096615a42b88ae315321bcc0a08ab4a3b304dc2a784e8a38b34c4843c17d19ad41b635d86faa0c3216c0a248df91be24ba7fdc30706dd3e3e69a81bd1a3935fe68982e51a3935f608c86a91ff649ba6bdc29d072935de1ce81449ae3111425b4d6d8ad2079a6b5c44d1ac1359e02d810e9acb13442764d6387f6115a6b0c5710ae64aba410c821117935762b8856f0e62353627a8cc49a97043485b4d47886210b46ad4cfb916624e223fc2230b564a32005c00b08f233c469f800b25ba34e468784771a6a11fc69084db1a5a34c467d84e51a8533ee2d5872b0d4e337443c8d0288ff34c467d8d43006a187c04b85ab086e252c1fb880b114e22c41b888d7105a4be40608d130aaa11fc26e8d2c9a8b18ec2fe4d07a38a421a681c7850da9340621b8531247133ee1ef8cdd203e41e267ac02102a933864169290999f016c95b486f824e0552298d1c507ed059697990268017002c67884d71a72059469f85ab0a6234a430e8ccf09c2350c690886f1a6210dc4a5878704fa3472668cff708c1333e0058c3d89c633c253fd2e31a4923fe21d83f4846f172c0258253046d14c601a84e11a4105960058cf109c234e429881650b5e3482298c0351a4105960058cf114fe22c427088ff114e3484456890311ae34e441684e307be135c2a78d131a8634b46678d29044a047c359847f013214c400684c3018202f40718165103234c4422872b03860b9c36c4a7f89c2409c69048ff89c234e496a84e3050221be2b885731a42350c6968d291a1e0f7c2d780350d4e409c1118625114e214c2e585c919e91df63ff83db050740fc8634163a3960fda005c0b3040a0834437800b1a06079c2788d071a721f443ef8d010e961cac53f828307f6058a141c43d0862334c9718cfa82c7154c5a2400b90de34d414188ff0016136c69c87d10fbe1d2c0b184db14fe14ac61e83fb0ef930f621e843119c64b8c6b14a7f8ae215bc66283fb0a2e1df20b1c56f19a235f46b7852b14fe33840b1400b9a6a21bc14188ff09b634e461e85ad0e5635bc3538d391a8e35142e5800a9a8f1724005c00b19c318742418d7a987b35f46bb852b0ae215bc28c852107f632b247fcd391ada30f447f872b1ad130f63e887df0e9523fe69c8d6907f61df421e843119c24b8c6b0477d8ae2146c65845c5a3b21262260c0e72302041a005c52b07c6319c464881711b6213400584c482c714ac35385ad07c6319c46488171206236c42686d5098213142e285c70b921df43c0816311fd20461f18c3d023e2042141cd2110de34d469c8d4305061cac698428399fa0a0a6a2c5710ae635142d38d649a0b00ec67fc05b011533f62e585c919f315c42b98cf59a16169c6924283806a16bc1ef85710ade0a0c6b69027114e3fdc67a84e707da41846a6822510a618743128d7f0502351a67bc5710ade4ad267ac5710ade16143518c67256a35da141c0350b5e409c45388ad12060a0c2734cf3824e0b62141c5af0ae215bc1f690610252134435186d50f0a1e242d783df1a5234fc6898d1d044a214c31282831a1d21be0598d39040a08346a58d0319fa079c04c886f1a0a33cc26c8cf90b5e00d481388b1105a03040df828719ed33ce24184e8987b14ac23f486f813234e42d5861d10de33fc26c8cf9006a409c45388b111563fdc4168c3c90df187469c852b18ce23344648ff710de236c484847f19ea357467985ab20021e2c13e8cf69abb34e42d5925f20020dc43bd878b19ee0c041e14d4b9a72139426e92f71a1e025c11192fb1af235c46b58d5d07ca18942d78035204e229c4588ff311ae3e3c97c8d4b023e1acc261800d10a613d402385c320da359a97dcd3909ca137497b8d0f1a52) (ReplayFast.packedGroup 6 0x4fee5498ad2a1ef1f943f1862f04f64fec0538218a11743dc845542b95a60eb455852cf87821f5c3e7856d259d50a60a881eca84f05449d650298fda149481454258e064262549ca93152a0e9456053bd86b214949de4fc79f8e3072372c6e50625508e1d083a316752a4e1cf83ab152550861d78394a83f154459a541d8cba16a2081c1030af54f8616293e107252afe1dd830e957b2afc1af834f15792afe5688349157d506e3f89300a83350641d483ab1521506654f83a7157535962ad8d6497ef146c5fb54178252139aa0ad00525f213a2a09ce37086a38f2a08c61f129545863eb87cf22c1503e5238349140150361d08c5aa37f155c8df540ba5b2401427653fb81564feaa04c0e9101146668cc8440a80f148c52b4c6f873a31baa02c39f164933262928cc8a807177421354019cb20ba475453ff8d760b5a64cc5531931499e077806898b3316493353fd899614427b3cc1f0aa230626e9cdd3086e10f46e54dd39ece10e46e94f7d9efa3d9421d8dcea7f718bc13d53f9a3d248529fbc5dd083d4fd6077816d00d14fb62c693eca7e7327c59b83a518c14fc659d855319354fbe7cd8fa9086a37aa39dd39b0e752cb61cd83a707522cb29edc6bb27b54fb62c78680a7d71bd46b4515f874e457c95653e9874e0ea45ac53e780c2108a8efc2b523bd4f9628b8bbe9c07442c70153e38bd2115a9f0c20706714f7e1f683e709cd4f769cc84e6a7b74e64276534f87da4d3a9ecc17127320cf29ebc43b1b194f56114822b14664d2c50253d38ab615129e8cd9713ed45ee1af917a9f8f3f1c82653cf8aa6065480753cd867e0cda9d1c55f27454f2e1a789f8a793234c45053358bba4cd29e2c407278a15f29e3c5d50c254f164689176a787007421152ad874e0f528bdc15f0e06149c3fc83ab07ae45ec44e88e112624ab29e0c35303f94efe19c833702da09229dec7f10282155c9ad53b5a76a0cf29ddc4c90a214ee6103808ea1c7438c2bc53b787f613c29dac207072d4ece01f8154a763068c1d893af858a0e4a9d6c56903d9365e113822b066d1cde6cb8736a6b715e447988f1108241549ad8186a757175430851d1a4560e940c991d0a753175430753a7826e1b2427653a5a1c606129d1c4cd25f94e8626686c6a73f13249cec5110a1a05bc211539b87da0fa4286539984560fb436285a8a72f40441b25395a0220db29c9c2e91d454e46213938f80ca0cf29c6ceeb085e3b729c5c6c509d91ef60be8e408e773f4428947378e761ef439b5389899214329c3c4c92021152e2b0854aa25744ac2bb52fb82ba4bea872c15d21c9212e42581c2a37f46fc826532d86be4cb28a6c1a50ac6152a2b2c56522994b0e96180c0a70b1fdc2be50e5a1ca15da9c1c2c520394e060b8833ca6ff05041d691a90aae23cc478884120aa4d6c0c2537d8f9e1f743a550bda17a15ea99cce5726723c42410c51b177d020e41080828f2b24143ca533985d23a9a8f1d33925151c361e4870d23c6059a9bdc2c5062531661af834918b14de62ab83ab218d4dde0ae9188a6e7149c0af9372a6eb081c19e530782ba4c1a820c7ff20814dce20393718e06141a9b7c7fb0af9380e3fd85749bb3380c6ec536d887610d4769536b8fca1f8c3ee833d070e08629b4c5230a4a32029b3c705069e1ce29b2c7fb0d0e15f29b1c3fd26c31be42e0535f825e08627acc78b0f0e3d627d2c11b09853e560b8833a9bf337e47ca842f1f49040e7ea8102a517174c9455349825e4d229aec3ab07ad2396472889aa6b707c40e148478fe2211a664c51b19914d662b4848e989f31fc1a48c4ea6af018c125437f86020dfa9aac2e91c854d4e7778e4d05d23a7a9a8d0050679030e3fb80c2a69f132c014534d8ac21eba9a5c1af072d4cde0338248a4db018c99b4de1a4da36d26eccded1bc237629a4c38105b14d1e291852519754d162ad9343898e139a9a0c523264d4cfe02d805906794cf63fb85250af94cee1748e6ea673217445d8938a66f0cac1255333a6664cdc6d2842b1b4d4cde21984391da54cd6250806708454cce6d68ed9085e3b9a8ccd1990af94cc60178da4a65f02fc8e583f0a65b1494993532b824e0b5a994cff312313e2621a843b1f11431e863903f07a54c9e3ff90d707a54bae09684d081871484975857c817f030c00080be889f113c02e91b6a64b115404653239b2e15f2343c8f512261a1a990c5c912994c7e3549042a63b1aa408c82c0a637046415f492f925e1cd2408c225102134062d78d00a5470f8c951487185de21c224fc62d093d252e2d9894aa6171c6498552fb8a464bea98cc09725e9340e2d88d02a62f00dc8135279806a49e2693c5b11a4d485e2a89216a463148c9184bd380c62f4a8b4c7fd22d1211e1d18846a62b16cc1f84ce38aa6338a6bec2e91af91d561e68754a537172c94d53138b664002940c3cb2501461e2b49186a263159c8984d0d84a63432915c3a5245540ce1db90329f73158c7dc513f8ac244fa8c8c563232141e61ef90789233088c48c4fcd8ade3f32988d3112626286c1ce8996a6270e7c1d58980a623281452483a5130523fe2d788fea61f025c986c61f04cd2c762da8b1ca61716942d18fd10052105428951e98e4247a2984c5d50bae1fa2938c5db24e14bfe2af92fea60f1c141905305876a4c0e13592a8a603)) (q (ReplayFast.packedGroup 6 0x654591511b81ce145c88d88d126dd554e2a9857aa297452c9b75211a6de23cc45f9210aaa317e43fd85232989442e885904aa7031c849c04d078876341c47f4bdb97b6497aaa7c2730eea0e5a25fc04d07ca22cc40484bf24b55476a8e85a6aa7f017ca9f554d893a4e32aa5d28f04fa0e4aaa4c5990b22183aaa3c69f0c2d0486090884eaa8b44540845543869235d27f1c6471fc641d28dcc193074a0712591c55320e246e429a4b0d961a2cb4a118b22aa83137c18952f581324bd28dac2b51e65133e2b891b4835306a42678546aa7f176ca9ec2a3049154ee1d79302aa730f240ae881c8d9f1b3c31e878caa6f081c1c955358fe606542aa9172a243039c890510981ce44246b755338e360cec19e82c906dd54c62bd91b90a6d22461ce913903262242a97c04b0b5e10ec40f543da87a41c2a96c35d219154ae33592c4aa530bec1b751cba39602eaa93c229051954962ce85950c1d51c62d79470aa470d6c64e55218b2e163c308551f8b3a165430854b5845252d2a8ed0110e11546e8f493371f294d7e1e7816926be546638b8338aa2f16ec2ec84470c29545601981b90181544e1e683cf05f60b4aa88d41d0f61543e30f8646aa1b088c04b8808a8f30884a3c550b99ee139aa84d1cd07e9541e27a925aaa0b176c34f904e8a831a9c262453b8a8214ec274550395fe05045bc5501a66e03e49c651e78aae479aa7fc7150a1953f637786e10b5153d62ec841e835b06b4a7a54fb835e1ddc1c954f9a5760f52a7bc909204953d60d4802888e3131c9c4920d0a1e1f5438e82071fa216a4238854ca7a711ac9e940cf835e033aa79c76f0ee616a2a78c5d70e3216a2a77c2ab266d112640294ca81170174224808a832f43f41fb409d9fe602741348197101152c62b694b0a9d71874231485184462142a74c3cf0e2e1fa29c6c06729d50efe1df87b68c03181c30085a8a6db53a49b6938ca9db01f45504ab380f62acaa75c5e5084553a66d88da5085a369aa73c71d0a25539672582e91d39538e2cb858f0c29538603d8af6a9bf1b0435e87e88a2b1c643f486c10a2953762ed824aa9b71adc35a87e8a9b31ff4a6354d78292053c07854d5828e0534078510381d6440aa69c3ab2885435e3ff90d6a9a31ff486b54cf8e261c442d4541d8ca25072a66c0e70ffa19a4880451f8e06147c39c54cb8e2a1d2aa64ce6920121182a63c07b245b48b4083537182be147c9b854c5a22e412aa61c6050c16414aa60c8010f5d021e2268086a97f0d7c86453559bfa0ba47034e87a6aa3a1aa5ec7150a2552ee20f93f7297317843f454b7a612183aa59d1b129652fa6334866b17d152d611382a8a35b46b419e4cb189e232c4274406180c21082a59cc83073631b28b7c7fd22de0f629e1c59d278552c61e094af8cc21edaa56c3a90fe64aec90354ab8f961f543a754a98ad61eda304c6030c12414aa07c7f5281d529e0b891e920224cdc9a854a58dee1eda376c6ed077a1edaa51c6eb1ab95286303860120a524ce4998d38a2cf1ff48b383d4a93f0e7c5794c5d966231741d28c8ca93b2bd45d183a51711514e1cf8b58a8931fec3f88c9ea86717e434452798b6649e2693c0331a4d2f4e0958bd2a7cb18e4a2453bb8e324eea983c34f260d4e2638c9388a2ef19bc8bb4b1d80622c729d1c76f274515963b585649f2b1c847ca53378bca4cda7dcc7731f7118661dc8618a3bb47848ee4c3982ba30e27e0d4331f814b16962936ea51b4f94a2944a189424a32a2bc69128ad526e65a85531685526678182511cf9525e80f83f0a92b094473f4a758a4a29d2a49c86111394f669ec90108bab17543404411882247a2421c18910860f4a67dc2070a9108ee67d88a680a7014c11d54518a465142a3ad4751b5d52462ef8246a84309aca10548f869a3112428c62510a22462886c7fb221a1a2aa46cb9706be2eb2410c525104135d6a1f87fd1aea247aa45c2c5217552260a980448d0f1fec343857a9e4f187430f8f26a90f24f45cb548585fa0cf2a41cebd1b66093c7415481a8da36ca7bec5dd09421a026e9cdd31ef951f6a3e9138a8ff02040c4547da23250fa943c09f250d51ee1278e84a8f3014c85454779c32094c70254759e12094c73f5473847a0db2a33d46706d951c62da8f10a8df146c539546d9d06094c787531f80624c7aa35c90310d551a618a9467864a0c4aa32d4631b62366c1288da0a8c7518c12a824f1d01518e73882531d7551862d985af1e1d517e0189042a8bb3b7473a82531b49516e6d18ecd04a639caa2cc5f9257d515e2ea94558b6e184aa22c39d2889514e5d68519174d4f9629093e49ea70db417c93809e373c6c7a982531b8951462928baca89f3a541298e6ca89b394c0bd8eb6a89700dc82154498b66418a962c7fb25894afe3fe92bf2271511e46891b2a88b064c8b94c41869e3102590c35f1641503e9b785f525894f2e9e5940ea88706542a981c2a8831ff41ed53cb86be4f2aa1fc7fd0d1550f68858688a1af435c864543b82a20c52a1cc7fb231d50de3ff857d207e44d2a1ac6ed0e9950ce1f483e708ad50c609984eca85f09ac0d183b50729212e3af8193109531de3ae81950aaa14d2425c84b0f252c861a48b20912b46a444a8c1c965731dc1cf83ab165531de5ad839d18ed50b62de906ca6471fdc28c93231691) (q (ReplayFast.packedGroup 6 0xfb4067855f078528de5388a7b0eba52b2517c027002e288a4f9ca7b14e21d74a5684b493df15a44c5499993de27cc0f0899905fe3aac4f981e1146e266429282ff07ce3a7429185b5145e1a9c36c90431242000c8ec4a37802e28dc17f886e946f0fb451b49f3a16227be1cc854f0b46009c2c983eb07da1b243d684e3150a1bec4f98a4705b2033c4f7875d14960cfc25a8b2d8fe653e2525d59313d60fa452584f51d6205fc7264a4b87da3ad40bf8e50948f292c5234a85860e0c045234a4b8b46164c1f683070df6564c4f58a37946e13d47504a479c8a05fc74c4a3f90b60fca51bc3e91d3d28be1f68ea0945708343f44a2383c20552505c717066d047e08f837305823f7483a4a0783460e3a4fccff329ed279e4118ff718cd27969318b2c939715a427349b18fe24f3a2cdd1a502c113fe271923a803f13fc089801e89ff428400fc4ff0b260f9c2cd83e9003e232c6ec49ad858a0cdc19a87d52a6d007e27f85930b3626c400f8dad11963c0c4d689c784a639f24d8cdad09fe0fa41f6887d14a226c41f389c713960d8c25a8a5902be1fe438183db113a21044988187274e1cd24e5c4ff1d6e271e4d685930b3609544658f02937313b43d684e8936313fc4f389b109fe0d5c4d649b187da0f9c4d886c909ce12d42a7877c93630fb477e83eb1de6279c4d884b507361df42958a0a93630fb44f383e7096a26c409b84e90a9e431a4d8c2f71106227489a4999804e005c0aa498589c6123a4b4c66b0cd229acaca89d689ff12d41f483e708ae1a7c27f89b90f1b1ffc2be88fb11460d6c864465586b6510227fc7fb0afa1fec1f483e708ae17a447a89130d1a19a433588fb114612a44e589a91362510227cc7d50f6112d64d483e907da271c1e584f9149619544cc852313ca261454284ff095a1e344b484b5145628dc51f85530ff64f148078a2f02ae143a4f2c4f91496195433095b0933319542598a2292d313e4525878d146e19540c68195033a2614503856d077248ea3c6c5612b4119564d482b109f2292c32a88030ace5684ad78a37016612c4511852301ba26140ca855322560e643da87b70eda1bdc50383a113c913e63c684f9130a153c2a8959c8f1b13e44c285690f1a18e43f889a9138e56bc0598999237625a24ccc4f901a226123c6c7f109f226144cc900b23c228dc2a889f90f1a43ac4a049f99352271c1e5899909fe402c27c898523c228dc2a8959713f2291cac98a2f07ce0fb436484ef026e05444f292e905da43e2acbc7f107ce0fb447e893b0f1a1b2427351fda3fa15ea805c4f92b2d26661f583ed0ebe566227cc4ff09f2291c3f689f91352271c1e583eb07da155c292857911de23dc480923d2b3113fe4d489c70cd619bc51f84ab145513e654289a9138e0f2c3f885572b2628bc4cc8a37032a1d74ad9852309f2288c2548a2b0cde240427b84ff201614d2ad9d593145e26a44e383cb02be4f3a542c9a9138e03940758969095a28aa4ccc3e707d60fb4067855b13321bcc2734999940e211c4f2498f931e2a144cc49a9855626a2ad8c3e707d6034c2b6848eab5f0f9c1f5848ea2031fd407386690bee4402ad6c5250a3629acac98a60ab57057c529c51b2311282e1f583ed1416033c52955a98fee1fec54455a7a90251d43c5945aa81f168c2c983e707da13a4a0784e6ab4b3eec15455a3804e0f9c00b83ed09d2139c3798154950b154c54255a187d60fb482d559f8cd250e2336d1a9108e19b24c7c5570aa2263a4fcc3e907da1c1438189f910fa28ba4d4c2ad135156768f08a36ab2f15a44c2540f82a21bea9efc521281d26a69ef89a8ab271c549cd53dfab2a28ac51f896927be292cac99596ab370e9482653df92d2564c51f9595145619a407387fb020e3f4c41b88f5123a41c4346854f0bee291c37593deab2b19fcaca5599940e1d740678a36ab2f039c0838fd311ea41c491391a90a9e28dc8f08984ab2b0fa41f580f9094d07a610381ff03d1564e4b4807b135147860d291e0a2ff45048bf91ae8f7303e43dc5307858a5462866c717066e43349df488da0522234983526387562c32596cb0d165a498a87ed0fd098956465978c832b1f225462d538386c64e0aac6d58d1cb60b9c722558d85ca0bc475550d5876a4352ac5c2c506dd56262a990bcab0f0e7c82655858aae43e2abfcb632afe2e62ac1c0ad08e549de2f0871524ed56065b19177173155fe4689176a9cb5394770557d86a60d145c0557b86ca4b6419e51dd8ab647723cac55726ba0eac3ca889a8c4f189c31487e8aaf30d645b853bd875a4ef2abbc41327b31c849ec55758cbe194c2d45573877607b2ab8c30906dd514e38b9232a7e720043a94c758fe2155c7e346f18de21702594d3f328a62ca41d58c74a8a70e74a2952958b1e4a52ab7d38102664042047c561011d2ff65fe8349068a3042ab6c16b2aad4ff638a93fcaad71f743e78752a8c3518476f85ab1db91ba636f86e90b5155a6781872d1e0d31961d68c6486d71c54390836a97fb2ff41a98c44aacf07749d951cda0f200d48e655658e2e0cf2ab1c30502a955861f48413270e16a2aafcebb0e563afaaaec171084d0c661b9831904d1556e70c81bb1cad556601a8097017a208c4168ff31162099c2bf83f6a1bb00dc86e506182324182aabc7150a21555613582a89647) (ReplayFast.packedGroup 6 0xc32530ca0b1381103e52889d90d92271420789d114f62982207c9c513a629444ec86c90ffa263c4e1875f0aae103a53dc9431146453a530c55515090c864e289d9137e0ea42ca85a50df61b241158025044e29844bd8a7113861d7c53b889d113621044418889120a41ec2a7855113a203741a9832113824e045058717139a55ec2bf813725c50c864e2835302ba0ad48eb91df064204dc4e686fd25c647da53bd207138929c61158229076a281a530c9c5231a276252cc351133529465288a6112f629c41db83bd138629644df4a7184520ac406a8a6b8cc20a32530c2b107822944113859d1336044c828945a94a327141158229073242ec4e1839b14a1296636489c50456089c1a98a5907a6227442088830afe475c4e69381138129660a08a518dee26fa525c08528b5291e114863901ba0a3251bc07b030528be0a08e489447155c3f8894304560eac8a788a11092286409b83110d922a143c889d10ebe270c4c7c1af131d28661d5855700a2534c0e189c313a206344c74a118aae04dc1148305138a4d74450884900a2534c4e192a913a1282636486eb23ae27544e08b4927022732449c6790551188e91585571126474447b817f0c45217e354885f0db1237e00b86eb0faa530c6ae451f8a3e237c9b8457f8a3615fa500c2210b96351442949f38e26179a4f7c93d181127ae3ff922c93af155c49e49cf84fa0e5a300c0170ee21dd430049b39342258403f8a089353174ca3c4999937a25dc03f8a5c932b0e9460a498f845608a43bb839693171a6414649698aae1e4a49dc7fd2591245e2da83f6911710d47a1460d900a1832443cdc3085a3722442c42f08763d2a440c4a7096d1c3e40094348e0f1c5c19d46238fe215e2310c76d076e42ba2d1c7d50f65164e2f7902a86970d2c86444bd8e0e496a204c409097a42a22c3c141288515fe0af81868a9b0d5c1b081fc881f4aec8a743ed875e0b1418643eb8cde4f121f4c75d122d0f9e2fb851e80a30e948604027833243ea00fc0dd2ae5005e00f802707ce005c1f483eb07da0144207887d2736564c3ea854509ce13a409b854d02aa1bdc184898f27963ae22a6c3ed00a20f9c20784e92b260544a07840f2b260fa41f6887d00a2168c01383e705ae139c30c86c917fe0fa41f6840f0a1e01449cd87dd07d6083c25395ad0faa15140ab86fd2b2621f42928a01150207f450c819d056a0c844458887250222044eb91d7073626a225ac3511279103e28d805107da0f9c27386c90a4a29dcad186eb0de6478453d89eb14e215444f941b7875654d2028c48900a1047e359811e82430eac876411d8fe648b2028c51b00a1033e3fe868c80a30144ac980cf0a4a15a44ca40cf87d24e6c1f583ed0a1e081c3ea854d13320f2437e95930ace148c08e84b12b5214945408a8d151225a43ae80cf120104762928a5880a3048402881b7081e0e642a783e707da12d42bf86f3023a13b44c5813718ce415444d9111136515fe25a8a7b0732153c1f383ed13d6291c5388a370d920b8c17484ed247e0784450898b1092510a207c3990a9e0f9c1f687ad0ad61574276898b14e204dc0ca90bd0ffe12d20dbc121036e262c028854f096a103c2b38a7a881f0acc1d5840f13d60504903915518cd103e1d583e707da1bcc276830f026e0cfc633915526b90f761d591f322aa481a0dbc54f0ad629ec090811d13d612d41d490ec80a32214028851b13dd04862928a76823b054437990b080a3149402840cf91ee554a028c8850a9e0fac1f68051023a29c4067855d142229ec3af922b0fe20e948e8888f026e24ec85886c90f2104760288593023a0fb409084f51c2504861f48e0e823b047409083eb07da06dc27a8ef0836f0fa41f58ee2824306e428b83e9024213d40db84e31c9906de27a83e707d23b4c04c83e9006a0fcc45388ad1fee240c231857f0b0a3bbc82183ad0da904861f483ed081e138c7728099037206dc28b83ed09fa04841d683dd006a0fcc77f88a720863fdc97743dd87ce0fb476b412187ce0fb476b809907ba0fb401a83f3114e22b47fb890308c6117c2bf85850b0e102c24a86d5101235cc090440f83720fb4728411d8a2e0fa41f68a230132103c01a83f3114e22b47fb88d71206118ca75857f0b0a1884311811d090e3dda08ec54f09ea13dc2628d53023604740e18e61108a138c47e8f6d0fe21b52207c3e707d20fb47b184f51ebd014644280510a36298429184a914a101460ca88850a9e159c51789a90a3629ec4e7875d0fe2489c1e5866f01d623bc47d93010a46238c40c88fd2a7214d402885cf0d561c3c45c840e945f146c53d83ab0ffe065485e857b026e23c485889050d922a12511c3e907d60fb47b484f51edd22161f483eb07da21f49cd850f2b261bf43ea87dd02ae081c107854d094e4f2c4cc83211116221444c8525150229ac5118995032a4a044eb89a926ba159c5464a23ab260fa41f6850f07d64e6c10387d50a9a2a0437e815713320c8444588f70ad6489c546499987d20fb4ac9887d0a4a28022c9c3e707da266416e8a232b2628bc2c987ad09d9164e2d1859307ce0fb437d84ec9447266416e8027002e288c5254c6787d60fb48618c671422033c5384c67832a070a525c99921621b243d68a4a950b1d743f9879094970b742a784b5148e146c51b4a4787d6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c9c4b281870642289c5048a3b0ff64dbc33484c111ea271c8914a51863a1ac40c38321044e01aca4c932712ca289c2608a090ff628ea4e9d4991d6d25ee1278e7c8d630c743c68187073225ec18e832112ca289c50280e7078e282451d87fb26de23bc47a88cf1fa6244c358495b830e256c4d2478f8b3a1a7c30846758bee1a322d0c56729490c762d08187045600741138229002a0c743c787ff12b629440428a610cea0aa434f820f13a65192528c1870b421e3c4ad87ff063a00741138015010a2944a32869f14c3061c1908a7294a3291c1b681870b421e3c4ad87ff063a0c84291851b14a22984539c97313862992530c69f14b31bcc2244a51949e12c45394a478456089c9c089c506c629d24e2c22b044e4e045058a748f1f0c740c382ad14750c762d0818706421a0c25b831d12ca291c513431d830e0c844ad839912f608a452889c501ba0c74146863906b61e3a528c39912f627044b0831d073e25da4adc39912f626841cf839d137a0c744bc45a1830e0c842d0895b144e282425b8a3b148f19a43fd80e7134a007400a8085230a20bc41b88cf123a0fec6b7868d142310149f149f98ff619a487f914092b725942d0c18706421ffc89a90ed1142227c2a78837122628244fc85a101660a1406e8a1112b625b44ac86690aae154c346897712e217dc3b588e712e928460c38321044e45ac073810901be26bc03594b528b6198c30cc5e90d19168650489f9030e0c8425b9135113e244c45088d321da153c44c87ff1422037ca5a87dd0cc61f5c346947d0bd218e430c80e7135e17dc534801d004616842ce801507f6528c2478a6d08e646344c392ff010a3f0230cd5270bd21f5c33187dd0a9e1ffc0c38321004616844ad896d0c3217dc4b0897526fa55ac18383fb2946123c4bb83c308b211cc91e849725fe288e27d896e942328244fc8187064212dc89a889f1226228446990ed0a9e28444b69149056a116431c8a1987f6123a508d135113e244c45088d3106e1ffc1918a108d63041c1158227045219a46b7921f22921a341f085e90b5617b4129944f1cde214435686b111f928460c38321135e19a46b7868d080a0fec8ea4a09855a061a4fcc7ff030e0c845328973138626da30cc187045618624ecc06b080a17a46b143bf8dee0efa4eac55321d918664c7897b12e20e6487685530aa2256430c8976863b089c114856d259e0374ad2431b86f20c6c18e909893a70d94ab2836e93a31bf419e49cd8a3628b24e4c0e7245927163fd89c5073a270c4c349c58ff628344e1c0e7064527064b28961073a25623c7c9c11386289c5248669074644343c7854f2851270e6ba839f0cd229b24e0ca0d140a19a46ba49bfa5ee17e4543499b8de60d924bdc22b04520e3c1c882090fae52d24a7d4771b05253607394d89287083c154478f93c227c41cf89dc86470d6ca63432181f219fca5a42b58cd250fa11ac56902a24eda0c3c235064625ec0c389c504521ffc15a89d9081e200c32b89c3051a02cca22854f0aa61ed43b589d0856b27143ff8235064625ec11582290756155c15a89c3131e0e444e887572a6a467c05986392a4d0ad611a89c5064625ec19080b3288908d64e2832312f6061c1cc8659046a27642078803077a270c4df81930f1e0f4c44e88a11132220c4988849111e159c4a182b50f5e1d5c3b5837b13a20ba42a98f0c856b26fc3c7822b044e1b2437589d5169227349c089c106ce0ad474c49438f1e08ac113944313a21dac50487ae8e17050403d818a846b061c1cc832312f61a0c4e2877b046a0ebc4e185570ebe064c3f9914f288a467c44c889b111e24141be8d8f13f24c3a11ac9d912f626fc1e18235131e2742191c18706460f9e06e86592a4d0c8e4e287ff030e0f041dd89d9137e29dc45088f7182612c44e44321830e2714a9386390cae27641cf875f233d061e1908187064652c44bd4323830e103c4e18321138a274c3fe822b07ce0e741de8313061e04dc19f83d51142212419190c287cf26fc0a089c5137e0e9c4e987fd0f1e0f5444e8883030e103c4e183e705e5103e1158229076e42ea1f3c9bf056a27041158227270227344e283a713a61ff43c783d5113a21042bf43238a9e061c19094ae830f0c844e289d9081e25ec1d58187137e29dc45088991092223c11a89d1131e270c1e1922b14320ae61748ed0846b27140ca855507b9061e4ec840f12f60c841158943030e0c4c508830e830f2764207897b12860c844e983af1386288c18289c526ba227449887fd0456089c0c389c127020d8c4e689d507ce266a0c3c9c526ba22644478c1d24561d7c0c9889b120a2284424889d11120eac3fe894f043e0ae415d815d030e04fc2ab81c50f26363c04b930f129a21b43858815046a0c8a0c3c9c526ba2284424889d1082430c0c3854f0aaa274427584f1098e0fec4e6851d1391288e4e2935d1146288a4a1c9c50456089c19f835f069229844ea440f864208ac207833f0f1e2afc4df478f94b22712207c40f114223dc4ec89c514e2270c1cf832113a61ff4876857d0a9e15444e88c130a3627244e683fb2685103e4ec89c514e2270c1cf92c113a50c864e28a5113b20c841d5839f12f629c44e1432193a6294419089d90d9227143fe840f12f629c41dd89c3148e1d7c3c7894311464b04115833f02a2) (ReplayFast.packedGroup 6 0xabc358c66114b90fa62ab898286fb155c53a43418aaa47ca134c89f1226228441b8187045250fc35890ee84c31d5c3ae875f27a906461cd8190838f0dec130837c83230d048da416782ce061c0e38191134a1d6c1578a5d11d226da0c8c1c70322059c13481b326222504157818714ba18e44aa8a05147619ac3f7884b0aaa0fa2425c0fd0aae31d4425916524ea00cc67088cc92ab297431c914f113e244c44d89050fe608a44b485570eba1d7c50a8a13056a24b42ad8f2c9283059c13481b32622071c0c38a49055e297454588e98c7245a2134c1c702ce061c06a82691492286c4cb82af14ba2a2c31c866b284e27c41cd947c84d3071c06a816704d24c444748a050746509c4f048e987520e7c4744269838e16542ce8269091b12cc80c4269844e044ca2d41c782ce061c147822905620f9c32c828d0166071c4c1899712aa26020e3c167030e0a3c15883e70cb24c443418191038e09a41908ecf24ea3f94322426982ce071c0c3828f05620f9c98885530919071e0b38187051e0ac41f389412622089c13489b500d6071a4dac18712ca03945028193051e08a41588659051a02cc080883120aa241453d426982ce061c14782b107ce08a432c828d01664c440c89535136a0c84312809f24ea3f9c1344941a62226944de89a1136a25e223ec1110519071e34f945a8323059c0c881c72622061c147847d0a9e250415880d1247606944e2839f0736509c4f849c594361544509494187ce4c4223ec1c7045211f4157898b0ffe061c0598941073e46ec4b04941830e46ec4bb447d838e1d6c0c3828f05624c44068837908fa286c1d488e9a84e277223ec39f07362a0c23e89f08eb726f41cf89a088fb1ffc1cf876522ae23a447188a311de23e42bc8a471405071e9888a49140a0e8c3f881c713c211f4a134379834a158c91d41918322059c1bc8a49130628143ad81c7830e0a3c2a78551146606941f381c68eb729243f8875f045211f41468639209a250444b91571466157c765447d830e02cc06891bb12c90de60c8816708fa286c4cb90ed226a227c48988990ffe26f40c382290a9e0de4059828d0eb618e4157924115150de63ff8187079608ac1138229138a3ef470f8e251c4e08bc14983791406274447e49c58ffe061c068916d12ed11f60c8816708fa03740598187130203544aacc0712b111f60c887f307b2227c489818704520a3431c847d0cb249044c8447d84520a340c890ed08fa153c11582271f7a07b43ad923b12aa0cd419e871712b705441b74955834a061c1138955045e11e478e49558aa227f23adc229051a061c147801d044e00541588697149511f60c3828f12f2256c10d83e70561071e91d82b08323059c0c3821f03664c4423e8a7303e6064c0c8818f140a26844aa914f0aae429c44e88a11132226c441884920b224140e387c30eb61d6414d8299045e08cc118826913ea21b47ed89c5148e205442a833f13ba1b4c0a182f6838f1fcc1158229233e1e4431c86c9051a02cc0e3813714c129ce0b381b3262211f453988a11282453c53d905511e246a253dc229140a1d7c3f892230d6225a2539c8f7235211f2530c31313ba0ae615c8e9a936b155c4da4a5d830e0a3c1148a0995860a324dad14f113624143f981930452561c358917288fb059c0d99311149211f4876448da1da292223eca490456089c23e8a03270229e489a88a111a6061ca1b91b30a2e29b42548a5c88fb29244de8187044e08bc1a38f1d07a6226482c910314da154c2328a8282cf08ac114898f07220e3c5048757031a068c0b38a49137a280c5418997068e11f453d85530a6d11f60c38167137a2824501822f149208ac114838f0346265c4c78a8306e2089c22c847d14a20e9c4f8855314ee39fc2468ff312124c4c73a84e12a8114d63128fe288fb059c4de8a091406061c11782271ce6059c4de8a09140608a40c3822f044e39b40b38a49045608a41c781a3132e0e9c4f889bd1412280c1448187045e0d1c23e82271c0a39c474281b90612390223ec37120ea21ac43d886d1056059c11589bd1412280c1448459030e08bc1138e6f1c0a3fb45424167845608a41c781a31412061c4da8a6114e608bc23e8983068e08ac1148391071e068c4c187f314f6263c4c68a0914e6081c0c687570faa29d429a84b907b6227444481670a22262253dc8e91146432253ac5511319123611382291cda41d473c447d830e08ac114838f034626d45308a0914e608bc1b8822714ea29ec1468a8108fa39b473c8e0520ea21b4246882b1cea00d4542c187051e089c1148659056203f494880bd01323c52540c2290756263c5198555030e08ac1c781a314c22824539822f044e39fa53dc28914ef089c7414a75931e0eac5198555045218e41468227091239fa539c9f7075625fa530c9a5075625e24dac18714c2294411789b494c308ac114838f03460e443ab8a09131e27dc4fe8a6112fd26d61158229071e068c1c88757131e26944da897914c31554a9a86b1233d29461138e72941308ac113822907220e3c3ea937492b7153c2a889b5034a4b5a358c6390ba302cc146432184523a2a18ec5f91b61098613085d0830f061c155832112b60c8418e943713490c8618e86b1141217a434f9437063a061c1908a27224a28ea504c31d0d62089c5289465067e)) (q (ReplayFast.packedGroup 6 0x98438190e120510a5619f81010732061c10f87250c32254c4fb8a0312fe27d44ff91350ffe155c9bc875f0cd6146c44c919f165a224491e861f0c7a1a948d04293830e08c408083bb077a08bc1cc85950b3a0a4c308861913ee280c8ae897e8527061c14789bd05610a4614889c10462061c117828f044e0ac40899465052627dc50f83630d610a4e0c389930526089ca32822f052a0d8c0c38993052604041cc86b114aa295c2fb92be8d6326fc0408db0852b04041cc89fb28b227fa148c9c10462061c1178101044e0a54a32899305260a441de83bb075e0abc19f8187079608ac113895f27020d8c4b58a2d1492290c358826102be1fb4a12496b82020e640c383d3114220dc4b5897713323f2a4b5c7f3064625bc4b5895922f625d24afc9f71406257c3f98322938316542ce88ca8c3308ac113836314150a5600e8015055e0222118c227045618649c08231067e061c14a8a2d13820abc51d87fb139a057c8c4857d04a6442a4e0c231052a089c1158619270225940c380e5145a0cfc4e6807b02be2ae40c4429584620a5430c822704564e0419f810107320f4c4508837030e270403d8fca938304041cc896f1343146ca1b429582020e64a1b8227045618649c082af28de04041cc8231067e0f4c44f8913030e033c2fc84b305291e3e0808399286d18661b28231830e08bc3c789db04620d444fb42318f1e061c117861912be254c4ed8101050e2684118822b003a087c1138229002a2704a319465011227144bf8ebd1d123a647048097016e0fec75783f91016229c15b8808938b061c4af80e502020f044fb811d140527060c3828f249918663c78187045e27dc4ed8351044e26cc080839913ee0abc4ff87fd07aa227c48981870cd618624dec22713651e3e115822714161e3c4dac2af2a3e26ce08994648f1f08ac1138015003a0214a32859514161e3a4d0c2850201264e1138229131b513c6ce42c38d660b0a4c3c2151a6e094468b4969841628aa4aac22b044e559231fc5910c7d033e33580ce928300d41f948f98ed64d321bac71106e923a61b1930690e71ffc2be454b8ed6152a425c7ff28910ece1d9948a908b049ca8940f1802e0a3c0c380f08eb7359427846fd8fe246fa31fc59927b50fae1128c3887cf145c1f543758b324e7a1aec52326c90d2e11192a2863f0e6ca1142958a36293a141c5512285059e2d9863e8203040414180d102ce08a4535428384d20f9c0804269830e067614782b082030a54114816714d608ac1148167217606740808283030e02cc18f839d074e28544ee866b01aa270414482691af20d2c2a786ed142d0c7e088819d045608a40b390bb13020e6c4be81870202264433580b30506270414482691af20d2c2a786ed13250406141819d020208ac11481672176061c32b82af051a2704059829506ba26044bc8373045e0d1c47c889d1132222482c831f0f8a24aa1aec187073a268447c831b914220dc87742958452059c141819d020208ac85d8187044e28144d28373045e39ba141c19d045608a40b390bb030e0f2c1138283052a195c15789f713062814358896527020e840728a2d13c22114523831b06c6290c0af92e68637059c11593d1061a0c3c271911c85070674080822b0452059c85d81870796089c3ff8283063626044bf899106ea0e6c335897d148e4dbc47788fb11fa228c37e93cd21910c6e115822902ce42ec0ce82830ffe061c1ce83a713ea28544ee866b148e0c6c31c918e863708ac1148167217606741ce83a713ba291c146831b0a9e529218dc0b3030e285411582271af21df44e0833f021a282c4d0951f28c90a0e11481670cae067411590bb044e0a0c4c0897f12f20e6c422897d148e1df419f835d1416264a141c22902ce195c0ce822b21760e741d389f51342277442288e9148e0a0a0cec22b0452059c85d819d063627d44bf89f70ffe0a544018657051a02cca22854f0aa61ed43b589fc863708ac11481672176061c113831b0eb6268218dc2271ce604041158e9b030e08bc148829307960ddc18d87ff13491d6e1178e7286431c5ca51419d845608a40b390bb064206343588661051a02cc06a9135114220dc3ad898112b206748a0898d227e261a3adc18d045608a40b390bb032606544b08a13228244fc50646b1940a064c4c14321830e0404190829114a10c86115822902ce42ec1908981140a1ffc330828d016621148b943218456089c0b3818707960a3c11483210eb60ac432b828d01662114358881902ae0cf42b3911c908b059c0c3828f045616742a7911d0f6e4efc37b92d08eb7059c33082af02ce061c1e5822b0b2a089c2ce8229051a02cc086945b0c22282c38b904f067a1edc0ab854f10321ac64228899038a44d44c1432182ce1d6c4d287ff12f2059c0c383cb051e08ac1138229056244d432b88a1051a07ec0598157288a0cf42a7911c8203040414a8167030e08a4157865712ca0a34059917f0956289a080c101045608a40b390bb030e0c841ce8295055e195c4e0828d016645fc2558986852b1ac40b34101845608a40b390bb109628140c3828f056208ac1148167217626840c3896101ca195c14680b310e60a5411789f511d2228441b807b020123a61158227219254b419f8a0b142d21ce0c3896101ca21cc41b8101096226ca425c1670eb7) (q (ReplayFast.packedGroup 6 0x45dc22c889b12ee15444b881a5131e151c4b084c7144648f2006c97d1322040400683c114d900360c3810107321ffc8b69135114220dc7e5802d1132416446990ed286e19bc8d99177235e440c04c800d0a5e22d2006c433009a0f8c0808399226a228c44c87ff030e03941e5821f0f9213ec49c88bd116e00344639275033205e440c499182020f04524497d830e039408083990fe22684a1b913521da228444c8551106e234c82c8fcb116a0c8c4d748b5a36645dc8d79103086649d446288b512e7146c49c46a58d4a264451d8a6511362a2c0808399030e50dc89a90ed1142153c2a888d314fa46cc0d284590a8e131ca37489b87820402352c18712e6299408083990d4a2a2c51d87ff286e44d4876916d1142153c059883711a619847e591b322ee10cc22c8a1914a91a9608083990aae43b451d434b830e19bc4be89f102020e641e583c313c20dc44c787f3229e27b4450889911361d742aa919d112e234c82c88fd120a1e442d8914522ee46bc2e786a50695268600a89a4933319ac49d49938426085c034495f8ac606944af498980ca490a4bfc60b0c0a0a524bac1af0eee0ebc9d7496b899a139a069c21b01a615a433881e692bf086c878495585b23eda4a9c8fb114652fa4a8c22d2136176c499494781ee00a249fc5670f6d24962a88ba89223035c06482b691cb131c8fb855d277122460ca90fb11ca4d7243dc1952a611c6628691e90e320b5a43bc59d0bb61764034802890d71f743e7874c8dd30f040f640558bb6089c02a45dd8bba52e200bc0170dd1218e00b95749087005ca0e4829802e53f23c7c0172a211c0e00b94f288e3005c23846e3802e53c20d6c01703591ac600b94d68ce3005c6124619802e530a304c017294116a600b94ce8b4b005ca6a457f802e45e229cc0170c110fa600b86e286ef005c917419f802e067a1b3c01721090d1e00b91c2818b005c0624343802e19c217ac01720dd0b0e00b90528577005c7e742b7802e3f42014c01700510a5600b85a8852315a48f642338a4a07f2118d3551c3903a60af87ff14a50226360853909a1015600b90070c6653f200ec9470f0a20a4416890312221b6c2c2893e802b0404044801d062e00541838364804b040420783c11301005600e831701120db400e83170112040400a83bb06c90056044823100aa04040128227002a558c720407199ba21e468140558462089c1a18e850e4a08c411582271cde00740ae8089067e040414282870462061c10f8227045204643548e6d1c0a3a0c04b80330b621b644908929124a235c457890b20f2337473a8e7f09a639f473d817d07ca495412b880909ea218c0748054803b0a54113810104620a14702823302020224118829106ca2554113822b27020a1403882bb003a040411582271cde390408c82b7248a089c1158e6f045239b42d2802506e2263c92f84d110d639ec43d82c2856f089c7208033045239b40d992e309be4bc473a401d81120aec3a386c906ca25540ab822704564e041188025002a04dc0aa84e309ba1bac27281b3003a00d473a401d8202022419f8399068e00741e98a49139a1e0c91b401d8202022419f82310732007400a889d1142220c17a82b7256e264a15bc1870796087c113809725e22f6c9308f1f056e0ddc41183e5281207ea1a3c231044e08a478b92f11db50d0e1138e85057f08ac113933a85770404044836512aa0a1411882bf06860aec0a089830ad24b8a1a1c101044e08ac1b29381145a0cfc0128015026e05541e089cd14924ba43c28f22857f0404044836512aa055c113822b27020cfc14282310732061c1e9889d1132210482c91030686297c15f8137030628dc040896f095e293a15fc10107320f4c44c888f057605044c48a7107824b8c2af8a0f14f2153c15f8a6e868704041cc89a0857f1d7c81d8b2c8577089c720407184660404044823105220d944aa8157044e08ac9c0833f073227844f483d3113a210415d8071026e15fa15dc23102020e6404489e1067e089c3a3851b1086271c790407184620224119829102020e644f0833f07a62274430895101120cfc118822b043e089c1148e6d1cde39047428257012e00cc08c8071186a0afa148c72502020a1c115822705ba0c141838a77052239ba14ac23102020a1c53b423381120cfc1198a43057622744308231044e095c14a8e7c857704041cc83d2852b022419f8231030e0a3c44e889910c2416412c9103087a29a452b84af052712c415842919c823a1408c86a90b6221da119c10101120cfc1188399044e08cc4fb83670ff20f54183889d10c2096412b8e850e56271a119c231044e08cc5238e7c84670dbc044c227011226d40448231044e39c41b0801d044e00544ba808500f6366a044c22b044e282c044823306b627da044c231044e39c4044810106860d1c4b289e1077a0eec52482271366061c1578a3b0cd617a41f492c6811304041438231045600741138229002a03f411982931cda39bc741829501121154229844d29323a0473a82911ced0a5611380fd030e0a3c9269464852704041428231044e3812148c5c907c249e44538ff308fe0aec92f42338462089c7384231846212c41484231846204041de83bb075e0a4c0c38233045e0a541b6822704564e040c383cb148e1e3c51d8a491306290c516866b0fea) (ReplayFast.packedGroup 6 0x1c9468188a5850e34fa326c4b124f9186e67e901282cf0fbc3f1810d045a089c3f387d90fa2254449984dd0d7216e43a38cf119f234c414a86fb1b2a10ac452861b0c9a1dec34188ab1a7e242c0b347e3821a08b42a787e70fb21f442738951126616e43a38615096236522ffc1bb21b908169708472821b342c08688d51a62081469087e31a723584692842b0b5e0fc445388b312e5081608688d51ac2349410284d91a5a13d445e84311a7211d43a385ff1a5122f62b8856f195a11d445e48d5840a335c69888d51a4213944b2c17d19e123566988cd71a160434102857111aa243e69c87472429235667e88d50a4a341a448c7472a8d20e62b8857329e91f8e1028747021a551a2ffc5211071085e6a385710ae6356c6aa843d255e336a086c217021908ee0058964821b08143f18725047634e467e8d0b07f610a46908d310b5e0fc445388a9116620342ff88d5112233c400584dd007633a4696810d091a021402e8d2491230fec2a78137112213a496a8d7e91230fec214889125aa243a4acc55115f9243e2a78d211a263e3c2d783f1006e41823f1c20504261f7c1b782fd12b1085e25884b30fc6085c487493985520ac246ec7471ff522461fd84290a9e33c46908d2d1f1e046c41fc037147e051211dc3fb085208142a785710ade08ec658811719e2348401b88a5116220fc44882dd060e3e3c0a248918fbe084c2a783fb047613a496a833d040a1d1c1b4423b91220a2411d4891840a13741fd84291a1634fc6908d2d1a6216cc1f888a71166190624688911a49123627a89388477081426e83fb0852112c2468d0b1a7e34946908ce91a5a34c483c84f50475123610283090e8e16e434b904f0b32198437d420591ba25c410286410b6e153c43a8599091923764bb897111ba101410286410b6e153c2b9800d12f24c944c9828908f212dc273887508524b5409485990d4618443928217041a0a0414380b1005200ac6a18d211a263474173904292f3190434b820492ef40dc4b8c4830c81255e2b7857111364ac469648dd9a4a22441024541a9d600242a046418c821f443ec854f0f5e08142b8856f1a86342c69f8cf10b6225c4110878512de255c69488dd07c6213445788911a4a25dc69084db1a5a22f469884f5198d25de1f8842b1a6122462b885730bb222424abcd431a7e1e144b885b112ae349422592d292af25bc110895692cb0a146744641840a04dc6a18d0b1a7e16c4110878512de25143208d2912ca34944abc3e112ad25962a793b725a519066a18945044234fc46e8640928b1a9c35489651a5923762b885730b86174c69288918896107a320c3e312de350c2d8884d10a623744908641128a34b496a889092df187430f8d2925ba343a4b6c4b909d5103e354840e8f931b6c2c2902c840b34e4102848512da33c43e48cfd1a8625bc4b88d2107be09fc1448d0f212a34fa4b8c6a30d4e33dc696496f8f120a1468e496d9a42350c2a7813709de257496a88b11a2620fc47682851f1d08162a787d90fa215c4102820d0fbe15bc43483fb19d2002c09b81e709061ebc3a58cb71a6121a62a78d431a4233a4005813710d213bc4b2d2d51a25258654f855115351b4e3698b4692bb16bc98b4959867a0db24abc5d32055245628d85231965243e158890984fa0aa246ac25319ad22f6694852b1a5922d60af9236913733c4448ca991a8521d6a8584f0907315c42b7852b1a991f262d68d428eff1a9c3548d5725aa3522393c5670dd642ca38cc0dd03d91bb63f8918a8da75014597465b8cc21bb2327c64f0cb616a2366c01120d11a9601c91c08b9f4cdc8f4452f8a36330a27ec51b19450c6635485b10f0e187c36d89211fe6419c18c44fb824e559a207c5b50f0a204c1fc42db85b60b5c18092a886fb1c640b5850e869716e43a3906c827b227c48987ef0cd64634920813d0d190d064119260857f1c543a7402590ae20346868317004909a60ca8340801b0034255826884c31fec346421f81ca43d20fdc5551121067607287fb0cd62354467887510722454839829b020e0414920868d005a187c2d586471212243c7f988571056497c6869261032654e20bcc68d0b56050e93a8ff71fd504f631e866b01ca1fec1e588a1113223dc41b905926de15ec083810520e60a6c3bf802d087a094c04b85cb11fa1c9c8ca4025a4ba17fa006c00d030e1a0c0ce400d8d4a00340bc8143004a07ec0c380e502020e641e58957144e2814337898f081e0ebc5198a49069606542a991a90fe2098409e921683f704041cc81870ffe43b489a916d0a9e155c2a988a10166234c0fd8a0d1436284c8d988030cae1dac47c8459091e13642a241fb931e103c541402582020e644c08025131e265c4c1837d21d904f6a0d91e511de21ecac4861d11fa1b4c09e414382f200344ac81fb12c104f636682bf08ba050c09e85cf28f107ee4c789710aa606540808399081e0ebc4b2897712ba1ffc82091e505de56220bcc00d02020e640c383cb043e25644b6819301d62594a1b913521da22842a785570aa6234c0fd897712e246cc8bb84fd0ed611640bc421f801a26840c380e502020e64a1b913521da228444c883711a64164083801512f226bc2a988b482f31514263896e801b04041cc8187001a25b44b2866f0ffe50dc89a90ed114222642a788d32366)))) (q (q (ReplayFast.packedGroup 6 0x1dfe0cb8571067e4d74606461b842e1f443ef86f312a21d2a106c8751ab6083410b8429220d083610687d10ae21f7c30d92150efe1d3a44dc5990b22184a3bfc33f1135186e10682170fa21f7c30d84550e951cb628d8c208c37085c22a861a8db315c42b9852e8c3708346af877f032e15c42b98d390b5a1cac36c8923101a186c297820d1abe34e439582170ae21cb40898ae28e5b085c035810d01ce43d2106c20d1a41085e66b8d310302085a320c9452895085e6988cd71a32085c45286410e5205f467883091a851ca60cb82328a3f0654ac442179a3222943208197046634644b282fb026e251410b8197021a34d4270872d1a2634840188b1d2086229c395872911ae3efc28f9254921f0a7414648b98b221842396c10d1a6a34b426b8cf08c831c943208747042e065c6a18945117233c4a2f872d1a4122e64a28217032e512c2288d208c831f443ef86410e95229610b889b821a15c449e88698a3631ea10bc10d1a6a10cc240821690730024a8a44fb9b2a0cf2145c119107d08ee6ca84b12171077e8a882ad1b29065e0cb8d311136421c67841978476077c0cb82dd021a34d409b81e112ee344c69284fb114908ee698828b10d2043469a8d43128a34b427a88391a4208ec45c88db0986046c2708cf0847734c444d8cd708660a2c69681971a2608ec16e848d2566342a41ccd311136335c219828b1a5a13d40cb8d1310d2350c4a281df04760b740868d35163a229c45988d7091a541c7d28d0b1a7233c468881e112ed085e21482171a7220e466f84391aa9229667489710015226e14588691136077c0cb82dd021a34d40f0803b10de344a44dc4ed10eb04342408d3490d3077c11d82dd021a34d426a87ad10d221d4106889b069634e44998d2d1a62348401b85af07ee229c459848d1a4a35ac843489b832e344a43ac10d1a6a137c214823b0ae234c44878217885210dc10b420d821a137c69a41df83be21d41068d3912660a2c0868d350ae215cc69688691a62137c6908037086e16bc1fb88a7116612349728d2490eb335c69881df0c83043469a84e312c908360ef823b032e0b740868d351a26159c1a541df9a8634740cb82dd021a34d41788d1319e2049c106800b19d2077c9d9420d913634841788cf1032e344c11d8d3110ea229c45986411a16176c192909d041921d62da81971a260b740868d350ae62c7466b803b089e21bc69281df085633a43ecc03507ed19066988875113634842b9820d089e3494215848c841b335c43a889b1a420bc467881971a2608ec16e87d9041a34c458e88a7116619046858325212635ec8f5464199ae10e4320489b85e21cb467848759a5a0a2e0868d350972135426b895684770a2c68c4197832e0b9c17288691a85065e15981971afe0a2c11d8d188d6710cc43a423b832e04dc1598225021a34d411d8d39113613544998d311a5a1acc4bc90871a4a043469a84d51a5a0f9467e85710ae629fc9578d21085200dc2d783f7114e214c4b788a492f310c443a423b826e0acc11d41979a3a065c678423b91ba226a0cbc10d1a6a138c11d8d4303c2135c16e8d2d1a620a1467484e11a4216d401a897712e2065c6924977801e476a396c10d09c234d20cbc42b032e3efa145c35712ee1cb40868d351a860a2c67c84d71a5a0cfc3e885710fbe34c43a784f50e5e2efa4bbc86902fe34c2434c10d187a34d2145c28b1a6205fc678472d9a860bbc678428b867e1f7c14587d10e9e0cfc3ef8213045a0cec7e1428b821a47120b3cc0f0aa23052086c72d1a420fec145810d0fa215c43ef875302cd1cb63968037051634e42d78d31086e25e41f8472d851634e42d7902707de25dc499872d10d125de0868d19051634e42d79027115220344bb4979821a3464454880d051634e40058ce90e5a25de94d8d308e5b043468c88ad12060a2c69c89331a861cb44a28d03091634fa4b9c5570aa22c5a4b8c5710ae625ca145cd31051625c422a818119ad25ce2ec842692e3043468c495182264c92145c10d0516346243ac4f5091a4a0c92a428b90720a2c6988951021a1f7c109833b0fa215c490a874f24661bcc27288750ae215bc7b383450a3631324a8cd3102fe06048838cd291ab121427448cb855e023245ec6970c2d21d6692842b1a410a2e2ed828b11951f9e1ab8353172d0a2e2dc828a8fc700ec0aa464d939e0f0a145c54f0b2216ec43a4167a42a34c208bc5db0c25043608b8d21021a34c445e8cf108060fec67f9086822f045c326810d045a153c1f784f110ea1a8c6a18cf91a6216d421583f1115a240c36d87891a3a0c1414541178c9a0434116854f0fce1f643e88951126616e43a3861508520fec3f18d2109ba333c0b38cf1022e0c1c7c7883e8c9b043411687e70fb21f4432688d50d9225444998fe10e8e34841fd861491ab19342a78d21117a13ac25c8956917b34c4086822d19f20fec26d8d051a5a335c27a84331179193616e83ef0fc6059c6a1828b25aa344c1738d1c8517043411683ef0a9e059c43a8cf91a6210ac6a185b507e222b448186a30c9a235469c88690e56340c1458d3e91ab043411683ef0a9e21d42c88cf91a6210ac6a185b507e222b448186a311aa3652326c10d045a0fbc2a7816710ea33e4698842b1a8616d41f888a9101a22b448186a30d06186c69c864d11ab) (ReplayFast.packedGroup 6 0x39ca694cead1d9a09546d14d259d5a39cc1288ecc8dc71f543714d21842a345c1278cd49a3b525c3214d19a0ca3702689c71b0bcd343e9f58d0e9a2308b41238571842a15c2687d1610685342e9798d0a884b4cdc2ec938f0849342e99b9229083d173e2e79380859f0b2c1678364937f26fc5a385531971341ea6584d92aad34165d7855715ed33fe10380b1057533f601a91cb128133e61ca81a713a20e4267bcba3069a3122298c5af0a6217f2678c51b178133ae11791028a2b1454a738294811700dc6fe403d807a022a538d389052a1c7453847b1879a083200bc101002e1ec2674c6eb2981085e10b812d09d9338619d958b0679337e15d836c99b70c048364cd79e4a3cc46be8e5c99a73d4c1b74ccf86c20d6c59c4ccb882a00a2663c52525d933161b0835b190126a61f089a8998750dc5cb4cb7a1ae2e5a63ac6f32199315e402874b0fc2315a5d3c51b174d319ea1b8ba298af20143a584490faa1f4262ad51b242931369c6841f25e648a261ed381271a47a261cd21527f24e349c04c359e0609546d64089811213b2612c0690ce130863ef86c3062529a638d833894c329a45304c1d8c521de2603c71b06792f8631b829497b7146c5cd4bbf8eea1dc44bf4a2b8bb60b045154bb38fea1ce25bdc5b527ca3c4a536c5b90f3621d21cbc3970ee229b25a8c7df0fd213b25a7c7dd0f9e1d3a53bc5d929cd0dfe1e6821306fe29da371c6370dc52d260a58028962f3d440be8dc695c71f545714b098b521d2a57ec557283d2b8e31b871a958749ac2774abf8256274255cc77726952a6e2f382949533069c106812b072d2a363ef91f49517002c2124a8985820912543c21b03cd1e9e3ce87a6950b3afc74c82e91c8d2a0e19d833d05f20dba387c71706c61c3a540c8010ed129fe1a48b8694fb15c41254a7b865a084a1bec1ef06f929e63148a778ee20a52267c4cf0e3a0a5253ace5327263c1a539c51b192928fe51f8ca094e3104c2f34a6fa8263632536c775052929ae1e885dd20bd28ee51d8d9902fe37ba534cdff1b0205fc6c647a78f4e084a532c567091d29866ff8d8494bf4e346ec471b8e3e1c6c14a4a5d851e061c33e867910524df252bc6310425294e9d28c1294a31cfc3a28212949f36b4781843b1db1292e21e84311b152926770872b1db928ce3618fc4830306045194145a19e0512216cdf91f1237742168de6948f16a43a64a439c7a4f5c7184a3f869e312251dc18102f639aa519c17b1cc528b640087b09457092c33882bb0419289e3ea87cb0e991466120802883b32e8428c8b9a839f07640e7820c9447519c1b742d185a20a5250dc5a905e9285e3cf87de942b3b3421d8da294270bbc7684a0fa1124a42506c21b0346079a09ac209041e04d2502d2d905aa05a43074a0390020b0c3d749ff8e0627324fec20729cd27ee139863693ef1c0c2a249f58b2e09ea4f8cc8b06923152307c7070676175c30749ed8e8e18541b7836d0bae52124f4c2b70a1d278638a939c88e7411c23949dd8a3a27744f083ab122927865cd8be12aa232424eecafb161255445a749db87020e1c14649d18d860b5a3e9c7d30fc21d3a2a1c5431399273e34993c6939b18c423948558e4e0bd21c6c38d04f518061e686010425162e80287bf256115062d8861d07c614ac35388550b16231c46d8540818f0ddc01484d1018e06b60d6846d016127167048eb90376391a4e0c2af0c2d26fe2ab8551168126f60d38028936b373c2178f6a9367511c8d449af8a46435a4a9c9532679268607980ed096d265e040921085730ae47244993898e4f4a43fc4c70ab648d2427c0f105511e4e24e85a68583018c02f820c836b04cc362887e809f16d401a86a907c2046480b82e910b6229c4569043036a419c481931b05821b6c0ae875f0fda1e4c7e389052a1a013c42749918b5a3f624c7d22902d213424c4c5b521bd23b6174931a90b723b442d891693070adc0a792e2930302ac106497d81ce19a45bd4979841a19c410c496f889a144a4b2c96512de06044b8c17d1c8d25be6d0817f1b252596a268dac92af039c7e9891323aa09824a2cbb30aa22ee2005c00b13111a9600586a480ab002c02a45dd80161772313c00b0c4d24ce005935e8a2b002c28a48a58016483a43ac00b296d1fa600594de8fbf002ca6d47d1801652ea3b4c00b29d11d5600593088e53002c7e446d980161d52361c00b0d8519060059204825b002c096434780160d1a30dc00b21a515ce00587688ae3002c84d456f801641aa17ac00b05e91256005900686ff002c81c42198016400a10bc00b1ff9084e00587e8841b002c10c41978016537c975410d8d760dfa005cd31042e25440868d350912125410984f5021a34d40cb8cf10016135c6754197841a1254215821309ea15bc69c81971a861cac320456f821a34d426a8d2c892b085c6b58d24842712541098d29021a11dc69a4495832e04343e885710fbe15cc61086d90de61d3c19f893d1909084e0868d350ae2125430d87290ace15a4452893310ea46a447788fb111e084c2b887df0ade149466281952a72315c19c82b3058a48ac63849338a4a2d42452c525199521d619f91a911f6228c9ae85710eff1494649461b841a10ac10b8197021a34d43e885710fbe186c60b85690ace2c5461691a911f6228c3bf84550ea5)) (q (ReplayFast.packedGroup 6 0x3a8c4768e528fc751846cd4347a8c2366c1f89043114e3a5c9948efa84c7044c046844d0d9a00344a884b109520ac452e82630de61b8437586ef148e0d947bb8f1500721a3c4148ea113fe1dd41468a190ad20f0a131c9510226023425882b114ba11342298df9067e39b41a38365062e1c5c8f48a810ed21fac13190b50fc6372499f942f1fd2139a131c28f095212c4226845308522544089806b276e38f43ad8d3b0a9e15a424494610d46280413e83c306e2335c53a935329ca4ce41f085c907e2229c7f9826308fe3a1a500d3b70a9e0ae466b434792a2044c0468e6d09620ac452e844d08a637e4366800d067e0d8c798821d140200ec17d83051fb20d1c493828104de06c437885a9274234d2500c113011a254473684b1056229742548725089a114c2148df900d64edc2768e3d0a9e122423b8a010e2a144ca658207041e1faca10926b062609f4154822d127a15ec47988f510c23f4c12b8aa320622e62500d46105ba0a3c3ad8d3b0b321a8c189909d073209f415480f10056013c7fa8d9b07be0fc4821894b114e22a47888e85101a28026cdcedd1d1a3b5473a85cb10a12a6e1b7836d0226023422989510562366c7b582810b810a7e146829f053a2a6a7ecc1131bf2254401d8309216e03c49be82a89fa332042fb8c7e9f9f0ea41d38b469f93327c2a88c969f8f320c2a88c7c995b32cc2a88cac9f872ae413e94fa9f4b2ebc1d58af69f1f46c4a598c1e9f132e5459485f716551b9611f86e49eef021402d8df901e21d1c006836714a20aa43198d3496a30a9485b8b509edf0ebc9bd4f6d9ace0ac46fc86cd001a00e413f82bb01e254cc1b382a89b370ac41b6800d216e366c7b5826f0e352a6e1b382a904de1c6c54d45a1877a16827b5cdf90d9a003401d90b705f60aec07891ac9bbb0a1c158800d0cbe194c38d8ddd062651a416483670bce218a7b4c0f111253d8e10b875a9ea71d2c3f4897e98df0eac6374f178cd619a45834cd79ea63c5c49e80e71815098e66b82631c353d4e78b922d21ea304278bc93d156139961938381041938ce937946b261d380617d863e8573563415c4c21984238cc0de8e009b332cac59c4c21837e06e473248439c163a6c7248ec11e2e3b2a372c227050e1b944038c2110c51b96372884283b7081c6cc41d183b6074410645a18cc216827a5c75109b253fa7a1c6f309e13cc6379823495c71f745714d578256355a796c227065625e2792c7170e953c8e0d28f229d0f3a1c74b4ea19d5220a2707ce0f1d413c8e2af8a869e3f0d645b94f1d86ae55f278bc1bb05152ad628d8ab49853146c6144f15847e27ca77fd0d716e13bc686b8c088f6304bc09587b105a918b631686310ade5482777c23f10c5295e3168a569acb086c86a418ba1c6062a3f3cd650fce0d6c6044ee58a9a3b941af93c09dcb55e45d04ee38f3639b253ec76914f93b5e28d8c849da7049ca184a37908228da754c6330c5e2942752c76906c937266fc85690fc5291e93f8a508d1f1d146e445158d1e145232ec65d148d383e2fd8e0f19393a867078b9e9d3f32ec6ba8c808f6720043d94a7f94fe33da740c895171138967408e25173d3a061b095229cff165c2c786129cf72e6c9b98b989a774e2c3ad408b806a022a027cedf1a763bb47548f131c36013c72c4e79a1ae31fa73bc1a31a9139b63ea87cb0e9522e62cc88b8971b00d404b881096c32e3c5c683e716c10226044856e9cd7435c5974e6385f613c2730c3ab18b534d600680851a6a0a524b5c55b12d6218a728c66b2871393698590ad10c538f624393b69c4f19a462e4e2586be2f2270fccc52919383e2fc85f517411bf664f86fd18c133863ea8ce09c0b20d42b84dff8e3615fa538c82127120d9c5384df98026427a6f3ce9d1c960b947604ddda16e366a6e7c9191fce49d26e4c73f0c4e20a26cdc6cd007602142bf9529267d36660ff81e48c03201430048b58a3622d243dc55310f50c661738318957f084455f49978a46265a42dc03710b50b6e35d82da932700d4978463f8b3e18fa165c77105951dce3b9899286970bf41a5416b82d64ff22b8c22d0ae128062d58a009b1f00c4a8445898226271a25fc589097d088e3359542813b088c04e4d8d8fea443a6c5d57723d11b3e3fa86ce90a30f8c42842d18e42529a0d3c1a705a1360695492b09a3b16cc7fa8d1c86870abc00683429aff49ac2764d7d89da13c42af84d09af70b9c75244079736101c5cc4d738672365c15d4a6994d2089c19a4d6b82822cba6b2c7e716e515fe6cb857e93730edc80289b89ac7302c8d98bce9ac310cc7a14d5f8a4a501a168c10105a20e526adc8210e76144420a934e9aaf04bc1064d559a0a41045cb42cb85960e426a9caf7175e0eac5cb4b959aa652741d5839d1729354e581949f15e90b3e16783909a9b48e47644c658fe6466c1eb42d184e60b441c94ac395860c4a4cac99518010c7e18f8c6498db0adc2884be1873a31b21a1c34317c13526055827a8e1b31ec5ee8c3f18f21fc4337870c9a8f13a40968cb0811302242784d45962230241d58c1e934b04041cc89ab268226926a1c2b32455133e26782128dfb0e9437e4d3f90061ed2239c473052934e61c182f9114905363eb87b4828f051c0a68028938f36b44e38f029a6b016c4f94d31a0b2440a696cda3049e) (q (ReplayFast.packedGroup 6 0x81c4c0460da1ae2cdc78b943886971834586428b89661984027828702020a04144828b207a428c2eb848708f21af486d834b06da370419e46bd8b6e4eac81e828109ce13c4094836f02a6213c15846298fee1fc43fd8ccc8bbb3b54109450981e6251a197c6271efa084a145c48705621984403804f08ae10a4143810105020a2419785bd0a1247d41b382dd05fa0c24a1485dd0c520a5423c85e50515177615883d1009e115c14381010bba218a284c6e706dd0cbe158804f08ae0a0427384f102520cbc3eb8509109e054c1b745098d820a1c08085e510c50cbe15883d10cc2201c027845705023f7c3ee86bd0a121c8c5358329065a0cbc8d64fdf809e115c15883d10cc2201c2ee862704260a9432f93991fbe0db27fdc1012476053c3384ff59d8239bc7684b2587362c927f6cd81200925e608081ed1f7a3eec0a79229048625e27f5c7cf0bcd168e3e685a2823f047c7644fe9937e51d277fc9c71dfd3f7e9ec833d02da3f025b3c66b0cd22d9a753d45b16ca2eac5cb866b22cd39be48b85b5240525ee7538e6f04a6367a0ebc5b712f507360eb81cd04193b562b886809d3b02c415b4069889601a2507ced51d3a3f7c7068e8d0c4a0dcc5074fe784a6335274fcbf1197619ac74f4bfb9e02435c0b3422397a2306c604822317f50e2e106838b0eb53f9615d833c9fc7320c5f98cbd0446314a702ce0504912f865f08c8289f71c6c27d4fe18dca3c22795cf8905613a1680a92fc8fb31f64a2044cf8f9a133a6bdc1a50a8d2b0e17d92b2910311e444046d782020b2c1c783670dad133e3ea87dd099d210e0f6908d19e520fe6bd8eca907336d478882531d091f6688c8688823f3bf47498ef3023e3a8a1f9d4710fb10a2e1548209071e210c61086e51dba022c1f98dfd0516381a1f9c3f3116220b456181b9107220fa561ce4326323952277c31309de36045614f0da4c20304748c0991e5538d604c8e90971b38547498ed91e023a8c7798b8d1df93086610808b07e622c44168e351c9e37f497a8e548c1b0eb41d0860c9af735ec7864fdd9d920b9e78382e71d453f663ea87dd0fc2133a3d8c7b105ad3e266cc87090f7138d60dc81bd1c2d38666c182551c31190e7c486429b8b09547844d8996de2bbc1ce8b709aab354c6aa4d4595a6155c54a498183560e3c1048876814f029c4c04a43824e2292445c6bb1415221e52188871b2210dc6c44887887210f471a4885911622144434a7194e237146a28f449f9f11643dc4f5d80fa43cc6094f59a1ae2e8a7abcf591eba1e247ab4c3b86b60d3461d4f4787123bea74bc7131d2d180640282af001a18044524dc1841e522467f4d45885e3d22590d41928562a52131c2631a892c7e5518a8f07562aaa1a7cb21163e0d3c59c488b9e8e222c6e04f89a03e0fda7bbc20f19fd3db610086b103cd3dae0a481c9001600a27b4cb7117120e8c5d14dd9806236824acc55712b121a62918868849f3da4127869f055a4cdc7b58f771eda376470f4f779d6e3db634f824f055a3dac5008f6924293dae402956b20fe1da46884f69849e1a7c22b8f65855a4cda127cf65049e201434f956b20fe1da478dcf1b0ea13d96127869f1d6e5194402869f0ea61c542588ba686370c6c1ed424f8d3e0ab47b284b1049e246c70f94511bb231562558db6849f093c62a891a9ecb1a7c258946528a23ada790cb9715ee2ea42a9893c9e3f282c5b64f1d9d3a0b8c7704d61861e4a6418a4a7194e235846e049b5936a3d9278dc6f316db2eb478e8b6c86ff0abc00683cd06fe1f541a186c307212cae292829f96560a7a78ac01b1a6929fe67b835b14fd3bee31987789b6f4e346db4ef79aae0b5a750c6f71dc9375e21e8dd69ceb13944c24bbb977a2bec73a8bba9d2f1f5438883429d2b17645454e758ff6147a71ec75505291f8e3f18eb69bbb1c6c19d4db79f2a107c97985e10675093e78d824f1bba36da6ccc67f1b31093e128824f1bd9377612a824f1e41370e61a8eb69a473eb46918dee9b3736b421a8ee69b3303e4154471f9f2a083c82f871f06752e9e2918ba684ef09dc7b44723842617743914d35803206c41604d1d8e360cda689d3bf2125335e2dc861098e725fc317863309291b768f48b508daf08241544387870e06c22c0c6dd0b021b5a5a4c15316912fe62a8922721ea23bc0f988e321f52eb61ab835b069a2fe25c1c2c122a12d46384935729792a6e2f19146868b494c1ab83449503146c56a49ff8a9a27fa2f1d0110e12143428785e326ad29c621c842b1b85291e38b929e9403546c1229337048e05bca7349ff9e3e2eb24bdc5d90c250d161a28b828fc725ec6d6475b9aae0b62372cb9516523e242fb829e8c1b146c6394347977e0e4214fcd9918c60e9465042639f9e320c1d68b2e809f013c1e7836506da1bcc02783cf06da044c3f083d1011a1834158404f84c60dbc02786f90dce0bf47fd957106da044c046844d001a254425882b11eda0a7c1b3865310c61b94689404f84c6044c046804f09622a6a027c26306da0dbc089808d08a613c42a784ed05ba11348f48317085237e4006895100d612c46ee875b1a76159c2448477056251849b086a30b3e1af4189933f100e0a3c1cc827d010a2d4401583470fc60fc402788a71a3a419c7fb89ff14e24a4c2fb91011dee4a1c74a49ff9e0e) (ReplayFast.packedGroup 6 0x4043c747958fae34e200bc801002d1836332866710a514562a98bc489170a04144848709160fec2738077061e1b149db81530cbe194c00684a908f2142c95887bf1ac2342c81e90b70f29142e67f860c8917121c140800d05620fec03b8ee51d6e0f4427393b70cbe194c330880709162d54007803b1022142c26485151292250a5aac2331f6e1b146c08cf2953b2d545ad8a9d17f22d5a245c48b090611e49db85a509ce05547dd8fbd161a3934119858b1f6d342e7bb8ddc8e370b2438d833b12870d9c4a14c4186be310267fc207041e3a7267ac3fb00ed33be04b92612102099a670c0dd284d31960088cf4985b053c0a48028984b397c79e81bb1c51300e06d804497f73ddc19c412f85ae0b54097908e94273eec7de8c2503d50bb65fd82ed14263922176c2ed05d6396a5fdcead1d7e0bc47234bf78f9a3f625f0c35b17c929e653c8394958b355c1694a9f88261432549d3fb15262b141ce8a9e9777417c2d382a8946f1ff41ed8323113a07d451b497392e630b259fc48300ed2c360d080b095e7148c28d8b3e836b1c243dc81b494d73b4c69d49ab802a26aa1c0c3810785186e0ea81cb0c35297e69981bb19dd283e1948383042527f61e682d2931f1b4c1454979858a33841c84947a702342a4a0c4e70b4a1342443c1d31ed521d62928bf6908715a47de483f8f2e1e7c43a45a5a82e13c20f2c5a503c920460b8860d20211e5622b84e70b4e142e285860c8f032f342ab8b008e6b1fdc39a476f8b324ac44c74723806200dc6c946e98192035c01446d3807e4ecc4378125071d1b066018c09073a2c4235ec8b518190e6e1cd8af28d1f013440846878ad61ba2306d0ad0992218a0f2c2090402079229dd07723e90e2e1938329071625a410644ef8da62f847308371074a1b4a1d1cc7f197a0eac5a1434b8cd219ac62e8f1707562fd2197c4051add0c7e7668ec90e563b42167c3a3073629ca145c76f161a279418f4217a09232aa03bc0770852013c10b81d72665085e14482870502013c330828b00ee10a41a582ab09de121c10b94271ba61bcc7a18e6d0a760bec1c8421786ca0a241438281009e0a2c03b842906960aac08a810b0cc213bc24384ad0202197c32985a91ba60f3c31c833f042e1d14370868f065e0b3c4218978865f0f3c8f481710b9e0e2c19742cf885227744e38a6b1dfd085e44383cf020216a410b8e6d1612139c3f582cf05223ef49a842cf867e14ec95482cf09a247a42028687037e148c3064687a8ea1e5229dcb950a46271a277c42909de16dc08b44efa66e4db20dad337048a524402f84a680ef01dc1458661009e0a1c14082890c720cfc0da87470b6e075c44d8613022e121c23c834b09ce13c415584ad022a04a42778363284e0bec0a98fe30d7a14ec59486d30aae20fa29dc4f1026e3b2c76889bf0f024d1436044ef8a760d9407e810123d24fd40638e0b1d8200ac3438940836b01dc1458661009e0a1c0808281051218e419f865f0ca6121c23c834b055612b408a810b036a1bcc1b1942709de0dd49a2924710c6251c54485e513f913be1b18fe30de60cfc277813705f604047368b0907221fac3918b290d8220fa391cecb0d83155c45a8b3e836b0aac14381010516197c32985a90cc2013c14082890c720cfc29d81b51d4d14ee7c791ed04c506d61168215266e03f40808639067e06d436487450d1e17743ab836523d20c941958979041a098c391853b026e212c3608995916a31ea360d0d707e7319448a41b59cda139c0da83911f1e382c76080351c163b041f98687916220b405e92911d210d2e23c828702020a0425b82b11e5636643dc823f228e4e1c431407785161c94330804f050e040414082890c720cfc1a586f3132a17a4302844b1e62121c23c84b310c625ac27384f105621a8c1658e0127121b0409b83d10ade198c03b8b2910961a1c45a8d7515fa325203bcec91d9601dc4ac8cf080ef0b746d18ed100f601dc8218a0e932b0a2c1a583630de6013c140845726fa1c2424384b309ce13c4158812902a6213a41fc93d1c4e44323cac57b127a55fa1a5c4b306951dc649e8b708edf27944ca8b0c86971dbc1458661009e0a1c0808281051218e424382b10cbe194c23c83d10ee21d1c3a4860512fe112c273896b0d464e2436287e9068e198c15383650e4a040419f91ad1f7a33fc015834b17f630a48868d7502cd0d2e7ee883f0696382c7608941116220b478685571fe91dc652e82a901be08241078fbb06ca04042d4833f1b160cf42c584e709d2151c36481370ee22c844258a5f14d62dc45be879515dd29ae53590d715ea0eb45d14a6b97b60ea46784a5f929e51d40df88b506462cca3b8d45b109622d45dd476f896608b410a828b009e0a1c08082b1054a197c3298487095216a43b784570e8e1d247a984e68edf1c24ab085a685170a2c330804f050e040414082890c720dbc32f8653090e11e4a13876f055612b41b6871b1b820cfc3b8898185fa398a3b8c61718720cf452f89808edf1dbc14584b708f20a04795476f851612dc1b78289050e509c23c84870ca6197c330804f02020a041e7871b100e185c1588d990cfe1ee411f8213080a218c3b8876f14d6374c5ca8997165129ae30b89bf1fc23b2a4c0cd551d3e3c0c2fb8e78928f3fa46aa472384c626fc76546bd871e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cec2658cca80ef037403b45a384fe24e227cc7cd09f114e60808a2c80ef0f0403b85b70b7252a203bc539078215ac3438fbb1f7a053c0a4807702263fec00c88770c2241446994077878215ac78f8f470dd652a42d1807724653d1e34383c10ad605240a78fbd1f7614e430b8611008e0a34158826d241621da78fc4850d0e1394a584f11855a4542399c7f90e6514e62b585388c13195c78645398cae200c1e081010f6a182429c95469e1b0f04a544ef78a7e1ee2777c5bb022d284e0808a128f5f289c3d74e3da4c230c4a8747319d725254784472faabe1cc43978f1095d34c7c74d4a179e4a0d923d8c1af15722f4c10641eb83ce0c140f546918a4a2ba21c5c38b0f61192e40185b90f2e192c3488a171c793bae3538009000243f48134edd83de48d48f84ed59ee61e147ba4ea789de4104ac84dc58c823712376c52310e507de3f886ed03ee48c274fc8f503ea449a0a2c6a9023205120fbc1f503e207dc8fc451d82be1474a3f4d8d8ff6445c6c64e9d88a2184a748c44b236d3a066cb83370d760a5273cc3cf123528b630c8a2c9cc73c7c77247d38de61f4a730c3bb284d058e01a81631855397e1ab81888f9f033c88c91348dfb1bf459b414d8f9e05325e0ce5f0aae154c5e084c7178d397e57d8b03098e256234dc7490d36185a72bc2e9263901de32b80769c9b10642894de5887210ac6f24e29865a091a59fc69900ed196632c8b3e8f7b094c3de477d8efa2e7a43ccaf51d022e8a2eec7850b0221e4800438782220db42ee8313058e0b141938329055e0a34155810b022a43dc10680ab100e1edca588561070d2d162928b448bbb0cfc17c836d095a12cc61c82af1c25118e195832d041a118c2ee4e2787fe0112709cd611e05251e99b89469c23307c7b392e9182d088e157822281871f140614ddd9b6205f472b41b798fe2d0c65a81b7197937464df893c9b8b1d6c19e4dc19f063dec21e8dd09b4f1b0c7a382129b374b6c1c7401d85d200726c5ca6511f227343d74d6193a2358465b4d818b822c22698c4ad25e5342e21c84371b612c969c09229084d1b063608d0b074e2c924b4c8ef173234c45b145158a2a2c023d4c2dd078519463d48650871b1db451640ab815625a4319838c9acb0264a754d61a1ae383a2cac59d0b2a184a6add4011e252dee5bd906280cf089c033802894f3040453c45dd94ae177269dd3ed278d34e6a1b8c7e9a6b50dc64142a7854e3ae2699c10105861eca53dc2a514f504be35d812e9a17503459742cb9ffe0b2a67ac5b10c8e407c80b4c998dd624fa638c55b08da123a620c727246530966d2843d1db9308646f8a2c971b0a2ca2d4a9d8f9a1f5496f911c90271c9ca51453fa28e0aa46cc93f6840b16d440940898e8e0222098c477196102b609880ad0a7e081236acafd153916b62d686d4961b2c3478785b11e212c362d685ab1e252bf64b98db108663baa54ec9731e052a3649e8c1093fb178ca3a438781560e1a4e8d0d713790b2e1658294937b383c7e8401d8b6200724b9cd9b087a10c46d346d58e561b524b5cc991671247e8768b708e3f40d419494fa8e371a7452b46e78fe215f2362cacd0aa22b4a35ecafd27e1132e01084cb18d90df68f4837c8d7327f44e8465d8396055229dc56709e1028605080fa808f0a1c023451999fe52f2285c3bb06dd122e3988d0085b71f347f541aba0224e42099c38f035626f2023c0470cb233d208fc07b1525011e29d8697001a0a0402382890cc2196432f848b0dce218c32e830d023e246c21483fb284e3adc243847909d212e409982db1962142c601806b0a32149454e46978cb20ac232ec6e707f600340a9814b05620d9c42790b7047e09044a4453b808e0a0400686f319da181418a830f0d2e2d3c3e9815102a6052c1fd886312d60b2c164821d0562213c69a94dc8a33308461242a79b8a36ba08fc65f0ca61c6c1648eee808f19643308289050214642458ee5008e4eb432e8eac808f122c8fa86b907f614eca168ee505620f4400684e308f2201c54682a71d5a19740a4814f161a4c2c616811f008e2e3416785250a3631c208fc233023d04d61548135109d146635e800d0cbe194c2d48659056219841448281090e1b84414897f06ce41fc28c93ad043a4eb438f82a90d8a179a38fd3ad07a20a8c11f8b6d1dee0e445b7451987f6003423c851921d2115c2f282a90d8b082438f839516da2dba28cc149029e3eec5868519109d1af6006865f0ca616a432c866105120a0431c875129561d3c2f4860512fe1fac1fd896b090e13c427384c90d8a3edc1c886bd05163b2c764851b12e51af67db81371f7a29a45b68eb718521a2448f88a328821af25b7c28b1d592d6e5b78b7d073e2dc25aaccff0a1d1e8e7bb87068cbb14ec14546518ca21e8c32e49f1988227c20f2c10103c91e563e58794953f1fec8824a6d8196480246dc71d153d150e0688d6488c702b42a14005805a00c4706806b1f6a139470e84db1c261a9c00184751c22138470b852b098a236c00080050906386c2a085831192118a52ac00d055e29524dbc00d055e26da529cd5b28a1277621489dc88130f9420449578cd2255a0e3c7c1038d166e3fd859a9457089c5154a058d7628124f6c5b913d926e61de89b88dc71f7437149438f4229b242fc52314a520462da885e8f1f) (ReplayFast.packedGroup 6 0x4cb235cc5572352415c8dc40a7800e029c13d40f381e630b2300c9bd1c1e2e5a252d529024e0bec35c86010e92244425281150561129613e95290e3e049c17d86b90c0217543a48911094a24647e284a911351c7e003874905f615bc521876d0e3d2466193832526d643da38fc00705f6049c35c83e514861c7c6d34601800e1a4c3004911800e09ac1508a4281874f7c2fa80c291d751ac928480f8e2a47da3f2d51929b91cde2fa873689a7115c289850d09a6136c488476799d21bac3b5876712811f8623284a68fb7120427547d385e21e1c67a442b936a1f4c219842b1b951f4e7af84391b991cbe8a3816b00cd15262d992a11231122e2dd88ea87c70a948a843d18de650ea175c04310dd0b7e16f82eb1c890f362598262842b09cc1388dfe84231cbcab48eb684175154259882680d311540344203820209fc06d813281470a2c0e44007a52e028c00392588147001c93f408d8a462d12003c20307c649a415780a307a20844245820b011a49240f580070b76184c10a822d13da185c3ed8549079a1f9424184eb19d224d468d8f1f09dd0f469278d210916028c10887e107a1122e1f180071a5e082c046926909162a1c3e982af0b76028c108861314ee297c57947d3811a339a245c4db000d0f8e240800687a334bc2888ba6879f0f8c04c880e81471f8400384450422144c697845108a6085405192591cf2354466c82531041028e003845124fd001e1e78d370916347c10a83d101461f4c12782b101fa001c66a47d389164aac68f92a7042a172c3928d2f1fce3402245c04f079e34dc1e789871a3e028c01a82150b9634bc2458d16800f094c00343cf9312345c1e78b6d132226243e94991931239e468b49899a3e028c01a83cf24920db416e87250e8e013c6978d4119aa10e482186a70d524a9249ac3cf060a0d92476d27b1705216e2ed8d128ea71d543a9458586fa3fb2102c3fb096d0466577807b152101261298990805f0f7c354802f0232089442d8989289608140be88a70fda419c02488ed1cae064c49a4387855e185c1c345358b6614d204dc2050b0a252a024c04901362022799cf831f661e1c7d84f2d9d2e1d2a753c9bf1d4d2c9e5a5839f164d3ca67bd8f7f1f023dc42eec5b10bb93c7e41a856f0a4634ba77bc48f09564b6a49ad539126a4d9a775c48f09524b6a3e4c7870b621f2267ac6db0b0a33d248bc5b302c9081610289169c9b538454b46db8b621b6c868907895130cac5444c218dd630826aec5231ca128ce335829a8ceb1fd433a47b5a1663572313c2950586189c3da484588a6441a0d6d56d20220b5a011c02303590f964228a32866b0f9419a45d58c5e17522dac5b51dd538f607c8ef695330f3454c44cb8026132a35cc7dd0d711e5602f953c8e3b1c74726440b8fb61e52204c40b081138b61e78f2c931f0e644c74a058b7228125fdcd9717f5221e01f88868c8716cc3214cf9879a33e20d6c01903591c2e1ab870a868f04041a345338eba1544299491192224b8a714c1a50abe295484b919108ca12ac65e87d71af606a43f884b9098e080465784a7080a46f2100c201230e14221dcc76d0ad60ee44734dfb86c6546a6dfce9f24112e2e6968eac93d7327c2ab8b368a5b14b45d18b7d074e2c0a287c7e71aa9108e288850f0bc2108a40dcdb723d116be083908304c110ee8c08104885f1e1471e4087885e4a2c40d83f4800f10ec2d78006807300e4043471b89660ac2316c71b0c5922a616e836e8d9b11dc3dc46b3aab63c2229fc2090402079a030d1471b32018429f46a582e20da219ac22525390a4e26587d50fba18dc5fb4025914e009445441d39b2a548468e41c99e763ccc6df8f191e721acc79b408d81661214051408582260a4c080803b011a0214366804700b20a340e981c90d4a2e2c3f08951130e4a7c5298d2e852709fc27181131f7a023485b89eb066a4be4135829293d7044c046829304fe0a0427284e30226254404690b7089a51847de84c3036601ac15684a9091e4b6c26e92fd0a1e41fc48d8eb71d764a4c4108cc91c123abc3988d251d7a17dc0b2878b012627ac6504ddf9eae3d0479e87851e7d20fea7d828b0ac607b20b2c03502c9192e2de864b107d34ce2d98ff08bab0a842ea465d9b423aec757952f1ce10496092865c8d870abc69940c7825a031a1c5c6c30715353e1ad836118c534ce5cf959f17311f363ea87cd0ae238a235cc7cd06521ae2347c02d0d1d133e267850c98633ddc571833a945b093c30b48eb8bb2111c309405b80b63422413c04728a9207e2288eee800f207c0038d8e8adb025c7ed88271216497c06083a52a1d15662ac8dfb1bbe10dc6f845598ab210e421d8fae8ab33e5c21e8f928a5b14b41d683ab16e114b657783a915e914063af83a52b09130ea5883bf0cc23c7c1e0877b036630c47aa8d4f1e8a16cc06e8e2d006a28b42b68f4d1ea207b426e8fcd1e9e41e44c988a7116222b44558f2911ae20b4475890b25b603042ac86470c8a1274004936f0a5a1fec2c286651e9223bc261850111f930c606e8c3099975514a204c31a962198403b83c10ad644747de81ed27e613747e68511242a286425492db051928b604c9313186230aa1dfc3bf0cc20f04a5486eb1dc924e688f9072877f15ac33083be90ef3abc9978e088e6f4cf429287368d0f)) (q (ReplayFast.packedGroup 6 0xa949388123041e07fc11382ab055a209c6888cd70e861b3469d8f770086261269dc03f0dd21bcc10c4d1180c6454411381ff041e192409185db04960cc4684803f0dd20a141878218930f261c25b4d0b844e176c031824b0662081c8a8829d0c9205a416e8d0b1a7616e41cb8d1120a21ba41428b6e9a770b7454295671f6d34460318f109a17192403191511a13382414e8e89051e176c15582ad104e3af4987886d115e41e440f8eae984b176c03191510b760ab474e4b7f839607541064b45806e4cc258dc27d0c6d20d6608952b179d1d5641a875481472db40514ae7900223e2541c7f90fe63332525c08129d9128e157848a82ff36ec0bf8dbc8847128c21149b984fa07b24dac213070622924cdd33728e9263e14287b692ab0b744aa496185b23422371c6e30a191fa62928ad08fb708247b647c78a2214340b78e908f3f09bc15840478966011a3a6c79f04251b3639e8a571a8d174e01a80311b05162e03d9376889f09f46cc40538ba6014a20cc6cd096d0dfe23a84a684870d245bf41e99c060982096c0fd1a2e02f207dc4ad055e0aac69d40a189ce1fa44a0403981ba12c42428039100a1a7c07d87170e964a7c050804f03d1028607d8717050a09fc34a869f01ba11ec242812d014103ee13f869f08f61214144880501f6170479640fb8d3e03742588485007203ec46581e98dd6093c19f936d0de607a207dc69f08f62014144899b01f504b6402821305120abc0068243043a04b42c788290b8104b6157800d06fe1c0c5a240a1855e12ac14482ad0142033406d80dd091220140068029025a0a14122832b064a087410189b51c0a1bac3db412d851211ec40280fa8143017c05040fb825a0ab407d412d8dde4a7c13f8e9681f71d3451380c98e2e344201cc4b10956121401c824f089e04b201cc4b1123200e425884ab019100e601c84b10956121407d86eb0de60cfc9c680dd03d3098c6aa828528b504b694f9277049d03ee3a3844f049d00e625884ab0072032634f8c5680731bcc1568485095612c41578039271a093c3a386eb0d2a1cfc40280fb128e036c06e80c9043a4f9c1c540fb890a0abc01c8365049d032601c800d01f611ec1428dd309120a1413f86f306ca04b427480c9131d04b63b784dd0b163f0c91481e9051503ee006841d08320374066821d18da00a407d812c8f5b342c61245e1949638e42198d9087630ec4a1444cb8bc2107426580288f572804a3247398fb613b2394c7f70e71035e06b80448d6b25842ab855315cd0e8635b86b50e510e6e3fb807b0a4a0d84962920916361f1c0fa81f123f10b366c482cd15ea0e845c442cd874e0e6a13dc021059a09ea2b8c74706dd08ae2b883fb04551e6e0898457022a042c257800b2aba0832115c7ad0f561e6c67483011b8a08ac6a583291b960c043d0d2151dca3ada2b8c3b725f226e2115c7a10d760c043cd822b076e1f7416c801b025615c4541422b84560fa26e5c30120220edc802465da8ca19726e2c3b724c9369e2dc87550c2515c62b882489aaf3f549b74d5186de130a1b3c28f030e0d9a3bfc51b0efd352e3d0879b0425255e0598a18865f0cbc4ab40258b9600923d9ca270f652cf63b98bf6940f12ac59e442388461082443cf8f140e098a064c0c9110d351e2dc87df052927862ec89e129e935062dc85d92511189e3138797092934de80492729a5f2fdc9064d21806a16cc1fb4d1b8d3e122a684cb6d2a323b922a6c1130a992eb60ed87068a9b03442a68e611759153668482ab067e347c2a687171a3634bc2598d209a5f086c15788ed10b64d24259889a9a370de468f8d0905560efc068833f0966346c2b482a706ae0d6c0b34d218fce0cfc2918dc29a370abc2ed94551a360a3268fc0d11cc1346e10d82af11da39fc73b4d17812e38d2689c3e1264134260688e61067e086c1578e630a9a12cc2b48707041e47b43ad889b28c934061ad8c828fa30abc1ad948e883f340420f87d1034620d221bcd09086e3792684cd09086610c46ed4d099bae3e1a680c00b0841192e03e88f311ea21047e9818903ea465a041cd2b009a020a313c7ab0202192a2f3d11d0bce189a1bdc19306f533ee10881fc99eb435c5d04a899e1e09447414007800e2a221c3c007070d1d4e00387528c4f001c31340c7800e031a316c0070c59339e0038f628c97001c325461b800e186a66cc0071b89133e00384ce8f63001c3d8438b800e0e2a231c00708c533560038e6498e7001c6d34a7b800e29ea562c0071589283e0038a0e8113001c0444887800e221a0e6c0070399290e0038a42839f001c0e7475b800e1d6a5c1c0071d292d160038f149517001c6ab41d1800e074253ec0071d51295e0038a5694ef001c53e4a5f800e3d4a528c0071a8d1e9e00387a69287001c4a14a2b800e2a2a50dc007145527b60038a5090ab001c42a49bd800e286a160c0070581065e00381968017001c0054055800e0152452c00711491fa600387e88fbf001c3ef47d1800e1f424dac0071a951d5600387548e53001c394412d800e04b22b9c0070ae515be003856e85eb001c17a4495800e125210cc0070431084e0038212841b001c1064991808e0a32055c32d053a02aa4c4c11321d1261e23287b8926b47dc2638cfa923301746844229800e08a463949118d9204dc189471f873e) (q (ReplayFast.packedGroup 6 0x42ca4ccc5170af925d66098e9f10bd1fe629192c48f771eec3e1868c8efb0c1c6a583c287cb283c1f240f785f6290a079c0f701e614fa1f9c3f310d11c7e86b8bdc8d3b3ecc6fb84351f45194654785571555189e21e86c2888f1a7422343ad875a28ba15dc80105765154a2b87130c4e1d3a15dc00d050e194415d467d8cc215ac37590448c131bac304467984d636622d7c5f913310f5e07386690b5d0b8e3fc835522bd03be17183d701de2aca1ebc2e301a22e7c1af8525158903be17180d1173e0d7c29280ef17961c7c5c88975178615443be42e3973e03bc5e587f1136e19e457f856901ba30945bc83a90cfa0f5c82093271142154447b8bc31f724e8c609851b17562ef44bf91cf06ca0b8a33ec0dd0ad230941a98b788cf303bc8c68bca8c5719e45a7867d105103be5cf80ef0dd620045c9839907820edc57f8b910326198447c8bc30aa62dcc82b862a9727159c07786eb295d079e02386d881df389406885250b422b12076c21b041203b40778c2d03cd2dce57f81c30b42540a315c5530c551f9603187e496d7003c00c823d0afd2d7e4a98c829077041c7e9883a967f19a43fd91ee8c3700ec95b861b12ed1c1e15782ab0e0e2dac5cf84050ffe304c47788cf22ee12b45da4707855618e43838d5d16c51c1e31c840505564cdc29186ed12a6394486b943911e603441a487c511c22d7c3838f9502ae141c5b44b09854a0932580cb7f12ed26962ec90be802b00544d24ae7855e4d1a0d8c1b100152a162ed82b1053a2c22171c71520fa4bfa170ca8505c60b821f4c28f030e0fa46a54ac586de3ada36cc56711be33a2339c92b23920a622b9c5730eda1b643398016956703442928aa992360db475b41f183e23b9227dd52109f52a2613e83149507037c0f9902305510e8687383a121b514d659f828c86e739647218e491c8a393c1b9853494df1904562449d893a123a527c9430eb128de3bc821293f7560c6cd49e186b628da4ddc77513f509a61d68268873717dc1cd4007840e001a3a9c7130ea520fe0808c2080470044011458d8b3a1632262c77509891ebe3fe8a828f5b1bac57347818456336a2eac6930ba90a4e1cc883e8027004c14941d3aa3e074a32bca891d79178619f8e628a2b20043d743fd8bc229ba165c101059504ce080813285df1eb452742e385c60bbc72242e19cb63aac1708a848767169427893b312ee123c124954d05561b744c38940873b0ac43dc8204865f38244f08e1c81a303441978781179a2c040908ba0865f0344580832f076e2e841ce930304d6145449e90ed074e07f41d9891a873b195c1fe82b0865f2e4c5d080d116020e741978aa907fb16847728cf4865f195c06890ed286e44d42a785151142227c3b588d3065e119425483fd0a890cbe5e480fd176e081419784b68caf034458089bb1006195c5d087ff16e62e4c1ce85671a1e44d455988a10a2a23dc3b5913104262cf42be84b125192dce32b876d076e159c69f43fd898e4a32068cc3b17922dcc5e689bb174203445548ce103fa0ea489a90ed286e228444f855111a62f14a28882109520ff45db4ce187763382068c0d119ea39847724cf599ea12cca284c3b97422dcc5e680dd0ad230940fe83a9286e12c4a284b738782130c330856b294a0dba559d0ed127a0efc58083a70b4207f2525ca4b15662dca238c7f118250ff66b78405065e0ffc1fe8470984b0eeca1443cf81c60f3a204c4bb08112dbe33094a882ff05fc5b7817d1d6d2dbe0bd817e82c305848384b09851a264485f462f8c5e18cc2b74ae38dc208a22c6c58d0b2e08fc68e42439876090c5c444378852553421b49f38cd24f2424b49e185c6381a4d6c661188126161cc828b124b09ac14648d98af624f44778c0f182a2c3c4718c76898b09cc1c844478d26351a199c04f19d9022e2cb858d05b62c22001c44713c1000604583330ba61394199808b0922174c23a800509c2136c6da8da91b5e36ac3538003000214ac26288d908bd174e2e98da5005a3832199c1131bf200ac492808b0666055430d92b68667044c492804f011625441998750925f42941464925809e1bcc4a887508cf7200432782128cef4df433b867b10510dfe006837f096d022e7da808b108a38340198e4a904f1c5c1d782c5135a4f84155885b20fd207e48d833f1e351fb638b857e8f67485475b479787760c4a0bac55702e91d66aa490e68e9b01ec03e8925175d1b2e5718bfa8c9355ac4f945099c923ab41708e9a86ff14241bf43e3a8ca51421cbc7970e990cce04290e883e31c1c5b6417583e205d40e1430d8b364dba15dc6eb0f65092e37f87590d961fb447e892e83bf05f46d0406380c64544156881f0c92077c2ed806304960c3441383310622454415582ad24e2081c11382bb0c1613c4a2983970ad2261215dc207220e300c15d84b7019a44f2186c64900c6342c2ed824b0662209c0ef8311058708cc75b41df984a018ca6e806307c616e403182c30e86077a161c2c30666084c2ed82271a8e18cc52b8169104e018c3748b6f1eed0b0e19982130bb6089c6a3863314ae34447bb83330426176c1138d47040e0cc4aa785b90586209c3248285061a2612688c5b9044e176c19982130586351c10383312a9e209c3248985061a0a145b7c951008926161e18b6e904f176c031824b22a2) (ReplayFast.packedGroup 6 0xd3c54e9294869f04045a442758606078c2dc80550d3e089c04481011a8213745aa89e904ea133a181c22703c608a402380890202015434f8d410b7209fc23d84dd0dc5089e02a82290606078c2f4869f008e11441138111026e1dfc664929313c22082113c4e30efe33243fe84b30952123c9498459044e14ba1a5c14f14250cde2598228860710ec75b80551d4210ec75b85b900aa078c181833683c710ec4a889648113015434f8d410b72365421d86c90f020224a9294e30c2a4ea44a1834b1a3a175c40382130eae078c90a8d2f075e1d520f1c3991d6e50dc51f91e707760d3a044c5b900aa1a7c6ca843b0bd2011c22883831f2a078c75b84b30111078e25985e900aa1a7c0238451087616e46ca83831f2a02240f186910d3e10ec4a88da100f603ba0f1c5e900aa1a7c0238451087616e46ca83831f2a022436483910fd24b2c49d87c503c612a456f4391887625442f480550d3e011c22885b91b2a0e0c7ca80891b4201ec02a8ab28113316455e87fb095227c467280e713f2153c8998088870701541c185b90f020cda1c1c39900aa1a7c21d85e91d6e1dfc66487fd2582227c489868d0cd212a4297434b8d3e0154527406596fe019461643378d3e015421d85b903a6246a172c26d109d08a602a954683bf006400892b680ab1a7c02a41c987760a320d3cb672589061e1728e98818b077c723405580aa0ac425985b90c26028c39e89cf1a961d0c6d3805504fa0a1c14282b102260314849843b095a1bcc5b68da11d6e061c1da903512e239d463289cc830f10ec75b81131b421bcc2ec873d0e861d5490683c303663c8c5d384e529063a24704899320c9028e02a82b1018a1cf43a1843b0b72061c25989cf0c26369c44d85d90eae028c31c8397183a0de436486f3241a2db414583f31d6d028e2dc8055018a0ac40c384b30c2617643a18113212610ec0d381c90eaa0de437984d9140a028a0e4c73d087648ca0d3c055056216e40c384b30c261d0c6d380d5034e123c3cc855b0ea9069e0c3805505620354947828c830f01541588113018a1cf43a1843b0b72069c4e786131b4e40d42ec87570eda1bcc5b68da11d6e061c2198eb0830f035475b81c9297a53fc10381ff09ba13546b6826309b2061a0e4c6c9122a21a40e48543137e098c59641c9826e38441d48eac834f040402a82b1018a16e43028bbf034e12540e486f327fd07261c884af0ba9031602a871b0de6031209ac4ef16520d2c3fc40c5826a1cf421d85b9022e0cec0b4816d03fe282c88387431b4e273c6cb80552a3628144da901507120ac406285b90c26369c3b6843b0bb20a342438291030e098c29689dd0fc5061e21589bf0fce3cf209ac73d087616e408b833b02d205b450587431b4e273c6cb80550de628144da83890562120c1d940558e7a10ec2dc8135030e015408b8a0b0676083c154826b09f5061e1b382a51115015609a805508761cf45b582ab0c0a0a3c0c380db01ba03342bf80290f2a08744994055826a072402a80470d7608a414640558876011c39e8337054a015414641c9826a0a141fd87430b721cf414781870c0a111c14381c908762dac247845509c6300c13e8f7718622fec3ca82a514ee0c041c181d10785072614781870e7a1d0c21d85b90d9a295c1528e80826b0a3c0c3843b098a04d45df81c8826b254409a41c98c56125209ac4c5055604d4152805529ba18149ab879508761bcc5b68eb71b4225c44bb8b0101ba264209ac4c5087616e439e828f030e181422386f315c620a43158b6d24ca36644498da1041e15c45dd858f026a1ac414583c3039104d609a83ff1805163e75b84dd12e115c622594bc898b16e41558117098a19e425b44fb8de62812262c43b0e861cf491985b90c26176415589870ea90c0e181906c888f1b7c1b382f483c71ccc0f18bd688772244259869f0ae20c2417e889111ba04043a385b91b2a18449d585d7009e0db415884fb041e168c154826d1c4e3f921d9c0c505190b0e44887470766335c46e85712a4212cca8282c305fa19642dc85e908761b5c158443ba9f612a44fd83fb04fe123c2a784d511b6332421d826b10e910ee33592c6876723742b882fd058622443018101098a111a161c57105861d1c37b8b2b009e15c418488dd065b392416cc17d1b450b0e2b88309060e03749d6405f8cd2017a113c0e7011319a47fc914880ef2d14725406381ce10ea02fc7f50d19005e02f8063141e0ef41b786070c160ac407d805f141e0ef41b7806322a201dc4bb801b0b76424c00b82d10111018e50783bd00be16442c7822700c625fc1b74063941e0ef402f85bb0b6e16442ed807700c60cb415682a50c2e1e9c1d94063941e0ef41b2805f8c42018c50783bd05860b648a8805f16010b663ce82d88587283c14282c305b3188468442c38c421e3c11385910b1e25fc50783bd002e454400d82d905c20b0a3c7c69f0f1d1e761428a0e8f1f185c40085b70f1e42cc3a7478f941e0ef430b878f10021e7452182ab145d290e38493350ed128be50783bd0c2e10643c74621941e0ef431095471002089c2b389b68c4316442c782270c41283e2db893e8c4325fc77240178bb61db42db858f076e005c31086170f6e12242598a848f1f16442ed880122a2424c866801b05b21db41db878e936f2d3c3a794ab0cf6)))) (q (q (ReplayFast.packedGroup 6 0x1a3a09ac4db09b229d2067c01306ca0c5c23a811301fa271c6d6802d1de63c0c73e85cb047221744158e688177121470a40a39e0612cc009833f095a044c7788973271a3bfa044c7250de63c1c780808385ba1774779401d8966004c19f82af003a185c709401d80260074259939524290076259848309b613641c3401381063adc23a8483095a12cc15780131b6e206c9fc8869188224544eb85230a362bcc6518caf127a4b2c65685e920fe4532009c0a301063adc0028481090a11d424184b3022603f404485250a46100c20080bb242a357c0678c51002633fc65f83772776275c046821b184a0a44537820d04661bec00e8c6b0322072c39c40bb8966120c24280831d6e02242918005090211d408980fd188202ec48a81350436309414891b1003a35ec21540cf8ef61ffc0418eb7000a121423a8483096648546af8ae7080610042d08013098608cc0aa808d074e4ab47239041113e154c0dd89131c56388c6e781430b56033a05dc0a3090a11d425684b3055e100c20080bb0b3a4f0c80c8f4a8113028c0418eb70902121423a84830966044c9b4808910d102ee67f85192aae1364245875081131c5475b8523143e100c6208cff2aae47dc26d8fc70111028e0418eb7090612cc05d93690a46310464182af0966020c75b886926d212042418113055609f40518b96826b3adc3d98af31882275c48a40bb855602ea00eceb709b613649358ebf1c8e29840be817f003a371a05dc0831d6e146c29185250ffe09742408483095a12cc15783db1142226444f88f720b2244c05d8bef17e22fac5f4868d18821c542f48bf320fe489c49a8bec817712b425982af235e329c6258be9052e08bc5d240a3940251940518dde81132c5c72340838106246c2408b6d0cb60abc42584b3218a0aac25683ef19da17a429182af0afa23cc45f84430102069c0774083880611d4242808301760abc2598eef02261c5c6cb84ad1b6e120402a8275055616ec307816903fe226c2f487251036120c3d1827d042a02244aa81351a5a2e9c79440bb822612cc041875109ca1c5c256881b27e641fc24084850906042c08a80bb040e4b8c12a83310a1a30d46768dad0a5a19340c04331822612cc256881b09020a9c5d38f0084ab12cc3a88475095a120c38b8115021616fcab58db706621aec3248e81137633b43ad40bb92661d44a8c820d0d76276c6768960810712cc1578617096612b46db93f9000a121423a8113055e03f47128e1f097e0ff46f68f9d1f4e00b4a648493258900162428483095a12cc08980fd000a0cfc05d82550a5e246c6db93f91f3e3eb46f78e3f1a4600b4041959f070514be002833f04aa1d442728113090628ea286caf30aae245212ac4b30bd2001419f82af1dde09547ca8b6d09660abc2ca86170916121423a84030a320abc25986170de616542dd8e7f0b5212b43e384db1511095605d82af01de1a2448e88f7095a12cc5d388730d8502ee002833f090612cc08982af01763bbca4140bb89063c3c0898483000a09546d94005890612b42598113055e0014392850d0c2e14bc1b69481064a30e44e880ba8a5f0abc25980050e4a143430b84831eb617ec2fb83828a1b001439284b3055e51446b080bb855e12cc00287250c2e120c7d640058906001405d850d1e1e0abc07784ad096614bc3138b968a5f35d4a20866911422e9447b86ec8a1b00142f482af01de12b425987d9172e148c36140bb8906044c6d940058906044c6d9852f0226120c0028115021612b42599481271a1434240848508ea03f470d802d1e1e3be47858eed161a02642d780bb036606ec0df8e591d9e010c2dcc305043116be2e4843510462094459880d24b634ac2fe84f30cd235d44349438800b12142418e1b0906044c6d9850d0a5e07ac2408483000a3c2a0f5c5bb055e12cc3098595113627043a08eef0d361204242847503d616bc506895f29621d522d7c21b02a203b466c836483d7086c10392e31f7a07ac021827d0b1f3ddc1b24571855e020463f40058906143478984b30a5e12142dd82af0c261654777869b01f614342408475090600141b2810b022a0aac1c592290ae209f42018f768ae31edc2b88ece800b14bc25989c10902196c24280050b760abc30985951cfe122c34d847509060aac2b88ecf060a0ebc13e8755025a14a44118ff70b1e06ec73392751cb9163e25980811cd634bc5794571837e1e245858b4716b216bc59d452f89063af2286c50d09ca044c2418e5902fa36ca286c4831e0913ee334866b17e9133e3538d02898b0aac3d544bf8bea17e406844af96f60cdca304387870e0dba1f0c30506dd013603e8974804f18742e483e10b56214c02683e11fee202425f802729d512562918bae890f49b426d955688a3178c5d344478bca1e52215d0ed0a3632b21ffc43b0fae1a4c363836705610fce15780ee8767025c8e3930e872f2a8c03e8b96872344a4468907087070abc65d895318fd0d3e41588af202e38bc7b080331cd10d2e17f82ea860738647044275900226da114cdb528f63afa113cda31b260bc46da41e38202010c26d8c6d0a22210c6324089869607b202ac22703c6015434f8d4109ba4e2413a8303044e08a402380890b72236c497427583c6137413a8011001e08a402381e30b72015434f8227011204046a084cf0a1a) (ReplayFast.packedGroup 6 0x17e45a040cf825a314c6418bf3095a085a063cd1f013e0d8c06780c7025a320c4df90d7239e2452096d5510a4653445f340c79a3e155c2568f1701a6031c49d40d3960a554459740cf813e1fec2bd88fb1146510447a891306c6033c5ee80c72095033e2918eb6813f347c157809f109612cc067812d0af623cc42080d3127a147497d8c911bf63112069c2af013e212c68f84b3019e04b42bd88f120aa0cfc3e8835b193e2cdc2b88523026a05d442f81370de60c4415982c501a504d638b82af07322ca49f082c50f9631d2096c2af13d603b61ad89ae81a72ca4425857d286e23bc64f8b3718c2223c91540cf855e32f45a18c7f06b6275a04fc4ad055e347c71280cf01a632742928eb71a3e0abc71280d3193a4cf44779059191218a45f1866f166e155c07593010796149412589b3000a044c32c8be301d619bc59b91af05360974312809f14120e641d7830726b61bf49f28b45027226a2069c9d712a62d5a067cc9f12a63332063c5e919d902ee379934481631d243a0862f14bd028e53f839f0485022650581d281072684058401d8a5225642a98b02802b17e4009c4fb258900162598013000a0cfc00a4005890212140448e170176020c00e84b30026001426c86f30dd6031a002c0a301760224041801d000a121424184ad0966044c39c80cf102603b427984c7178226fc4a7938d07f9033e24280a300261ce4259801d026a02240418403090211d4157856f0e82128c3a4889b1cfe034c8f484c7019e1462069c401055e12cc3098eef000a120424284831c3a1e1448a87ad0ede196c1b240a381760224041801d080612cc00980050902121423a8483095a0abc27284db01463bbc3a087c71c3a1e1448a8c9906960c146328fe506c9028e4098e6d0a8a028a05dc089010600742598013000a121424180bb01a6139426d815106ca07ac808881301d9034e05d80130112020c00e840108060014240848508ea120c25684b3150e4b8c0f681a101a604d40f588131cda04b4076c9150f0a3872069c485090207b41cc895f25c6044c10d8089010600742598013095a0b0c3a286eb1a0e107c43483fd085502ee24084851c2e022604184b300260cfc04480bb01da136c0a883652022034a076c0bb0112020c00e84b300260cfc240848525c603b416187451a0e034a076c485011212040f68a870342004c97180bb010600742008403096611d424184ad026a07ac73680ed025b0dd438a851309962c6c14a40ed89660cfc069c93d10d102ee0448481025a007c2428089090204b40f683990026044c4af840301a64b8c2598083017621a410d801d067e001425680ed0d920b0c3a284d90dd6107c48a92670f0608b422883d5113a220c0a18afd1ece05f417b4143922a1e0c86c83d481db121424081ed07322a1c0d0895f0966004c041886901da086c00e8403067e001424181350e720d940f58ba7032e4ac438b88130fd63f9448a83d5045a1e1444e8e5b10c205f412b412d8176004c0898089090a12040768083003a100c259800508ea120c07e84e509b605441b281eb102624543c58785025a3b547bc8dd5005a05fa096cb7f04fa3dda05dc089002602ec26d8151272d02ee00e8715096612b41ba80890802100c240848508ea120c97180d303da555c289841d09b2128c14a81351cda2c6a044c083003a12cc009808909b21bcc37580bb018f4e5c28640bb803a022437984d9002612cc041833f01764e5c0a140bb8112004c04182c303210226041801d0806004c24184b3026a02ec0448749018e060448a87ad1932042c08a8197025906060098113003a1d040418481095a1f1c26d8daf02fa3952063c01309660abc73f889b003a1d242518741026a15bc04184010806121423a84ad0ef606043e38d2f0a3247a426d80c706c9060600984b3067e050e43489d715e504b62dc8738811312cc00e81350176004c0898083067e0014240848508ea060425c84db1f6a0644044886915e6050c0fd827d1a2e04b44118ff729d63bd2044c01d0906204c04184b300260cfc0444191803a120c40980830966004c19f8915011302242918d548113004c00e84030902121423a84ad0966044ca3a8115271a02220c0c01d1cda120c40981130106100c24084b30e72060448a89fd0929060600984b3067e1204089810b022a086417d83050286178caab9475040e521c1c98b951b81050e4348af307563b2a09ac0fb26f902ee0098083003a100c00284830966042c08a80bb0ade1d2409a8af3037e06ec0c0873904320c1464c81431da1060626d81971cb61dac0a1c785122904d62008013055e12cc05d8e7f113600743a484a30e8215bc2568475090a120420187c71a5e14648f484db019f0d9432d80c78ef231cc1c28312817712cc2418481003a020c4098e6d0a1a1c5449a80a38a4626fa044d4bd0a320a74003408389023c0408a810b08ea001400984b3003a022407d8891080607ac3a48725010608641c580a28107020c78340a3822a042c0898475090a001400984b3003a022407d8891055e3bbc20184010c26226c251856f0e4a1ce4783808306ca47a49fa876f018e1dac149827d1d91022623a8481000a007404480a3017612cc009848108ea12b40898365019e4e341928135028505fe30e89e71cd1050e7808ef31b5a3b9c7518efd0132)) (q (ReplayFast.packedGroup 6 0x5d410383270c9a06cc0f080b928ea20b43c288b11dc215646904175841a2dfc1c0833c82af173c0b882d113b608320a1c869122a1e2c1d487870ab227ba09ac01301f604b4155811302e904b619f87511dc903ee1558013055e12cc30b812d01f60cfc5b685e10e2e216a07dc12d00260aac002811301f6173c1b28eb7026a3abc21c8da0826b044c00982ab025a03ec2e78365055e12cc04f8005095e17a408880bb01fa04d41118c1b13de302460f8bd10f161f3a09ace091f6e3abc6d0827d1b1e025c74440fb825a0abc25986170226001400985e9055602ec07d8eb706ca1d0421293330e3e3bc41738d351a721fbca6240fb896621a405d8915174e04b407d82af1136185c06a82ab022a042c088809f000a044c49e89d70a9e2bcc273848f128212b429e814f015a552c236856f14363a2468c948313263822096c2af0966226c30b801301aa0aac08a810b0222027c002811301fa4cac3ad871713b60834476815702e20c9c3a787eb025a3adc4348ba7078a0f6c68c94831c1222648e6809501262062096c11500260354088809f055e12cc44d810b0eb6276c995820d02e22e0c002811326661f9a06ac4b30026050c1b780d50e920d941558115021603ec09a838b0b9d0356009814306ca044c1b7833f000a13c42a7812d0972045408580bb1e4a1fac25980d5200a150c66a855b11b205fc2ac8dd30a5a0bc42918081031505fe6e88c83075a2cba06ac4b30026050c1b2811306de3c943f5833f000a13c42a782ab0176173c256855b0ad2251c9b68dd101a6098c43480d482870aac009811302861d44772817589663adc3a887b30f5651420a1c00509e2153c09684b90176004c157817503de2db40a184c70966185c15f87eb0ad20b8446c41758556546c0a1c4b3026b00140858115055e226c673412d800a13b2090caf502822dc2075cbcf02822c12069c26301a61f9c82040bb802602ec075836e81770aac07580bb00263b94002811301fa0cdc0908a010cb9048625987b281d71bac05d40cf8f66451c9b689fe8177004c06780bb1dc9034e6b58c08819f004c08982af096652c40698399019e0dbc3d986171d76180499384c528a103569ad8b2e81a7027c49f40bb8176033e04f88010026001425680d50ace362c63284f0818f0edc1c640bb9e1a027e04f85b7008e0a0432c8013000a044c1578a2d1136045c05d81f10bc2081c0ff820f0eb6015414394ab072902ee02382af013e075c05d8113000a196453840bb808e0a04009800501fa044414386591d5a3a247048eaf012e198467e81b304c5027e009811502160a040238659000a044c07e82870556031c067809f1d5a02ec32e409f8cb20014089809e819f031c00980470cb2001408987e70e0e4db2063c013008e1964002811328ca53bc063936d0fcd031e009865902265194a7782871a520aac08a810b0502011c00288850177198444382631f1e2f4c320409f8e0e221200acd2107ea3612009c5a1002a1fec0098d1f000a044c04f8af501760aac57684b3095a2bdc57c852326da0f9c86b94ef15f60cfc7ca881e8177347c009809f002a17a41558af515da19ac3e787f909663e9204fc013018e02ec5d18d1f019e2e5404f40cf8176004c68f80c71746033c86b893d0a4612cc68240cf867e209c53f40c78aae04842598013172e148c8d488f311c223ec2568b99018e2e041e4815d22ea2e6c1558b6301d626c4a9c8b9d032621fc5c440c78176004c2568b97235223bc467888f018e101c1559580818f0d8c9c1901d1a862e2205dc0bb002a004c68f80d1018e2e8c57a933d11e6238406780d3067e12cc5cb84ad1b6e47a473d40d381a24cf4478890515ea155c06987c10f8a1bfc38086cf09662bd42ab80d10a4a268c4d387fb000a0abc07e8b970c2e180439b835d0d9218e431d878701aa3ccc426935b08ee0d3a069caf50aae0abc66384b30c01033e99e88f31262155c292891b1702223438290e50566244439a40c78026254c06840bb8732004c05d80c7265a034205dc0bb018f0ebc00a87fb0026347c002811301fa044415585d316c62e8c5c4887915ea269c335825f0aae46a428086b9258e23bc05e888f247a208c91586ad0b8e11fa05dc3990176457405d83990026347c00290ed286e256428d86f3268a2bea05dc0131a3e2c0c1cc809f8026001487694370aa633c405d8bc6802b0fcc009c2ab1a3e027c06380150026435c4a984b30a4602344eb8cbe80271fec009857b11e623d44988913019e2f9454f84b31901033e29285f70e521f1433a4013855e12cc256936901a618042ab8012802b031c04f8d1f06b6033c25984ad26d2034c70f85570029033e68f809f018e0d6c667836117c232840678d4f075e04d2063c0c706b6031c68f809f025a050c25984ad01a6155c33587fb0af64b1c47782510bf241648818c78828755442598d00826b19ac1b887fb0af64b1c47782510bf241644718a3322060a5c0f9825d125a4aa48a184b318f904b6063833f1a3e027c5828be7069a2f54067882717b1033e8d488f1120a41542ab83a50a021d7c311805120f618f443840c78966347c04f86f3018e033c3fd857b11ea244c477905911e6210449e812d187e2f7467584ad18f104b654f92fb17a9033e00280cf0aae154406990d7095a2bcc78b93451276) (q (ReplayFast.packedGroup 6 0x3ea0c8c0050ffe061c8c68135152e39341ad89c9140d061e0c38adc83171c8461c91e9103641741b78cd3294903f607e800d139224f44eb874d01aa39320c3cbaf09560c8c0738caa830316ac767417f96be32fa0bad08b234d056e06382af14aa2a0406a8ad682b30d6475b40c782b2031c0ad80b301ba06da0adc159196a031c65e855118fe056c87683990752509c60d415b82b232d465e855118fe0e8c87640c798fe056c0ac80c702ea2d0ca4d85a118360e9c8764175878219f4a148d50818f31fc3ff8159016603745a1949b02ea511465d8c690dd61984063417598fe056465a8b432936065417185a11835056e0ac8cb50ace32f4913856911f62d0c451914f18fd056663f81590ffe056c0ba8cbd07460e7c1d4855f18d2306c982877707624ec45f780b3189e0c6a0bac15b073215743b588e712a632ea0add43721da153c0ad8175197a119482d84c70a3632ba0bac15b0ffe0f6445088f7235238a45a1415b82b203f425b4159800a2b620abc6991101040634c8005008e0a0434b8d99096d012635586af11f9009e01388228007000c2418ece80073b244228da302ae3b1c0248433087a12147618ecd1c16545c23a84810e4a000c7628ecb0922118446480551206133c7684049809213947248ec9108a0b62024c1571d8e0fec31c81011da2120476587b70f0a296c02485bb08ea3b142a0852b0b8627dc65c40499da21204765878502ae3b241fd84eb0c721edc76386a7108a368c766831f0b5a32fc49089230ea222cc406950700923b0c73985e5090e451a0abcec9108a368c26d817d1c91050e0048164826b2e5c6828d5321d904b625888ca822b015411a4113a34640c2088c7870db5042e05991fc81f7293429284fd195203560d2880f23ba07fc8c340d381ca0ab45ee40bb9eca3e5205cd115206102ae55d8551156d029e28482df030e391a008c02100220b9204fc15902b62052045cac706b62a92011c10303e60712009c3c31809001608a810b0222004c002811301160cdc05380ab034a083404f8365064e05c40b684b3095a0de4626827d26da008c4d5819e813f02ac05381b301160cdc088809f000a044c07e8563091e12bc05c854d1b86519421b887681730014088809f0156029c2b1848f08b212b4259808b066e0aac009811305de1f9c5cb8ba51b422d9491291b28157004c05582ab017228047ca8b6d01160cdc002811301fa197205cc4b30156029c0458337022a042c0098005022602ec9b694ef01721e84370875b0bc23adca328ba6817702ac053808b0176004c3f38eb710d202e47c7842a8173150c1da81a309fd02ae05381150522044c002808b066e0454259801306de1d1405d80a7095a027c088810b05560d940ab841f26da3e3c0558ba7198502ae2598113000a022c19b811500260dbc3a280bb014e12b404f811102160aac1b280ab02ae107c9b68f8f055e39d423189c7085621a2055c01306ca029c1558115021600142a182d10ad22942053c08b066e0aac08a810b022202ec00980050226029c05580b909660f0c13e850f01a61ddc7e187b115324ffc193946481a71f9c4d5850f04fa26fc06980d509c6011472384770b1d0356153800728e902e6002811301160cdc17740ab813e001405380bb00260f0c0458337022a042c0888113041a276c05c80ab09660bbc28740b98176004c05383c3022a042c10681af031a022c19b82ab000a044ca77845726da26fc3f389ef01a6035405c8a0106d6144a06ac08b1ca6138c78040b990d224541ee8af2814f022c19b81110176027c0098005022602e410380a70a5a0a2c4ed80ab29de115c9b68262815751941b783650e7e0cf2053c0ab01160cdc089945b014d02ae002808b066e044c6e980b9055602ec04f8013055e53bc22b850f08fa34a41b7836514fa1d1405585df095a1a0205cc08b066e0aac08a810b0176004c0028113041a02e4a77800708ae4db428782631a5102e608a810b041a022c19b82ab0176004c08980b902e20d945b687ab0a5a3ab205cc08b066e0aac05d801302260abc053945b138e27741e640a781160cdc05d8013000a044c2968dd30966143a045c2ab013e004c08980d501f604d41b783651cda1c5c05c808b014e081c0b88327025a0e4c0ba948108fa31944fa8142825b004c09a836501aa027c089836f0e2e02e40538171011603ec79287eb025a04dc15582af0732520407788b5173645a45b44175802604d41b780d506ca1c5c05c80a7022200147de84d7139502e6009813506ca03ec089836f1e4a1fac09680d5026e0aac08a810b01760014a778ac3000e115c9b691e901722dfc28783c31f8626fc70884b5132902e608a810b055604d4003820d00260d94a7791e90226001407d936d08ae0354561809f022202ec23e80b912ee098c12485971d9235244348fc3085502e632081cd251e123a045c0b9002604d41b280fb013e0dbc38b80d505560454085811102ae029c10381430b3a022c2598d308287004c09a836501f604b408a800502261e6c5158ba726da32da053c2ab022a042c08880bb013e004c106833d02ea276c23e8cf30b3e029a05cc143096602e20a1c0fb0b1102e604f8113002604d41b783650e2e03ec736812d01aa0aac08a810b022202ec00280fd0ba6253c0ab89150286516c13e898d012e) (ReplayFast.packedGroup 6 0x11c41f420387621c9a100c2dd018900961298024828b0ba40a2402f85d200ba0fbc8e912f1075e142820282af1a6477b412b80fa07da080c209040103e6062812b05020a2402386530cbe441c1c9815702020c8426493bb01f24e72080c047220e0a24062810102ae04ac14086990bca539c07c82be820b355c082412b8d3204ac158415782a6069a095c0470d3211e415f82811c79045e75992871d1103e6103913d056d033e099828a818b011c062869903ae03e415840c5819e19643a880c5050e3edc67d40cf8cc21a6415886990502033c0238156819f031432c901d0b7a011c329839514d2451c10781170d32011c3ac8659220e033a08bc0470d32196402a956b07f9031602382db018a4ffc32c82d70b221a6410581170ea204ac10582db018a0b5c35f85910b320b4c0f7869906fa14441268b09040e2afc14e8a790f4a201a105c2db018a0b5c2cc93ff0d321964122820b0ea1091616d80c505ae166432c8047220e42fc1f18bff1d6d04ae5ff87b2818b011c062801b05b6091415a869904d6055a062c48305020b6c0958047220e006c0f78699018a0d149b684a108460aa415843458256011c883801b05b607bc32c834514e22694aab9256868b0b6c5b640c5824e1964023910705b60d140628eb685b7011c16d44ad89ce0bac27542db85b61a6432c865f095a045c3078f95040e07fc1078b83117a2d3c1fe44ad8cbe194c16d91070d3219643a884ad047e4e6480880cf8906033a256c6590ea23e543d042db8d3219642de80550d761984140906d20fe55ac3b48321047e3e5416d8061056108fe11f82b082af0afc0ab8d98836b43cc9b7415788f206d207cc2bf0cfe03e40ab43d980063b0216cc71505b10b5635b877504a90ad616982d50036406a148c06b01de0f6487694371142227c2a7883711a6244c2568669056a0a44130863908fe17a421e823907f60374247912f08ad12b64a28af90a4a146c06880d517610a46876854f22de450489482b5016600b422c8639052228645d742918132154469b94ea817303bc05c829115f22bd44259136817312b45d18217177202e489c44ada31a09d45cc80e70aae43d2251c3cb01ca2072152c11f1729065e5d7807b0485062e15282b080ef1c8c03b400d801a065a002c0050315061e002818682af00140ab40ab800a02aa06ac00d01a903ce00680f281630034058408b800a022a24ac0050d2101960068064872f00141cb4493801a1a1a1ffc00507fd121e0028a4a88ff001432841e7801a079a15dc005057511f600686d888e700343654463801a19ea228c00d1b0110e60068676873b00141ce437f800a0dfa21bc00d0fb510ae002879e8833001420c4425800a261a20fc0050d6908160028204883b00343744407800a26421fec00511010fd60068b3c87e700342694147801a051a100c00d04010f9e0068c068233001408c43dd800a39321eac0051ae10f3600285a2879300347f243c5801a280a1d8c00d0c9d0eb60028dc8874b0014362411f800a047a1d1c00d18590e560068d1c872700345fb438d800a3caa1c5c00d16910e1e0028d44870b001458f4383800a2c821c0c00521550de60028a9286ef001455a4375800a37e21b5c00d18d90d760068a5286b300342394355801a337a1a7c00d177d0d2e0068854867b00344de4337801a260a198c00d12fd0c9e00688de86430034431431b801a20a217ac00d0e050bc600686b085cf003433842e5801a1862171c00d0b510b7e002941885b3003439d419f801a067a168c00d23b90b0e00682f4856f003415b42b1800a0ac215fc005096d0876002821c855f00144b342ab800a258a153c005155d0a6e0028aba852f00145584029801a00a214ac005154d0a4e0028aa0852300145474275800a2a8a12fc00515810956006829484a30014556424b800a2b22124c005158d090e0028adc847300145524235800a2b5a119c00515a908be0028ae0845300145674223800a2b6a10dc0051521085e0028aaa842b001454a41fb800a2baa0f8c005159507ae0028ad083a7001456941cd800a2b920e2c005156d06fe0028acc801b001400641b782fa360a0d3c4031805007600e8959178d068e08b801780aa005a0d0d46500aa08a20cbc6eb04e906461be8a6a83170a7415840c9900a4a7c83f82ad0191056e03d818a80b7122402d40fb86a20d54068405b80b61a644c7405b80aa12c407d805b12320a141578803001a1a640a687df0dea179a07dc0fb01fb121412740fb8dee00e41b740d381fa03ec0ad8005158e2e5c03d818b1902182464187f12b5631ec06981071fa623d42bd91cf1f8d034e00280d3158d062e6df933c82b7001407d8ac7172e01ec0ad9031095631e20adc0fb165e00145638b97106620c47e9884120aa23d48d4933d1906320438b869f0e1e30240ad870b0b0e21a44728c7c82b71a641cc85730d8103ee07d815b0d3e0c820adc0fd21ae24f42a780fb0d324854255818a81fb0cfc70f869f148d03ee00287ff030e03ec70f893d21ae154490a84ab239e329456b874d139103ee402871701f60cfc3f3869f249503ee00287ff030e24f42a880fb17522b5c03d84ab1392329207dd0d7000a1ffc0c3893d0aa2064434184ab02b6065c07d80fd174d065e00290d70ffe061c49e855103221a0c255815b1386))))) (q (q (q (ReplayFast.packedGroup 6 0x4849f7411d8d7a107c0c783d3114220dc08e8fcb20622fd208ec7f3165a04744e4855701ca2c1a138d107035a0cfc2408475025a00e434c820b00060a04364873f09ca0b6c131828b0706136414682710f7e01fc2018d8706d636b428b8b4d162a2d4c95e8b3285b71bcc140c20b220e06b434f848108ea04b440286991cda1d2c22487110e260b6c200828105c6271cad3891485c70a7490942db900a1a7c736800304161a54145840104e506b634f812d220e03260649464825b1a7c34a8805025a11d424082e305b606b43a8907f0fbe16fc27284d90ea60a042a28393026a14b413e801d108a37021c9c039137106b6171834105b604b434f86950956201419f82bb06ca04ac7368ba70fbe13640d68c3c848b1d2c13e824485b71a7c096848107620cfc16d42e38d3e04b4240869905c60d2e37587b4848b100412242e387260ecc1ca412d8d3e04b415a834b05c60ece19f812b196d04b6883824f025a1a7c9b68340825b201434a84ab271a441c127836505760cfc1d8871707124e0413d812d02d6102a13dcc730c664054156827a87131084626801b081622941c4812c82573d6486b812b04e90ec640286990dd619f447c82031e410e5634f8cec87271a7c1a5ca59174d0d163c3883886870ab43e6434181a60d92193c07f1bd90c8629080d082cf0824326412182ce04847d042e9810209d2172c64b27090b8e883824e85773a941b7429781c6041a096c98b007304b434f80388347063c00e418799061ffc0c340fd81ba21bc0d140398072121425880fd091212ac1b6836f01a64db44c08c3d1899063e4df807f083d05ee296891e828b06ec3c2814480471bac0114167887a10c46f141219be610cc7d4410585620a74075c0dd0391031698182b0813f09f47444035806a382202ccda1025a0a146d0810f00ae016475b91070852359c244847b013e027413f83cd0fba55ac4b783ef01f2518441083f10cae1cc469288ab1e4e242c699409f92a2368204eceaf108a3682039c1bb00664982036c75f2019018e33580e507964dbc0da8e512a56041447788fb00da01cc82c90731256187c04b8063013a016c1a04063aa722064686809f10b9016e0728193031e19ca011c047041653041728ee2801b008c2a78297001a03ac60880e70ff615ec47a8fd3230a2dc2011c0c50046016c00680c50046018c60a80f703fa03ac608829708b2042e2928b3e81870e4422c810b1431018e0118063161e0034062829701d630442ab839108b2016e02d8a1880470a5c0318b0f01d63044006866901ce30240118c150aae506c672843521e9018e061856900c60a5c00680c501d63044090816701aa303488d851b18122cfc0bcc459020504862b48297001a124406280eb18220e4422c8103057d030e2b481fd052e03ac608800d0a4a030c6048b3f08b20314081c0dd1431018e14b800d018a03ac608856b00461fec07b81fd0a4a2cfc031845912ad03de1938ce8818700340618296801b302c07b84a9181203ac608800d0bf22dc2006c297181201f40758c11040630543f781031182244c8258bcf0a4601348c181b50d12110c00680e10c7a06cc0b24103981203ac6088203182a1fbc47a8c1281ef07f40758c11052e0e6c5b840eb8956302c07584b1181103ae14b8523018701f4081405b81660a5c06e8b0f0186304402d84ab182a47fc60540c381ba2c3c23d80b30d06030c0758c09057e04843dc40eb81ba2c3c05982970952302c8a08fd311ea03aa061c7fb0d060a5c5e790911af219ac87785570aa620bc41b8c15033a416448e80230952358c0bc90728047302414b80f703fa14840118c110bea030c41a83bf00fa00340264121982210144cb8b708207008c260829680471fdc3f881fd04063052006c2ad161e3044011800d01d703e43fd933d2352554c0fe8c150f5a303a011c02318221fec0908c0102f64cf460981fd03ce3022011cc110ff60a5c60a8557234e040c0bd81b900463002006c29701ce302c0fa88f51fa630443fd800d231612a4604400d98220a5c08481b9001a0aec1e180ea801b0cfc2b3800d1dc905ee47a8fd311de0f1c0c98297103205cc08341218eda0a5c60880f90ace33a40fe839b0241008e14b8c150aae304483888f120aa1fc415d802302f601ec3b842bb982a155c608907111de233c1718c0f0576485a171c2970ab644ec3df917118150aee6088c150aae41c447788e3027204fc6079145052e41c447a8fd313be048403d918520620f3a075c29713c6277c60a813f02720b5c600855720e223c482a80f90b360aec0758c0f04d6174467142d78aae41c4478890520aa23bc44788fb0fe20f1cacd922b032646e43af8895016a1e4435483eb09460b8c40c42bb93be278c14b93030b3603aa101c2b501ef0b5c32c84290cfa1bac3d685671026080c15d8d6906ca03dc20184011dde122c1a591e90ede12b427581a398ca0f2207bc6590dd6159c6b488130416200429d876701ee068c9c042e381c60eca16dc6eb0a2a289c435846285af031462042bb84160ef434f86eb1002285c3a842b7857e11d43dc42b5877a082e1058c990cb21a6415d428986a624f2143d18501dd09ce3b4821319f209cc17142818d320d0a115ca1507b103de1f280f6825f08ac097424d808e14e2122c6991d2d001e0ff80068417) (ReplayFast.packedGroup 6 0x3adc035809d008e10a401d83930b664ae495b805d1ce23ac41f888a7115a22ac4598903121612340428eb509ba3afc0ef80350f923ab430d82ff09ae3a642078eb883bf0a143e48eac810b00ec95b805d03be4ae4035809d07de3adc16e8989075a186c0428b6f1f6e377c27381ef06fa1fb49104393808e3af21c6c78b0f123c4a173c17d199508be317822e828b16c40a24279853601fc5be426f84de224a0cbc28f00c505fe0bf8d01175d05fe64180d982fe441c0cb80d91b410956247824388ca085a0cfc569033e11a424740d981b205ac06387fb0486196419f893d2192332c91681130a9e227405981f501ca32ac4208bf3030604dc0dd8b4725c652f438e93bb08360954278848f08ce0c6a12ac40108060954173802908ce09e404140d9818e1fec19f8cb3032e56aa065c0d90196124a1c4c6430c8a160c36885308523242403140b995ea0a4405c437f96e246345774105897e03ba003c0070209031600380c4850f001c143418b800e062a05cc007017108fe003823e8523001c14842b7800e0ada002c0070009031e00380c68107001c0414089800e02221b5c007092903be00380ee86bb001c1ce4345800e0dfa1a1c0070f5d0d06003842a8673001c20c4321800e1092102c00704090b8e00383d485b7001c1e642bf800e180215dc00715190ac6003838c855b001c3724281800e3f2213dc007113509c60038c28849f001c9f44247800e22e2122c00717f908be00395208453001c4254219800e2ca210bc007057d084e0038b1883f7001c5f141cd800e32220d8c007198106b6003822e831f001c114417b800e2cda0aac007193905360038c60825f001c64b412d800e07ea095c007186d048e0038a628243001c533410f800e28e2069c007147903260038c908177001c64f40a7800e0732033c007185d018e00382b080370a1406d856701f2082ca52836f0035015e0d880288037033402b84c301f21edca52911d04fe082c00d8063014e02ec033858511a9019ea808067043a2a2a05dc20b00ae03e488e94a50f6e130c13f801b00c61dec1fd8ee500ee3a247578ebd0c3e02ea053cd73014e2ffc6d08e4702323ae40de8eac80c7139426e886f02aa25dc09185e3067225243d0401b81f21edc36494a5223a053410581a10afe03440978bff1b42006c0148063014e048c1ae8eb680c7121c249932316e9006e00380ef003625dc42780a71c8e2d744ce899f052605f4031405781f2043c6b38057000e159c0a683cc817716cc81083f8811b0394070930c80fb087410c4039809e1d42003c4b10d3e441c09680390b4203241f780bb0256001c48d8aa9013a02349b489d700f90326883812b049d02ee064812b000e02ec3d940c982f60324096803980723982064d107031e001c0648e1f09024db205dc1710e42144c09580ba8193441c06480d3003a001c70f8121031f04ac62a40d3819204ac2558db701a64db423a87bf031e001c0958f95251a034c0688683055a1fdc5ca8c67286e2d8457a89a3134e19b20c7c0c9095604ac6db80d326da11d43df8007045a0ab41908b9518ce1b9ca1b8968819304ac00384ab1b6e4fe461a407d825603240cb807d042d061e1a294808257001c095836c82f71684096415784fa390a095c12d000e00e434c84ab0d421a540958399051a055c61c92150b420ca48e78c7282af034c19f8007009e36b4040945121ae0e5a095c0d30d3e013c11580d3095604b4027833f000e0be461c83bd048e04aa096c12d055a055c0038a010f41055e09681571d6e001c7724157825a441c003869f07c504b6003836e823b00740bd40c9830e29fc0408da0800f047401c8699051a441c096869f01920474003803902ae063c34f829d042612ac9c691070d3206b42164213900a1a543e68213023a001c34f8039090207b42728e6c835b047400391070d3e08ac255818f271a00e40d687870f164db424081ed09ca1a720d6c12d000e441c0c7829d0cfa09141b28325035a091e0408dac835b173c48a418f823a001c883867d025a1a7c34a880528ca063c0d6824505760d943ea827b270224544e34245823a001c01c9426835b1a64ad3848105dd063e34f8007220e04b408e803928ca055e069942706c9047600383bb000e441c34f88050d2a12ac1da811d035a0aec1b28157205e0e2436a41578d3e047488384ab271a1b5208ec69f01a6441c09683650191004e1e18b8c800f1a7c0c7910705de1a7c883812d000e0474375801328b61bcc1314013823a063c883824f060e0d02003c695023a1a7c0c79107049e27b43ab833f0dd6004c255822d271a4db40698187055a091c00394e7127a1c3208ec69f100a1d2c0c791070956315c9b68751067e39b4009812d0d2a1a642288813050211dc2ad8637137609747534013a20e1a6434f854f0696063c34a84ab0026315c12789ed023a00e434c848f0c620ab40ab846d0eee30120abc0390d32055c146411d8d2a27b43ab873f067e1b2409684ab100a0e6418383c3206a0ab408e40138d3e063c9b680d300721a642a7848f137e0ab4638846b048a1bcc76e8fc30025091634f818f100a1a64228418f8d3e201423a8271031e0912140c34328e9063e1388399220e06b419f869f0d2a12042558475025a1b2437589ed060e0f0c3ab82ad0f7e04744cd83410243)) (q (ReplayFast.packedGroup 6 0x2d8a071cb970076149c01d8725057e551c1cb8212807700ec06e80e3007615a407c80d102022e8c13a80ef143212a422c8b9901862cfc2a88bdb01aa2e72071c03b036603bc0808ba30fde268c4d38275172e01347ae91830066038c0708ce1258604ec006403b81de09d44d389a300762e240808ba315ea2e54047c1930fde155c423808e8203034410181e7172d00ee068803b028204045d141418076050410fc77704ea03bc2b19191229a48d45cc8459167e131c5ed414181de09d40a087ef007614a457a91a90aae23bc47a88cf1fa6244c2548b990722487c6728d6f206245046b2863d118a2034486421b8902115a0a0c0ef0fde09d45cb803b0a4601347ae821f01ca00345b18141260a2bd201dcb9d01de00ec5cc866904ea039c3fd8f5d172e086c57a855319ca43d44ec9300843703bc13a803b1732039c3fd8f5d172e03e406883b9174615442b480c2807712a4077821b0075087e4d189a704ea03bca9d83af061a2d8a10dc397080a03bc13a8b970a461fec60988f3117e10fc1f7918301663d7407080e32296013406882031746268c4d380f90352086c2ad8b9c843700cc5fc811b2226257201dcb9704ea1fec01d80d104062e8c2388f5d11de07cc07288e316c61ee4190845905062e7201dcb970e4a148401d95471e05084e8838dec83fb12a45cc41ef92724dba0f2c90f00c5077e0058426838f15a450c403b8e4a00ea0e2cf1d1d5d06be46182bc8353127410b4177861e3edc006414382a2003209fc38b0019047618882e100190466189800c821b0bb418a800c820303e43d640f7856a0032074c5a10019024e0d2855f235607fc8c382d080cf03d420e81e4801b05dc033800d0126086a006c00d0286019c8c6829b01f2082c3d6839913aa0712055c55d0201024e03180670cfa00340558093054d02ae0339305015603a449e4093812603a61ad82928127019c006867d05360e7c993904106ee0354055406780ce018a047c051027242f2033c067001a04742a787fb01f205dc04781b3231a154c049813f186603a40bf827912fa17e4613913b13ca0f0c6d189511d9903a6033918d0ff612a44e18c2681271eb410180f71831023e0bb811d0a9e023c101810c811f0034033811d0ff603a408c855116fa0d6ca2088a111ee024c61384a9011d046608e800d00ce2ddc1ad94411142024c61189af09523d9a074c00d01d204fc08c835b135e044c58884a9162503a6982800d02ee035407481a906b62d6a0d4c00d02ee03540748067286e44e429188a10fce234c0d440e980ce510486b88a10a46234c0d4848701d2305a0d4c11d0a9e019c07c84a902061164894872c82ef00340a1c95303f9027e04f9344827f0dfc5be411d80ce41c447d88a3001a51047728067001a43b41cc907111f6228c09f9441067e050c981815d285e195408e415da0fe0154a554143801a019c32a8b5a827f019c83888fb1146003487694410732082c7724051a0e223c482a82d7027e0142095c56712d9043633e8023162101be0378296820b17ac33392c680cf003403382710f1a03ba033c95303fa03e403387ad239e04ac12289d701aa084a033c95303fa019c0828213231a154c09582bb067e26b2082c0670cfa04ac2a882bb06b603ba080c76b223a24d2061c0e70ff6030a05ac4591431027e1f486f507e9027637588f8812b151c26d848e81271fec07c88f7106e234c2be857b228240c46b791290a9e02cc219845914323d9a047cc1302fd02367e79144810b00d46d040739b4200d4883406d898e203c103854680bb15a47d5405b841e1e5419d40598fba0a849da403b8bf6041201bc037194207ac0aa803b167246a447a891311de223c82c85570ff62914520805d17ca19ac072821f1af246945198299248200b405a804b0c3e18f42ad805b00b2318c14f81c72479017601b8ca102aa00ec59c91a911e22414477888f0aae1fec147855b00b2318c14f8847112a14043af86b906f64c3c31e88eb0f21016601b8ca100762ce42ab81eb02aa44ec3df8c8b08b20e4200fc137003d00ee2b181a502aa1fec01d8c8b08ca46448a981a90fae12e42638101094e324c25484051902266428b88f311c2057c281403b8ac6069407c81eb02aa00ec2a384c71926446c0818c80807705542b181a503d611642368b3f01ba1dfc19b91aa806f07ac0aa803b16723f3484b80370ac900ee2d0803b001a05543fd814100b2324c77288b480b306bc63183c7031a15843b581eb02aa131c2a2845908ca322c07386690b8a05748088c46807705540f5854b011e44fc01bc45919162cfc263877e806b01ac01a80591c1100d6035809d006a391c0238ebd006e10a42d983f71156229c7f988b1105a3adc01d805d0d92015475d806d1d1234540398037085216cc1fb88b1105a01ac0b280bf012a024c0bb883a80e7391c0dc827d1d5901b648585b3006e187c405902500e615b494886470d0a0234036405d9c8e3af402e8e890282264a02ec27d05d900ee023803508523af401d806b013a391c2d9803707ee229c75f87d31d5a3fcc04f8197261d00ee023806b013a0dd401a8e47006e10a475e85b307ee229c46b8eb70076135475a811b21ba06e4756805d1d323efc2268eb080bb0c0496c810d06e2202c744403b8166391c75e85b31d7227140a185fe806b) (q (ReplayFast.packedGroup 6 0x63c05d807f0eba40c408381cd01be07cc07280e12a6207ec22c867f094e1014220843f0be6059202ec2290aea23d448988ef11c600ec2fc8a9f28664b14334805d055e0aac0e980bf04a2092c03688231fee18342308533232612e425d825f03e2178c33c405d8bf24b1433286690aea23d448987bb11e622fc03f81b5088607cc07095311856402415e40018366007c1148037007609240638a1d144205fc7e38c7d0eba037410b805d0c760004124806b018d0006248936f11ea3f4c03780752a620af4466882d000249ca03ac1f3033606640da8075258500f6063863b042e03745ee824900760adc01e80d507321e1c38c84e500f637da06ac1b3006e00040018cef076a458c62d405d81f20172036c5f10c7a1a22035c07b1fad007e01d801f00f601ac00f8101049101ae00f8037007601b40b4816d042a063c03580f90ac60374254824b0cd24b142f4825307f6035450c8e210f26115a0b6c01f00f600ea0b4c01f007605a403d81d282d3018c036816d23fe155c25481b3045205cc8fe81f3243901b60368062816f08a405d81d317ce46949b7406d80da007c01d807b016d01b600f8529045200ec0d9807b055e0aac0c781d3260a097c1e3875f095202fc12588230afa19a4acf88b31fee23bc96288fd0c7a18ec6b288cf0bda214c25e8496803f08a40ba84c102d2007c25481cc803f00ec036817502d2064c9b781b511e607d442085631cbe061400f800c832708a426084a9166105a6114817500da00ec2be88f311ea22fc7e981090166064c597817b0bf205a42214193806e05d4114857d11ea3f4c08480b3020e037c03184c101f2158c0c980c7039a19fc23291910c961f84247833f1a3641fa0c9c21702ea08a42be88f51fa6158c03181a5020e07d406f88f311c200ec33f91530fc212e420292110a06131c63d417580da08a40e9821500c6063c01d81750ac63ee4254824b0cd2567c96285e901ba00dc0c98deb0f0a1e2c6f88da307f6297421b831b08ae1794484419381f200ec027808513a60d5c003c007001905d60c782490bf209240ba919880db01b40b6c1b3016f0e1c2ad8f0080db08a4260803b0afa23d47e9810701ca01b405d8c8d17ce119425487b902fe10142fc919880db08a42be88f51fa6041c07284c1007601b405b84a917bd02de11484c10206155c2be88f51fa6042405b810701c207d40f9806f122623cc47081b3095207345128173217a064c962943d0f761f1433286670c7a479c9668505190a05b436483ef2689064e2ab857d11ea3f4c08381f3217a13042548a25039a040c2148109016e038403785f102da0fdc4538139101105ce1cc930318b905b62ab83fb0ab63e32036c037045215f447a8fd3020e0394084803b11e622fc0b6817300da17e421f81fb02eb1014190406d8486085c114857d11de223c0d98bdd0cfe0c842ad91d300da316c27791470ebe2a0a0b9c0b302d105b62ab8037045215f447a8fd3020e0394260816d042e15f447a8fd3020e07d406f88f311c211943f084052332031c96287c50a0e31ec2ad806c82db198c96381cd0cfe07ea0b4c3ef02c303e42ad825482b71bcc1fd803908ad04160b4816d083a076a081c4a9145100de01d8105006e040c292839b1b1a092a081c4a9020500de082810301f200ec0f5807b02b607ac01b80e7206243d4417854f12d6233c0bc912882b712a464540c3818633946b790310bd21014035821a802f005c11d4155895232320a0c4a9190d042e1358062820b055401d818f06c2056a081d3690076040c0c780c702aa0d841724103a20e4da415f95470076040c0f583271901040e3fb910726d20afcaa3857d258a23cc3e289311766387c6f68101807601fc17440ff80c6062c11f890f14f60b543be40e3aaaa018a055c1bf190e01ec884408f8c160cc41b3917c80bf0eec006403b811e017c01d8ba30aae154457a8b9d19c2087c7b4403b80be153c047839901f200ec39280ab0f6e2bd4081871880bf03bc13a80e300be11641c881fc80bf017c57a80f901c6027e06e81c680bf023c0d9805f172a1684166405f81de00ec0478399013e04149548b9d20e223d448989a3134e017c3e1875d0ec21d8c3dd85932219017e07782750076023c1cc809f25522e744d389a302c241c447a89131fa623cc44480e308521fd443d8b23097212a45cc80e70cd24c0402f914108ba116c20285ef016e10245cd91e310fa486c5c0408f81de038c047806301fe2e2413580c5173a042c83888f120aa040457a8ce30166101a085c08f01fe2e240628b9d00c6154c2a88af520662e8a07fc08f02022bd407f855701562e8a07fc0ef00761fd413a810115ea064c1e380e320e242f489688ef11ea3f4c07f903103f903fe07f81731031040eab884c28203023c01d872519c23b941b78eac815703e4071803b0e4a09d40778553173a0fec00d84a914ca2e6422c8b3f0156076204fc25d007609d4077826b16c614940f7408f8076023c1da83af076e2bd400693bd1745023e07782751346269c5c4809f077a0eec5d1808f15e9027e5c480f901de09d4071803b001a027c1e08ba30ebe05d42a78103095211640858b98813f00345c480f901de09d4071803b0e4a2bd41e188470ace006c1fd8a19095211645cc80e70cd20e4459f84990aa607640ce8b9d013e) (ReplayFast.packedGroup 6 0x1ec01b80490952153c01382290af623d47e9810701ca23c482a88ef11c612442b480390002148c0bf8c7d018e2cbc5ee8bf900ba09a433f84b908362a6c006848100221bcc1c584ec803f00dc0b580390092009c114800101f200ec031828f003e12a433f910700f601ac2bd8df511de23d444788e31fa6041c08481f30166148c0bf8c7d018e2fe48a184b908b2555c80885e329fe123c0ff802d0022100c01e8056803f085c01c8049004e00dc07c803b00da1af400f8f3100f6009c1408049007602141b291e9080a44240558551191901b6114857b11de23d44718fd300f640c40838109190e32340f980b3016a450a00fc6bd1e62007a035c5231f8d00e601b855b007201ac38a91cf126a0d940ae406b800221a42548ed707f600e40068049007601ec28d83570192021488483d7009e284201cc049004e000401b803b0de601ac4348a7309523b5c2ad86f322b2133407c84a9276e338401c815b0bd20cc42358a19016647fc4fc817a8073169c22586f319da00e418295a680d7156c38a920d268a24d468d8e6c80930004024851b03e1012601b8001009206fc29182490e2a483420983fb268a1dcc18d40498002012429182488093012410a802703a615440c780f9244e23bc46788e30ad205e40a040498002148c124802703a6489c478905511de233c3ae8229031e2c8c25c88f70aa2000401b84a9049619a496385e900c6297402481f102d6555c2f1820f02de0044134802905b600340a983331c4d012627a84f7093607e44804027806e009c07c82030dd6200447c81e718f9009e01b820b0782080c10583b7004e079c06340278406082c1cc86eb0ff6079c5978c5b0a3e1d9409b812b16450006000803704160f041cc80f9004e063c10a936f056a23c400690550f5a161c0df4027800200dc10583c1004e01242a98577032a0e644789055038604dc37580f90a76204c028c4751a360d72024c20303ce2cba013c001006e03e401d80270f5a04040974027806e000407c803b03ea1bac40088f9025e1fec15a807b2312007e1ab800c800300ec114801f00021af42bc88f31082009c024812f166a326c5188a3500d6321c03681f500f64dfc0c281891fae003409b81b902720cfc1a6805118860fb462f406d825e06d403f84a918f901ae00f80270452000435e857911ea3f4c08d803a809308a4000801f0d7a15e447a8fd3004e012403a8049017608a4000801f0d7a15e447788e302f631dc25c914508b2043c06980270cda053447a8fd3095200ec063807f020e03940fd87b9153619e202ecb2f17ba023463c4049804e08a4000801f0d7a15e447a8fd311de233c07c80490922030c10b4049809201e401382290002007c35e857911ea244c7e988ef11c623cc45f803b00da01aca1985f900fe110c83c805d114e33448a2406d880a08a4000801f0d7a15e447a8fd30076009c03780b7116e22cc46388a7007608a4000801f0d7a15e447a891300da02fc03183f11f1a0fec15b40bf81f21204244847707e23e2c7c88461262a38c205bc40d120e17340f4404980f20004114803b003e1af42bc802711de233c07c8d6f009202dc7cd8f9f0902122431d84771f0a38dc7cc81af262902de01d8001004e0124114801f0d7a15e447788cf1ade01e48d288e3016e31e45978bdd18ee12e454d8d990cf20974ac740b78002009c114801f0d7a15e447788cf1ade01e447184a9166231dc25c951d0076113422589c680f3009c1148001003e1af42bc88ef119e00ec03c8405017e325401d80b70002009c114801f0d7a15e447a8fd311e6210401b821d00f64614ad5815f2062037c19f8cf7030a323449981370f7211d409840bf804e000400f8229007602fc20291e914fe162c62440bf84521af42bc88ef119e01e66b78049191a12a40bf404980fe4842016c26b1f11009e00082150452007c35e857911de238c0df81d318ee12e48a28459031e23d448988f120aa00dc01d802d092212a41248a9f286609443dc8405242201e4a648026805b000410a8229003e1af42bc88ef11c606fc0e98c770972451401d803711ea244c0c7806d11e2415412582050cd21174acf92c70bda018c1478027239a35640248851112a3cbc135825e804f065467181c1070604dc3798738800300040d9801f045203e406a81030556074c0df83a50aea23bc47a88cf11c6244c06e814108b212a4125866908ba1a2c13093590902114c1718e3b1bd63e6c05f802d004d05068a181f3229212a4125410382060354000803b02aa4dbc47a8fd30237039c8c2410381aa000400f803b0206154408d410380760354000801f0206046e08080e70281040e06a800100764dbc47a8fd300de23bc47181b3095204040f981f501c2039c87d8103144a4dbc479884100f606147eb803302364b0a080d36f11ea3f4c8c240d58002007c0c780bb025e489c47a8fd3095201d60e680e7050d000600081b3003e00ec03a8281074a4dbc2fc807f11e623d40da88bf1fa6244c070844300d6245ca194075800206cc00f8229007615d447988f5117e3f4c4898075025e326c0df85f900da01fc03581b5088603840b24075845215d447a89131fa600040d9803b00ba01ac0c78a9f01ba0944080803b031e484420283391c7501ae03f810880bb08a42ba88f51fa623cc45f803b00ba)))) (q (q (ReplayFast.packedGroup 6 0xf6a037c0430689013617d82fd1da613b431f926b2a76508403f84d1040e4174a5e401f848e004413d401d889e085a00cc00106f2086402d82ad2999003e037800f000203bc00e833f06a60d7c1a4800d01a2007c1c28019207e44e200fc001003e43b41cc8b95021601345c3918d15e1013616288e9040e0e3a00fc0ef01f200043fe86f3005a04d4291804d286e06f41c68b02803b00040779441113a228444188f70dda53448388953026a146c2a7801d178203448ac923507f61b2437982cd09d2003409b82f68033000407787fd08fe15ea007c00f003e006406e839900f2042c07c828c801f006403780ef00ea01e428d8ce1001e00341678b8e80f301bc00c800112a6034406e839901f2435c19f835301460034075871700c62dac14e826d028e2eb203ac019073203e406e892500c500660009437003e03bc00080f90952146c007829500322ec2016c01119d9003e016800e80df168403a800d00020d4c0779441114223dc424806f073201e41b786ed010a079c57b4085900203e404e858708fa2ea203cc00d00020d4c75b8525135a0342037c20b01a20dbc292806e80eb0f041058d5080df05640064019a26a43b489088a10a9e02cc46991711431004602a806f003200441dd8b4f001a0ed413e81cb03aa077403181b300a2011c5bd842905e2053c8ad82a914364014048832f02c6071200cc01100aa18145a7844b00c60064a5e86dd041e242200cc051008e182c02a806f0022057413e8001050a2d3c1cc8605095201e4198801900ea123a00cc055169e0cf4031800104fa05741cc805108ee139c09480ad273219340a98359099a213c00c87e5010a43b203cc0470b3e18dc2358477256a4562008c06300220a74302860b008e01e40088063008e243a042c35b003901e60ae8055169e014423d848902ee18dc9ee405b98de2c9a008c15d00aa2d3c03f844b00a21154008820b008e016c254807880ff018c071820923f501e6031828f00f236841528da11e7e3cd479b8f190b662e2c0434079800229fc0518229231a0d6c05c405b80aa2d3c00880630002082c302860b0e2e016c044826f01c64e6419882c90516456403ac54f21d9004603a806f00c601540ae8b4f285e00440bb812700f20b4c38b814f0afd01d6031804700e901e60a8806e80eb0374487406f80de0154028810d023a0ebc2258a6b29fe47a4935406f80aa0474028844b032101b6158821680230044031406b9b4a36d46c181111b6501760c3945a80af17dc1c040499d1a3b6c76f842f1c1900f603d841e8077093c097817b0aaa02ea01cc29d28c900ce0198953000100ce291803301a20d6c0004037a1ae0002019d0d7006d009e1358218801f003c01c800110e623ec45187ff15523e5419f83da801f003c08a8001001e17a401380391dca24ec331836f09860e84019854f008e024c1fd80dd276e3bac2d2814f109e018a01cc0470e2a00e400780330a9e032c1fd84a9091e1f1c22584c90a260cc423783368073000486b9437067e0e647ca83d116d900ce000893d067e3e5448d8f3116d9003e0008039103e24f4031854f00661c5452e803b0022003c24940338072207c1b6803528ca00f40078019082a0b64019403d8a9e00cc01dc06302d6297420e8011086e0e8c48481ec8073018c0008f9523d24e1cab7833f082a24f420e854f086e3094137836f205e0cc452e80e2805b018c01685db007210448f4823d1d2100e65a88032805b12a401680338a4a0342016c0630e2a00b45a88709215a09041f9820703fe461c95b402d8cfa178c263800123d2101407c8ce1013e003422c87ff06a60a241ed89f31289009e00f802701de00043ff802d06d60d6c33e83db025a228447b8093244e029a016c027000203bc3ff835b07b6228441b889d108201ec04281b3064624f4089806f021207d4070854f0166060c6128033001a0d94060813b0822208c09081231011009e07780010ffe009c28d835b00f612a44e481b0804f146c0d6401f803e148c063401f803e009c291851b0465009e00f80010a4a148c1118239011619f432a80d9114223dc04992270469007e0008027005a0cfc49e854f0ffe00e4665922d0166037c6128365202247a401d81ed09b6007a01dc36502e247a4808800d01f202cc8838b7f076a40146f084d9035100e6000833f127a3384049836f0cfa1d32016c0010986441c670800d012600b43a68288805b003400083531b41009e0009107174e009c670800d06a201ec6d04027a42a19f448a9107000203e419f893d0a9e0374670800d0752009c6d187190e9a06941218094804f000490a867d122a0cfc5d39441127a154409e8027026e2782013c3b519c20d9438b80dd000219f488381b300f60cfc49e854f01f21ffc665922d0226038410b802709e2123c370874508ce0584010ccb10042127c51b402788ea3ed406088231fe63fdc22f8de9261e09f46dc401f81f206a2000c039003e009c0008a7310d2012401d807b0a36323c064855121ea039c2548ed6803f01240138229000200ec00f854f0ad200b42bd88f51fa600f40248027045215ec47a8fd311e2415401c8037007601ec8188107190e32340e68b3101ca2fe41348bdf09720034aab85e329fe1bcc0b7844b26fa1ce4008838a807b01ec818852318f100b600f80490076) (ReplayFast.packedGroup 6 0x142b492e30082010c39f87450dc206a42478161297a295c0104043850a004c97180050006022433e817f04fa0ed402084d90e7e144410b84751c7a018a020c2dd09d640146ad8de114ea05f403f4013802602241058005008208ac000800f00f20c741274041802602241058003000a0b74063826302fe368c1ec8ecf0c7a00c401181e504fe018c23d828f0079004e00282dd0026022402082ef09ca0bac27080431cda0d2c092864c80830224409804080270e6400980490006007600e806280930cfc1168001001e01e486c83d280270224020877b10021baca658003000a0b74031828506ca09f47da801d00c20c9415b80128083000c00280c702fe1fbc16e827d078608741cc833f0002018c007836507b6007444e88a1045a0a8c192832b10c2212412b820d15720f740c681a323e5008e1ec8da30062008a01dcf011b5e10f478440299b663c3c21e8f048007013c001400b80923b82001c00301ba002c001856907f6123c2548457007601040a78149000a0b7429a8eeb015e18d40d28029082e0d642e084dd06364bf474283690faa06aa005c00307f6115c01d8041000a0b740e581d503c2002c1d184a9091e02a40578b7f00c60aa452e86a5280501060a7800505ba432c3848447266e38b40ea890e807700ec1fd8457000615a49d693b709524b8c00282dd04fa0ed4a0a806301060d9201dc3fb08ae000c00287090bca111c19582dd06de062c0f281d109e227b418d8631013d00ae015806280473b3401183d8804b0b7411894e51ab63a1c0098d210ef6229c1e18ff32431008e6d18e73004a0fda009d4e51ab65044743400380c60004001800505ba0cfc04480230416003ca2d801307520e9c12782df0cf225345a540238046000c007842929020a144a78063051e09f44c6930f10da22bc690945d089e0b8c10d402b94ba2422011c003000a0b74031802b0076003c1b780230026516c13586d3130900ee0158003000a0b741b78023001e018c000800505ba0cfc00989c728ea569ca2d80c50cf200ec1d382df0ffa2d2c6ee87bd139100ae03180010006001416e833f073209f41e9889d110600ac09b82f705e61b24159836f00464df47368167055100ae13e828500c60a3c0018fb5001e5204a3a894f131a187c9878cef10ce1acc0dd88591b2608dc7204003800600ac270845709ae12a4a8e402b800610a400282dd067e0004031828f053a00ac0f280b30112082c95982b91a9a137c03b8de708f600f41d4824f05be0b9c1b9402b80c60a740c58003000a0b741428089256600ac39f89ed09be1df422b87750bca0c6a015c063051e001499c80871bc1000e015827f050a10a400282dd00c60a3c044802306ca0c9411f823d000601049d981292ada3f02020c2dd000601dc6f3847b007a075c145403d9d9e3a2c2a48ec4800701040678002805707941168429000a0b7419f839904fa00041e9889d10c2220c04480230786021409b82f305ee089415986c90d522ae4736864d001e049412b82590056010c038803d1e15021600282dd0112018c147827d06ca0c9438b80850e8a1bbc07f408991520012038c6c9161a01c41ef88ff114e22ac48583890bda17dc429863b1cdd01c63648ed914923b6c0388e8c810b4ce46ad8085010f10a41188d5b1d0e4c3c43688bb115e3484a72844526a634ac2488204810b3ed46da8d931b06367c0a28dae80ff396c3c28e5480bb0b1413581f7040e24da002c005001d009e0db8dfc801335fc1894005809e0034043800905f60c24042827f000a52044a7897b00ba20e435486db28ba0014a2d813700c609ac03f820b02a2009c000407f80c60014136826b02a2010ca2d830905f60db403f808c810b0034004830905f6021c042948128b626344bd8319107102160048087001a0a3406e80b306120bec19f8063010a1c941b1820b1cda1c2449386d50112022e1ec8da315d23b42044c093000102160048087001a0a3401f80dd06120bec019836d010a0c5c099808900360232044c31f07b23b444088e9a80130224006800904fe00140438063068209ac379800d0dee003417e945b011a1be40ed83e706d90226004827f000a52047da808700ba20e404482ef01365172044c009001a021c002806304d620e402e831304fe253ca2d94810b42022c1b1926b0112338408f408b80660fec0bf40899b26349c6d54009801a021c00482fd0112013414680b3067e000403180dd0116082c37880910127047c1bc8ccb043102460eb82cb04821b5a045c28d01ba0bf404585a1011b047c1568db08117036c066835506da075c04281f6809b0cb47644009810e01340048da2809b0034044807705de021c189806301160c940c58a231cda0132045d45d28da0174a08898c8113021c242828c801336cc6d88dad1b2636d46ce872b0f0e160449089291fe620f40cb861f04ce09947f780091aee0002043c00d05f20c141838063050a09f41478fb5011a021c044808b012e4c3c436882b00f602f2046cd831b6a36b46d98db11b3e364c7198d9c81173a4c0be8e4281133c140be8e58810f37f40be8e148033018c6cc8018810b51cc0314019823e006202dd2cb00b5020e8d680f5164901fe27c83c8804f009c4f0837880f30204007406f8ab63742032c47502920fec102808300de03cc03240758686)) (q (ReplayFast.packedGroup 6 0x1c1ee400b81ee000c002805f001205fc000801300e646341ee4009800203b400740038cb2000c00295470e82002494280110016037401f80a72a7e0172005c65900060014aa3800d0416002a008c65900060014aa3800d04160024027800100aa089c03c817f07520132006c6590006001400780010bd20cfc1cc83d3113a218412c822d0039002632c8003000a551c01a800904fe11ec03640098012196400180052a8e03dc005c27b00a20a34020810b0ade058477d40098cb2000c002954701ee003c00080510bd20cfc1cc805f00720f4c44e886104b601e4037807e800b002422a80048013002400880148013001402a800b001201440238001001e0d6c2148eaf1bb2003200ac00500aa002c004810c8023002c004800500aa05dc0088051008e10a40008023003e3af47568eaf00c20ea46ec810b1296187c744400d9d5a3af475f87870135002e0028055050a09f40028051008e2dec0048429032e004c0104009800a1154005800500a2011c004800d01ba14d40f284a5005a00543a08143250a053c1e44015801a256c004400d800a00240068741002a005c00c803f014e4a1200cc017002a001421d800b001a0934392800100120cfc028804708520a342e98095094a01046d18ecf1da20f6473983d31c163a6c76480b10ade2c74110804b11421aa47638757114e225c73783351a7a1e142da80990a6d005e00a8005001a18140058009008e07943ca803f00b90056002843b0016003412687250002002419f85e9008e10a401d8015002e09fc04683470116016c10c4017801a003c002843b001609343928051008e10a4146810b045e0cc43518017023e01aa00bcda31da2517c1ec4015806a182c3a48605087601440f2818b16a215bc17a8489014100364548197002e002c004836d001a003c01d8047085200f400a8071004a09fc00d801900ca368c1ec8355006200aa012c009002a001401e8071002e002c023828d005a005409f835500d1005e0028001067e17a41168017001e01d4a4982588017002401c8399000a0144023843b16f604dc19f85e9085209f414281970002174c01281b3039607841da81d5250a142c00783170c0a002c1e983f7113a229c45588611106215c485825905ee014c1168091014a077c7768ee919ba3a3a012c0050002002401c8399026e10ec19f804707a6227444182f3056600943a086050c16009c3eb818b07fe4a1426b8059078a1ea2013c60b0c0a1d04161856f069e1ea2012c3e10013001401b843b00120ae445487490089002601b8009000a10ec012809700a2035c01b836d048e010c082832900ce0014028804709e235f40e78493005a0272012c005087600bc0128749004e0ae4022c0050c16014431f8ed30146024c1a7809e804b001421d8051005e01dc3058605004e011c214827d050a00940229285064a13b476980a301064e62017c8a9004f000403180270013001421d8119006a182c302874100a2011c276800901124e641a7862d011d009e002843b00a2003c19f85e908520e6402483d3113a065c13e828510c2096c017807b004d00be7298ed91e0e3a8c0178e92804f00140288429004e05f4725955902ad018e01b836d000a10ec042800f00020cfc2f490c9113a218412d804d01d2047a01bc0050876003c0288001067e17a4023839904fa0f4c44e886104b6065c03b842909e211dc01b817d1c86396472785491c950016023800480bb0b7403e400d80c60174006400980120032047c08f00c5016602c806280cf00340338062814f0b7407e40a585ba40ba051c2dd2815027e16e8272813b072400640978f2e003204ac06305ba2612049c36700c502462278062811b366403140899c020032043c2dd13fd02167b7800c810709dc031407f9e860032038c0f100c501968d6806280c30b74679404985f20032021c2c7001901061508062807b052c006403b85f6003201cc305001900d61b1800c805b09b4031401582a60032002c003002a000c031800f00720014007800106b6101c14784291d123af40168eaf1bb2152423d8eb2805b1214203402b814a00f2014c00106a2003a011c0fb000100160028003002b00d4009c00106b6003a002c27d050a001400994610852000c0008063001e0a3c18183511d5e3af400a8e888027004c13e8285000a000c3a884d90002018c007828f06060d446e18da11d763af47448eb5261e11144368eb11176541a010cebd1d1238247578015a61e219400a4013800a0a1413e80630852000c147800101f6368475d8ebd1d123adc704930f10da22ec4578d211d5e111475895071d6a136c4b24005801a000c016800d000a0c2c0018964800b09f414280630006084406894650606259417f8005203a163411e936302a611cc23a8b84800b2c34147891b0e123aec75e8e891d7e3a6475886a91a25000e02780130ad2001416e80030026008401182ef011200a4115803b0f1619f41b2807901ba1c6438b8dad03c62452011c08900060084009800505ba00ac7668181004603740f2402b8cfa05fc1d480008043004c2b4800300260224142802105de09f4020853f0daa085c0d38a6d08721cbc148402180060a14009808904fa008402081e103aa072c10b819f01e60b04015404183c2072c272937d00c9008600983b5050a000c044867d02fe) (q (ReplayFast.packedGroup 2 0x1cc040800b04163ab41d4817e801700140078003000e00a4039808104023af40cb828504fa3824744930f10da22bc40b8d211d5e085c2488475022d001e00780050006001c0198cc50013031caa3800f00e6015c75d4007800a03dc004817f001600040079107000603e400980731d7a3ab43c383ab0342) (ReplayFast.packedGroup 0 0x3000a001c0008033010e0022000c007001e000c00280010052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34302 : (runProg 6 (evenMask 217) (s34302,get4 s34302 0) p34302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h12 h18 h48 h76 h82 h84 h86 h88 h96 h102 h104 h106 h108 h112
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u16 := (R u48 (R u15 (R u12 Z765 12) 15) 48)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34302 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3291 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),Z4464,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5521 u96 96),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2678,Z6891,Z2678,Z2678⟩⟩,⟨⟨(R u12 Z161 12),Z3564,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4704,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5715 u96 96),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2855,(R (R Z7185 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3771,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1321,(R Z5071 u84 84),Z1321,Z1321⟩,⟨Z2203,(R Z6152 u108 108),Z2203,Z2203⟩,⟨(R u63 Z3023 63),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u12 Z585 12),Z4142,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1479,(R (R Z5236 u84 84) u96 96),Z1479,Z1479⟩,⟨(R u49 Z2511 49),Z6713,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3189,(R Z7726 u108 108),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4515 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1813,Z5560,Z1813,Z1813⟩,⟨(R u49 Z2712 49),(R Z6927 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1159 88),(R Z4770 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2009 104),(R Z5752 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7221 u18 18) u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z429,Z3842,Z429,Z429⟩,⟨Z1364,Z5125,Z1364,Z1364⟩,⟨(R u48 Z2259 48),(R (R Z6196 u18 18) u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3063 127),(R Z7389 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4206 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1506,(R (R Z5266 u84 84) u96 96),Z1506,Z1506⟩,⟨(R u113 Z2536 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3216,Z7791,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z962,(R Z4545 u96 96),Z962,Z962⟩,⟨(R Z1843 u40 40),(R Z5600 u96 96),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2775 u22 22),(R (R Z7037 u18 18) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3656,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1260,(R Z4838 u96 96),Z1260,Z1260⟩,⟨(R Z2104 u42 42),Z5825,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2955 113),(R (R Z7238 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3878,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1395,Z5152,Z1395,Z1395⟩,⟨Z2340,(R (R Z6230 u18 18) u82 82),Z2340,Z2340⟩,⟨Z3106,Z7642,Z3106,Z3106⟩⟩,⟨⟨(R Z693 u16 16),Z4318,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u86 Z1546 86),(R Z5302 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2593 u82 82),Z6819,(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3510,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,Z4628,Z1038,Z1038⟩,⟨(R Z1894 u38 38),(R Z5660 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7119,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3719,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1291,Z4891,Z1291,Z1291⟩,⟨(R u106 Z2180 106),Z6000,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z2994 106),(R (R Z7256 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z524 15),Z4002,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u12 Z1414 12),(R Z5210 u84 84),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u102 Z2382 102),Z6572,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3136 63),Z7689,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z716,(R Z4378 u96 96),Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5458 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6851 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),Z4474,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1782,(R Z5532 u96 96),Z1782,Z1782⟩,⟨Z2685,(R (R Z6905 u18 18) u82 82),Z2685,Z2685⟩⟩,⟨⟨(R Z190 u84 84),Z3575,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4724,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5729 u96 96),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7190 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3810,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1330,Z5096,Z1330,Z1330⟩,⟨Z2229,(R (R Z6170 u18 18) u82 82),Z2229,Z2229⟩,⟨(R u63 Z3031 63),(R (R Z7287 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4166,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1491,(R (R Z5247 u84 84) u96 96),Z1491,Z1491⟩,⟨(R u49 Z2522 49),Z6721,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3196,Z7739,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3376,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4523 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1818,Z5574,Z1818,Z1818⟩,⟨(R u113 Z2731 113),Z6971,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1181,(R Z4782 u84 84),Z1181,Z1181⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5766,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u49 Z2921 49),(R (R Z7225 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3848,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,Z5135,Z1371,Z1371⟩,⟨Z2295,(R (R Z6204 u18 18) u82 82),Z2295,Z2295⟩,⟨Z3083,(R Z7429 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4212 u84 84) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1513,(R Z5272 u84 84),Z1513,Z1513⟩,⟨(R u113 Z2540 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3220,(R Z7843 u108 108),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z966 u84 84),(R Z4550 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,(R Z5607 u96 96),Z1848,Z1848⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7042 u18 18) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z281 86),Z3666,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1265,(R Z4851 u96 96),Z1265,Z1265⟩,⟨(R u106 Z2112 106),Z5860,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2965,(R (R (R Z7243 u18 18) u82 82) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u106 Z492 106),Z3883,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u12 Z1400 12),Z5167,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2344,Z6412,Z2344,Z2344⟩,⟨Z3115,(R Z7655 u108 108),Z3115,Z3115⟩⟩,⟨⟨Z702,Z4330,Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5310 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6826,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨⟨Z139,Z3521,Z139,Z139⟩,⟨(R Z1048 u22 22),Z4642,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u102 Z1901 102),Z5669,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2814 63),(R Z7164 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3741,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1298,Z4901,Z1298,Z1298⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z6036 u18 18) u82 82),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3002,(R (R Z7261 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z550 79),(R Z4008 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5216 u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6612 u108 108),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3152 127),Z7697,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z720,Z4398,Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5465,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z6861,Z2647,Z2647⟩,(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),Z4492,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1796,(R Z5539 u96 96),Z1796,Z1796⟩,⟨(R Z2695 u84 84),(R (R Z6909 u18 18) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z194,Z3591,Z194,Z194⟩,⟨Z1141,Z4754,Z1141,Z1141⟩,⟨Z1977,(R Z5740 u96 96),Z1977,Z1977⟩,⟨Z2886,(R (R Z7194 u18 18) u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3817,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1338 u82 82),Z5105,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2238 u108 108),(R (R Z6182 u18 18) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4178,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1495,(R Z5255 u84 84),Z1495,Z1495⟩,⟨(R u113 Z2527 113),Z6728,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3200,(R Z7761 u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3393,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z923,(R Z4533 u96 96),Z923,Z923⟩,⟨Z1826,Z5579,Z1826,Z1826⟩,⟨(R u113 Z2743 113),(R Z6996 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3641,Z244,Z244⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4815 u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5777,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u49 Z2930 49),(R (R Z7229 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3860,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,(R Z5140 u96 96),Z1381,Z1381⟩,⟨Z2313,(R (R (R Z6216 u18 18) u82 82) u108 108),Z2313,Z2313⟩,⟨Z3091,Z7488,Z3091,Z3091⟩⟩,⟨⟨Z669,(R Z4224 u84 84),Z669,Z669⟩,⟨Z1532,(R Z5286 u84 84),Z1532,Z1532⟩,⟨(R u49 Z2546 49),(R (R Z6761 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3225,Z7849,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3464,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z979,Z4568,Z979,Z979⟩,⟨(R u104 Z1856 104),Z5615,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u86 Z2788 86),(R (R Z7047 u18 18) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u86 Z287 86),Z3684,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1280,(R Z4857 u96 96),Z1280,Z1280⟩,⟨Z2135,(R Z5934 u108 108),Z2135,Z2135⟩,⟨Z2978,(R (R Z7247 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u106 Z504 106),Z3919,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1405,Z5181,Z1405,Z1405⟩,⟨(R u48 Z2351 48),Z6482,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3121 u108 108),(R Z7678 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z707,Z4350,Z707,Z707⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5421,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),Z6835,(R u49 Z2609 49),(R u49 Z2609 49)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3536,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u86 Z1057 86),Z4676,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1917,Z5696,Z1917,Z1917⟩,⟨(R u127 Z2834 127),(R (R Z7176 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3759,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1307,(R Z5060 u84 84),Z1307,Z1307⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6104 u18 18) u82 82),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3006,(R (R Z7266 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z557 79),Z4030,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R (R Z5224 u84 84) u96 96),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6660,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3163 127),(R Z7707 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4418,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5471,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2660,(R Z6877 u108 108),Z2660,Z2660⟩,(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),Z4508,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,Z5546,Z1808,Z1808⟩,⟨(R Z2699 u84 84),(R (R Z6914 u18 18) u82 82),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3614,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),Z4762,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5745 u96 96),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z7215 u18 18) u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3829,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5112,Z1343,Z1343⟩,⟨(R u48 Z2248 48),(R (R Z6188 u18 18) u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3056 127),Z7332,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4188,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1500,(R (R Z5260 u84 84) u96 96),Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z6746,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3209,(R Z7771 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3399,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,(R Z4541 u96 96),Z941,Z941⟩,⟨Z1833,Z5586,Z1833,Z1833⟩,⟨Z2753,Z7006,Z2753,Z2753⟩⟩,⟨⟨(R Z268 u22 22),Z3647,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1247,Z4824,Z1247,Z1247⟩,⟨Z2083,Z5782,Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R (R Z7234 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3868,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1390,(R Z5146 u96 96),Z1390,Z1390⟩,⟨Z2327,(R (R Z6224 u18 18) u82 82),Z2327,Z2327⟩,⟨Z3096,Z7637,Z3096,Z3096⟩⟩,⟨⟨Z688,(R Z4244 u84 84),Z688,Z688⟩,⟨Z1536,(R Z5291 u84 84),Z1536,Z1536⟩,⟨(R u113 Z2569 113),Z6785,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3229⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z4584,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1871,Z5650,Z1871,Z1871⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R Z7051 u18 18) u82 82),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3701,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1286,Z4865,Z1286,Z1286⟩,⟨(R u106 Z2170 106),Z5982,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2989 u42 42),(R (R (R Z7252 u18 18) u82 82) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3978,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u12 Z1410 12),Z5191,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6549 u108 108),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3125 63),Z7684,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z712,Z4366,Z712,Z712⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z5443 u96 96),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u113 Z2623 113),(R Z6843 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨Z157,Z3557,Z157,Z157⟩,⟨Z1065,Z4690,Z1065,Z1065⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5709 u96 96),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2847 127),(R (R Z7180 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3763,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1315,(R Z5065 u84 84),Z1315,Z1315⟩,⟨Z2193,Z6132,Z2193,Z2193⟩,⟨(R u106 Z3011 106),(R (R Z7270 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4122 u84 84),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1465,(R Z5232 u84 84),Z1465,Z1465⟩,⟨(R u48 (R (R Z2477 u16 16) u47 47) 48),(R Z6676 u108 108),(R u48 (R (R Z2477 u16 16) u47 47) 48),(R u48 (R (R Z2477 u16 16) u47 47) 48)⟩,⟨Z3175,Z7722,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z738 15),(R Z4428 u96 96),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5510 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2666,Z6881,Z2666,Z2666⟩,(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3292 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),Z4466,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5522,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2679,(R Z6896 u108 108),Z2679,Z2679⟩⟩,⟨⟨Z164,Z3566,Z164,Z164⟩,⟨(R u86 Z1111 86),Z4706,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5716 u96 96),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2859,(R (R Z7186 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3773,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1324,(R Z5072 u84 84),Z1324,Z1324⟩,⟨(R Z2211 u47 47),Z6156,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3024 63),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4146 u96 96),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1480,(R Z5237 u84 84),Z1480,Z1480⟩,⟨(R u49 Z2514 49),(R (R Z6714 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3191,Z7727,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4516 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1814,Z5561,Z1814,Z1814⟩,⟨(R u49 Z2717 49),Z6934,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1161 88),(R (R Z4773 u84 84) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2010 104),Z5762,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2912,(R (R (R Z7222 u18 18) u82 82) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R Z5127 u96 96),Z1366,Z1366⟩,⟨(R u48 (R u12 Z2260 12) 48),(R (R Z6198 u18 18) u82 82),(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩,⟨Z3068,(R Z7391 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4209 u84 84) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1507,(R (R Z5267 u84 84) u96 96),Z1507,Z1507⟩,⟨(R u113 Z2537 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3217,Z7793,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z963,(R Z4546 u96 96),Z963,Z963⟩,⟨(R Z1844 u40 40),(R Z5603 u96 96),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7038 u18 18) u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3661,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1261,Z4839,Z1261,Z1261⟩,⟨(R Z2107 u42 42),Z5826,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2956 113),(R (R Z7239 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z476,Z3879,Z476,Z476⟩,⟨Z1396,Z5154,Z1396,Z1396⟩,⟨Z2341,(R (R Z6232 u18 18) u82 82),Z2341,Z2341⟩,⟨Z3108,Z7643,Z3108,Z3108⟩⟩,⟨⟨(R Z694 u16 16),Z4322,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1549 u96 96),(R Z5304 u84 84),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2594,Z6820,Z2594,Z2594⟩,(R u63 Z3238 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3514,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1044 u22 22),Z4637,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1896 u38 38),(R Z5661 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,(R Z7123 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),Z3733,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1292,Z4892,Z1292,Z1292⟩,⟨(R u106 Z2181 106),Z6008,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z2997 106),(R (R Z7257 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4005 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1424,(R (R Z5211 u84 84) u96 96),Z1424,Z1424⟩,⟨(R u102 Z2383 102),Z6580,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3138 63),Z7691,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z717,(R Z4379 u96 96),Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5461 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6852,(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z749 79),Z4476,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1783,(R Z5534 u96 96),Z1783,Z1783⟩,⟨Z2687,(R (R Z6906 u18 18) u82 82),Z2687,Z2687⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3578,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u86 Z1122 86),Z4726,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5730 u96 96),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7191 u18 18) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3813,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1333,Z5101,Z1333,Z1333⟩,⟨Z2230,(R (R Z6172 u18 18) u82 82),Z2230,Z2230⟩,⟨(R u63 Z3036 63),(R (R Z7288 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4168,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1492,(R Z5248 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2524 49),Z6722,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3197,(R Z7743 u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3378,Z35,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4524 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1820,Z5575,Z1820,Z1820⟩,⟨(R u113 Z2733 113),Z6974,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3635,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4783 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5767,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2926 49),(R (R Z7226 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,Z5136,Z1375,Z1375⟩,⟨Z2300,(R (R Z6210 u18 18) u82 82),Z2300,Z2300⟩,⟨Z3085,Z7436,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z658 79),(R Z4214 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,(R Z5274 u84 84),Z1516,Z1516⟩,⟨(R u49 Z2542 49),(R (R Z6758 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3221,(R Z7844 u108 108),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z967 u84 84),(R Z4552 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1850 104),Z5609,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2781,(R (R Z7043 u18 18) u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z282 102),Z3668,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1268,(R Z4853 u96 96),Z1268,Z1268⟩,⟨(R u106 Z2113 106),Z5862,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2966,(R (R Z7244 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u106 Z495 106),Z3885,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1401,Z5171,Z1401,Z1401⟩,⟨Z2345,Z6436,Z2345,Z2345⟩,⟨(R Z3118 u108 108),Z7657,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z703,Z4340,Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5311 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6829,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨Z141,Z3522,Z141,Z141⟩,⟨(R u86 Z1051 86),Z4644,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u102 Z1905 102),Z5670,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2815 63),(R Z7165 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3746,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1300,Z4902,Z1300,Z1300⟩,⟨(R (R u106 Z2185 106) u108 108),Z6080,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u106 Z3003 106),(R (R Z7262 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4010,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5219 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u106 Z2393 106),Z6616,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3153 127),(R Z7700 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z721,Z4400,Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5467,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,(R Z6874 u108 108),Z2652,Z2652⟩,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z4494,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R Z5540 u96 96),Z1799,Z1799⟩,⟨(R Z2696 u84 84),(R (R Z6911 u18 18) u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3595,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1142,Z4756,Z1142,Z1142⟩,⟨Z1989,(R Z5741 u96 96),Z1989,Z1989⟩,⟨(R u88 Z2892 88),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3823,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1339 u82 82),Z5107,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2240 u108 108),(R (R Z6184 u18 18) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3049 127),(R (R Z7292 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4182,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,(R Z5256 u84 84),Z1496,Z1496⟩,⟨(R u113 Z2528 113),(R (R Z6731 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3201,(R Z7762 u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3394,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,(R Z4534 u96 96),Z924,Z924⟩,⟨Z1827,Z5580,Z1827,Z1827⟩,⟨(R u113 Z2744 113),Z6997,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3642,Z247,Z247⟩,⟨Z1235,Z4816,Z1235,Z1235⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5778,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u49 Z2932 49),(R (R Z7230 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1387,(R Z5142 u96 96),Z1387,Z1387⟩,⟨(R Z2316 u47 47),(R (R Z6218 u18 18) u82 82),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3093,Z7567,Z3093,Z3093⟩⟩,⟨⟨Z671,(R Z4232 u84 84),Z671,Z671⟩,⟨Z1533,(R Z5287 u84 84),Z1533,Z1533⟩,⟨(R u49 Z2547 49),(R (R Z6762 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3226,Z7850,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,Z4572,Z980,Z980⟩,⟨(R u104 Z1857 104),Z5616,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3686,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1282,(R Z4858 u96 96),Z1282,Z1282⟩,⟨(R u106 Z2167 106),Z5960,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2983,(R (R Z7248 u18 18) u82 82),Z2983,Z2983⟩⟩,⟨⟨(R u106 Z505 106),Z3923,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u12 Z1406 12),Z5182,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u48 Z2352 48),Z6497,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3122 u108 108),(R Z7679 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z708,Z4358,Z708,Z708⟩,⟨(R (R Z1627 u16 16) u24 24),Z5429,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2610 49),Z6836,(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3542,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u86 Z1058 86),Z4682,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1923,Z5697,Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R (R Z7177 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3760,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1309 u18 18),(R Z5061 u84 84),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2189,Z6112,Z2189,Z2189⟩,⟨(R u106 Z3007 106),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u12 Z567 12),Z4038,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1452,(R Z5225 u84 84),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6669,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3164 127),Z7710,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4420,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5472,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2663,Z6878,Z2663,Z2663⟩,(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z4510,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,Z5548,Z1809,Z1809⟩,⟨Z2700,(R (R Z6915 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),Z3615,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1154 u24 24),Z4763,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5746 u96 96),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u104 Z2902 104),(R (R Z7216 u18 18) u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3830,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z5113,Z1355,Z1355⟩,⟨(R u48 (R u12 Z2249 12) 48),(R (R Z6190 u18 18) u82 82),(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩,⟨(R u127 Z3057 127),(R Z7338 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4194 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1501,(R (R Z5262 u84 84) u96 96),Z1501,Z1501⟩,⟨(R u113 Z2532 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3210,(R Z7787 u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3403,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R Z4542 u96 96),Z943,Z943⟩,⟨Z1834,(R Z5587 u96 96),Z1834,Z1834⟩,⟨Z2755,(R Z7027 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R Z269 u38 38),Z3649,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1248,Z4825,Z1248,Z1248⟩,⟨Z2095,Z5786,Z2095,Z2095⟩,⟨(R u113 Z2947 113),(R (R Z7235 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3873,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1392,(R Z5147 u96 96),Z1392,Z1392⟩,⟨Z2331,(R (R Z6225 u18 18) u82 82),Z2331,Z2331⟩,⟨Z3097,(R Z7638 u108 108),Z3097,Z3097⟩⟩,⟨⟨Z689,(R Z4246 u84 84),Z689,Z689⟩,⟨(R u86 Z1543 86),(R Z5298 u84 84),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2570 113),Z6806,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u63 Z3232 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z4585,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1885,(R Z5653 u96 96),Z1885,Z1885⟩,⟨(R u102 Z2796 102),(R (R Z7052 u18 18) u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3703,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1287,Z4866,Z1287,Z1287⟩,⟨(R u106 Z2171 106),Z5992,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2990 u42 42),(R (R Z7253 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z3982 u84 84),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u12 Z1411 12),Z5192,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6552 u108 108),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3126 63),Z7685,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z713,Z4370,Z713,Z713⟩,⟨(R (R Z1631 u16 16) u24 24),Z5444,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u113 Z2624 113),Z6845,(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3559,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1075,Z4692,Z1075,Z1075⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5711 u96 96),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2849 127),(R (R Z7182 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z349,Z3764,Z349,Z349⟩,⟨Z1317,(R Z5067 u84 84),Z1317,Z1317⟩,⟨Z2197,Z6136,Z2197,Z2197⟩,⟨Z3013,(R (R Z7271 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u12 Z579 12),Z4130,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1470,(R Z5233 u84 84),Z1470,Z1470⟩,⟨(R u48 (R (R (R Z2478 u16 16) u40 40) u47 47) 48),(R Z6684 u108 108),(R u48 (R (R (R Z2478 u16 16) u40 40) u47 47) 48),(R u48 (R (R (R Z2478 u16 16) u40 40) u47 47) 48)⟩,⟨Z3177,(R Z7723 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u47 47),Z4430,(R (R (R u15 Z741 15) u16 16) u47 47),(R (R (R u15 Z741 15) u16 16) u47 47)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5511,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2667,Z6882,Z2667,Z2667⟩,(R u63 (R u48 Z3272 48) 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3295 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z746 79),(R Z4470 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,Z5530,Z1765,Z1765⟩,⟨Z2681,(R (R Z6901 u18 18) u82 82),Z2681,Z2681⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3572,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4708,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5726 u96 96),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2870,(R (R Z7187 u18 18) u82 82),Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3774,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1326,(R Z5091 u96 96),Z1326,Z1326⟩,⟨(R Z2212 u47 47),Z6164,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3025 63),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4148 u96 96),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1482,(R Z5245 u84 84),Z1482,Z1482⟩,⟨(R u49 Z2518 49),Z6719,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3194,(R Z7736 u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4521 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1815,Z5564,Z1815,Z1815⟩,⟨(R u49 Z2719 49),Z6935,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1162 88),(R Z4774 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2013 104),Z5763,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2914 49),(R (R Z7223 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3845,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,Z5128,Z1369,Z1369⟩,⟨(R u48 (R u12 Z2261 12) 48),(R (R Z6200 u18 18) u82 82),(R u48 (R u12 Z2261 12) 48),(R u48 (R u12 Z2261 12) 48)⟩,⟨Z3071,Z7421,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4210 u84 84) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,(R Z5269 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3218,Z7794,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3451,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z964 u84 84),(R Z4547 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1845 104),(R Z5605 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7040 u18 18) u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z276 86),Z3663,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1262,Z4848,Z1262,Z1262⟩,⟨(R Z2108 u42 42),Z5855,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2958 113),(R (R Z7240 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3880,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u12 Z1397 12),Z5155,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2342,(R Z6276 u108 108),Z2342,Z2342⟩,⟨Z3110,(R Z7647 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R Z695 u16 16),(R Z4326 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5305 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6824 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u63 Z3241 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1045 u22 22),Z4638,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u102 Z1899 102),(R Z5662 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2808 63),Z7133,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3735,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1294,Z4895,Z1294,Z1294⟩,⟨(R u106 Z2182 106),Z6016,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2998,(R (R Z7259 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z530 15),(R Z4006 u96 96),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5212 u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2384,(R Z6584 u108 108),Z2384,Z2384⟩,⟨(R u63 Z3140 63),(R Z7692 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z718,(R Z4380 u96 96),Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5462 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6853,(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),Z4482,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1788,(R Z5536 u96 96),Z1788,Z1788⟩,⟨Z2690,(R (R Z6907 u18 18) u82 82),Z2690,Z2690⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3579,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4732,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u102 Z1967 102),(R Z5731 u96 96),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7192 u18 18) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z391 88),Z3814,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1335 u82 82),Z5103,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2236 u108 108),(R (R Z6174 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z7289 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,Z4170,Z618,Z618⟩,⟨Z1493,(R Z5250 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R Z6726 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3198,(R Z7759 u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3380,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z4530 u96 96),Z917,Z917⟩,⟨Z1821,Z5576,Z1821,Z1821⟩,⟨(R u113 Z2738 113),(R Z6977 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3637,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4802 u96 96),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5774,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2927 49),(R (R Z7227 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3855,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,Z5137,Z1376,Z1376⟩,⟨Z2301,(R (R Z6212 u18 18) u82 82),Z2301,Z2301⟩,⟨Z3086,Z7440,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z659 79),(R Z4216 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1519,(R Z5275 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2543 49),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3222,(R Z7846 u108 108),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z969,Z4558,Z969,Z969⟩,⟨(R u104 Z1851 104),Z5611,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u102 Z2782 102),(R (R Z7044 u18 18) u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3670,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1273,(R Z4854 u96 96),Z1273,Z1273⟩,⟨(R u106 Z2115 106),Z5872,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2972,(R (R Z7245 u18 18) u82 82),Z2972,Z2972⟩⟩,⟨⟨Z502,Z3886,Z502,Z502⟩,⟨(R u12 Z1402 12),Z5178,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2347,Z6448,Z2347,Z2347⟩,⟨Z3119,(R Z7662 u108 108),Z3119,Z3119⟩⟩,⟨⟨Z704,Z4346,Z704,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5312 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2606 49),Z6830,(R u49 Z2606 49),(R u49 Z2606 49)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3524,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u86 Z1052 86),Z4646,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z1906 102),Z5671,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2824 63),(R (R Z7173 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3756,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1301,(R Z5058 u84 84),Z1301,Z1301⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6084 u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3004,(R (R Z7263 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z555 79),Z4018,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5222 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u102 Z2394 102),Z6628,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3154 127),Z7704,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z722,Z4402,Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5468,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2654,(R Z6875 u108 108),Z2654,Z2654⟩,(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),Z4502,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1800,(R Z5541 u96 96),Z1800,Z1800⟩,⟨(R Z2697 u84 84),(R (R (R Z6912 u18 18) u82 82) u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u1 Z199 1),Z3596,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1150 u24 24),(R Z4757 u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1990,(R Z5742 u96 96),Z1990,Z1990⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7199 u18 18) u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3826,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1340 u82 82),Z5109,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2241,(R (R Z6185 u18 18) u82 82),Z2241,Z2241⟩,⟨(R u127 Z3050 127),Z7299,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4184,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,(R Z5257 u84 84),Z1497,Z1497⟩,⟨(R u113 Z2529 113),Z6737,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3203,Z7766,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z937,(R Z4535 u96 96),Z937,Z937⟩,⟨Z1828,Z5584,Z1828,Z1828⟩,⟨(R u113 Z2745 113),Z6998,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z249,Z3644,Z249,Z249⟩,⟨Z1236,Z4820,Z1236,Z1236⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5780,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2940 113),(R (R Z7232 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,Z3864,Z455,Z455⟩,⟨Z1388,(R Z5143 u96 96),Z1388,Z1388⟩,⟨(R Z2318 u47 47),(R (R Z6220 u18 18) u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3094,Z7633,Z3094,Z3094⟩⟩,⟨⟨Z676,(R Z4234 u84 84),Z676,Z676⟩,⟨(R u86 Z1534 86),(R Z5289 u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2549 49),(R (R Z6763 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3227⟩⟩,⟨⟨⟨Z113,Z3467,Z113,Z113⟩,⟨Z990,Z4578,Z990,Z990⟩,⟨(R u104 Z1863 104),Z5630,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u102 Z2793 102),(R (R Z7049 u18 18) u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3688,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1283,Z4862,Z1283,Z1283⟩,⟨(R u106 Z2168 106),(R (R Z5962 u18 18) u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2986 u42 42),(R (R Z7249 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z506 u76 76),Z3927,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1407,Z5185,Z1407,Z1407⟩,⟨Z2358,Z6536,Z2358,Z2358⟩,⟨(R Z3123 u108 108),(R Z7680 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z709,Z4362,Z709,Z709⟩,⟨(R Z1628 u24 24),(R Z5432 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2621 113),Z6838,(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨Z153,Z3543,Z153,Z153⟩,⟨(R u86 Z1059 86),Z4686,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5706,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2841 127),(R (R Z7178 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3761,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1311,(R (R Z5062 u84 84) u96 96),Z1311,Z1311⟩,⟨Z2191,Z6120,Z2191,Z2191⟩,⟨(R u106 Z3008 106),(R (R Z7268 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u12 Z568 12),Z4042,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1456,(R Z5229 u84 84),Z1456,Z1456⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6670,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R u127 Z3165 127),Z7711,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4422,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1735 u38 38),Z5487,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2664,Z6879,Z2664,Z2664⟩,(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3347,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4513 u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1811,Z5549,Z1811,Z1811⟩,⟨(R u49 Z2706 49),(R (R Z6916 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3616,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1156 88),Z4766,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2004 104),(R Z5750 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2903 88),(R (R Z7217 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z424 1),Z3831,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1356,Z5114,Z1356,Z1356⟩,⟨(R u12 Z2251 12),(R (R Z6192 u18 18) u82 82),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u127 Z3061 127),Z7345,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4197 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,(R (R Z5263 u84 84) u96 96),Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3213,(R Z7788 u108 108),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3418,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z960,(R Z4543 u96 96),Z960,Z960⟩,⟨Z1838,Z5588,Z1838,Z1838⟩,⟨Z2764,(R Z7028 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3651,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1254,(R Z4827 u96 96),Z1254,Z1254⟩,⟨Z2096,Z5787,Z2096,Z2096⟩,⟨(R u113 Z2952 113),(R (R Z7236 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z465,Z3874,Z465,Z465⟩,⟨Z1393,Z5149,Z1393,Z1393⟩,⟨Z2338,(R (R Z6226 u18 18) u82 82),Z2338,Z2338⟩,⟨Z3099,Z7639,Z3099,Z3099⟩⟩,⟨⟨Z690,(R Z4250 u84 84),Z690,Z690⟩,⟨(R u86 Z1544 86),(R Z5300 u84 84),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2572 113),(R Z6813 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 Z3233 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,Z4586,Z1023,Z1023⟩,⟨Z1886,(R Z5655 u96 96),Z1886,Z1886⟩,⟨(R u86 Z2797 86),Z7080,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3704,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1288,Z4867,Z1288,Z1288⟩,⟨(R u106 Z2172 106),Z5994,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2991 u42 42),(R (R Z7254 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3994,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1412,(R Z5208 u84 84),Z1412,Z1412⟩,⟨(R u106 Z2380 106),Z6556,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3127 63),Z7687,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z714,Z4374,Z714,Z714⟩,⟨Z1659,(R Z5454 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z6846,(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3560,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4698,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u102 Z1958 102),(R Z5712 u96 96),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2850 127),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,Z3765,Z353,Z353⟩,⟨Z1318,(R Z5068 u84 84),Z1318,Z1318⟩,⟨Z2198,Z6140,Z2198,Z2198⟩,⟨Z3018,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z580 12),Z4134,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1471,(R Z5234 u84 84),Z1471,Z1471⟩,⟨(R u48 (R (R (R Z2479 u16 16) u40 40) u47 47) 48),(R Z6688 u108 108),(R u48 (R (R (R Z2479 u16 16) u40 40) u47 47) 48),(R u48 (R (R (R Z2479 u16 16) u40 40) u47 47) 48)⟩,⟨Z3183,(R Z7724 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z742 79),Z4450,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1752 106),Z5518,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2668,(R (R Z6884 u18 18) u82 82),Z2668,Z2668⟩,(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3316 u96 96) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R Z4472 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,Z5531,Z1770,Z1770⟩,⟨Z2684,(R (R Z6904 u18 18) u82 82),Z2684,Z2684⟩⟩,⟨⟨(R Z189 u76 76),Z3574,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4722,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5727 u96 96),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2880 u40 40),(R (R Z7189 u18 18) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3794,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1327,Z5094,Z1327,Z1327⟩,⟨(R Z2214 u47 47),Z6168,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3030 63),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4158,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1490,(R Z5246 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2520 49),Z6720,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3195,Z7738,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4522 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,Z5565,Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z6960,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1165 88),(R Z4778 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2029,Z5765,Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R (R Z7224 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,Z5130,Z1370,Z1370⟩,⟨(R u12 Z2262 12),(R (R Z6202 u18 18) u82 82),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3079,Z7426,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4211 u84 84) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1512,(R Z5271 u84 84),Z1512,Z1512⟩,⟨(R u113 Z2539 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3219,(R Z7809 u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z88,Z3452,Z88,Z88⟩,⟨(R Z965 u84 84),(R Z4548 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1847,(R Z5606 u96 96),Z1847,Z1847⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7041 u18 18) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3665,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1264,(R Z4849 u96 96),Z1264,Z1264⟩,⟨(R u106 Z2110 106),Z5856,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2961,(R (R Z7242 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z491,Z3881,Z491,Z491⟩,⟨Z1399,Z5156,Z1399,Z1399⟩,⟨Z2343,Z6348,Z2343,Z2343⟩,⟨Z3112,Z7649,Z3112,Z3112⟩⟩,⟨⟨(R Z697 u16 16),(R Z4328 u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5306 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),Z6825,(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u63 Z3245 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1046 u22 22),Z4639,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 Z1900 102),Z5664,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2811 63),Z7150,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3739,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1295,Z4897,Z1295,Z1295⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6034 u18 18) u82 82),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u106 Z3001 106),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4007 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5214 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6588,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3151 127),Z7694,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z719,Z4384,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5463 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z6854,Z2645,Z2645⟩,(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z4490,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1789,(R Z5537 u96 96),Z1789,Z1789⟩,⟨Z2694,(R (R Z6908 u18 18) u82 82),Z2694,Z2694⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3589,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1129,(R Z4751 u84 84),Z1129,Z1129⟩,⟨(R u102 Z1975 102),(R Z5738 u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7193 u18 18) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z3816,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1336 u82 82),(R Z5104 u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R Z2237 u108 108),(R (R Z6176 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3042,(R (R Z7290 u18 18) u82 82),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z619 15),Z4172,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1494,(R Z5252 u84 84),Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z6727,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3199,(R Z7760 u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3392,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,(R Z4532 u96 96),Z922,Z922⟩,⟨Z1822,Z5578,Z1822,Z1822⟩,⟨(R u113 Z2739 113),Z6982,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4814,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u104 Z2063 104),Z5776,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2929 49),(R (R Z7228 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3858,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1377,(R Z5138 u96 96),Z1377,Z1377⟩,⟨Z2303,(R (R (R Z6214 u18 18) u82 82) u108 108),Z2303,Z2303⟩,⟨Z3087,(R Z7448 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z660 79),(R Z4222 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1531 86),(R Z5276 u84 84),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u49 Z2544 49),(R (R Z6760 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3224,(R Z7847 u108 108),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z978,Z4566,Z978,Z978⟩,⟨Z1854,Z5614,Z1854,Z1854⟩,⟨(R u102 Z2787 102),(R (R Z7045 u18 18) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u86 Z285 86),Z3680,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1274,(R Z4856 u96 96),Z1274,Z1274⟩,⟨(R u106 Z2116 106),(R (R Z5886 u18 18) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2976,(R (R Z7246 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u106 Z503 106),Z3915,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u12 Z1404 12),Z5180,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2348,(R Z6473 u108 108),Z2348,Z2348⟩,⟨(R Z3120 u108 108),(R Z7673 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z706,Z4348,Z706,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5420 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2608 49),(R Z6834 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨Z147,Z3525,Z147,Z147⟩,⟨(R u86 Z1053 86),Z4674,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u102 Z1907 102),Z5686,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2826 63),(R (R Z7175 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3758,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1304,(R Z5059 u84 84),Z1304,Z1304⟩,⟨(R u106 Z2187 106),(R (R Z6102 u18 18) u82 82),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3005 106),(R (R Z7264 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4026,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5223 u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6656 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3162 127),Z7706,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z723,Z4404,Z723,Z723⟩,⟨Z1712,Z5470,Z1712,Z1712⟩,⟨Z2658,(R Z6876 u108 108),Z2658,Z2658⟩,(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),Z4506,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1801,Z5545,Z1801,Z1801⟩,⟨(R Z2698 u84 84),(R (R Z6913 u18 18) u82 82),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1151 u24 24),Z4758,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5744 u96 96),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u88 Z2898 88),(R (R Z7201 u18 18) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z406,Z3827,Z406,Z406⟩,⟨Z1341,Z5110,Z1341,Z1341⟩,⟨(R u48 Z2247 48),(R (R Z6186 u18 18) u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3051 127),Z7303,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4186,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1499,(R (R Z5258 u84 84) u96 96),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6744,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3208,Z7767,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3397,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,(R Z4536 u96 96),Z940,Z940⟩,⟨Z1832,Z5585,Z1832,Z1832⟩,⟨Z2750,(R Z7004 u108 108),Z2750,Z2750⟩⟩,⟨⟨Z258,Z3645,Z258,Z258⟩,⟨Z1241,Z4821,Z1241,Z1241⟩,⟨(R (R u104 Z2081 104) u112 112),Z5781,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u113 Z2943 113),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨Z1389,(R Z5145 u96 96),Z1389,Z1389⟩,⟨(R Z2319 u47 47),(R (R Z6222 u18 18) u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3095,Z7634,Z3095,Z3095⟩⟩,⟨⟨Z679,(R Z4242 u84 84),Z679,Z679⟩,⟨(R u86 Z1535 86),(R Z5290 u84 84),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2568 113),(R Z6774 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3228⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z4582,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R Z1868 u108 108),Z5641,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u86 Z2794 86),(R (R Z7050 u18 18) u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u86 Z290 86),Z3697,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1285,Z4863,Z1285,Z1285⟩,⟨(R u106 Z2169 106),(R (R Z5964 u18 18) u82 82),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z2988 u42 42),(R (R Z7251 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z512,(R Z3931 u96 96),Z512,Z512⟩,⟨(R u12 Z1408 12),Z5190,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u48 Z2364 48),Z6548,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3124,Z7683,Z3124,Z3124⟩⟩,⟨⟨Z710,Z4364,Z710,Z710⟩,⟨(R Z1629 u16 16),Z5441,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2622 113),Z6839,(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3553,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1064,Z4688,Z1064,Z1064⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5707,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2846 127),(R (R Z7179 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3762,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1314 u18 18),(R Z5063 u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2192,Z6128,Z2192,Z2192⟩,⟨(R u106 Z3010 106),(R (R Z7269 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u12 Z569 12),Z4046,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1464,(R Z5230 u84 84),Z1464,Z1464⟩,⟨(R u48 (R (R (R Z2476 u16 16) u40 40) u47 47) 48),Z6672,(R u48 (R (R (R Z2476 u16 16) u40 40) u47 47) 48),(R u48 (R (R (R Z2476 u16 16) u40 40) u47 47) 48)⟩,⟨(R u127 Z3166 127),Z7721,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4426 u96 96),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1736 u42 42),Z5497,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2665,Z6880,Z2665,Z2665⟩,(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,(R Z4514 u96 96),Z811,Z811⟩,⟨Z1812,Z5550,Z1812,Z1812⟩,⟨(R u49 Z2707 49),Z6921,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3617,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),Z4767,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2006 104),(R Z5751 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7218 u18 18) u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3832,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,(R Z5116 u96 96),Z1363,Z1363⟩,⟨(R u12 Z2252 12),(R (R Z6194 u18 18) u82 82),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u127 Z3062 127),Z7356,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4199 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,(R (R Z5265 u84 84) u96 96),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3214,(R Z7789 u108 108),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3420,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,(R Z4544 u96 96),Z961,Z961⟩,⟨(R Z1840 u40 40),(R Z5598 u96 96),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z2774 u38 38),(R Z7029 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3654,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1259,Z4836,Z1259,Z1259⟩,⟨Z2099,Z5788,Z2099,Z2099⟩,⟨(R u113 Z2953 113),(R (R Z7237 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u12 Z470 12),Z3875,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1394,Z5151,Z1394,Z1394⟩,⟨Z2339,(R (R Z6228 u18 18) u82 82),Z2339,Z2339⟩,⟨Z3101,Z7641,Z3101,Z3101⟩⟩,⟨⟨Z691,Z4314,Z691,Z691⟩,⟨Z1545,(R Z5301 u84 84),Z1545,Z1545⟩,⟨(R u113 Z2575 113),Z6818,(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 Z3234 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1037,Z4626,Z1037,Z1037⟩,⟨(R Z1893 u38 38),(R Z5658 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z7107,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,⟨Z1289,Z4881,Z1289,Z1289⟩,⟨(R u106 Z2179 106),Z5996,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2992,(R (R Z7255 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3998,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u12 Z1413 12),(R Z5209 u84 84),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u106 Z2381 106),Z6568,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3128 63),Z7688,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z715,(R Z4377 u96 96),Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5456 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6847,(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨Z160,Z3561,Z160,Z160⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4701,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u102 Z1960 102),(R Z5714 u96 96),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2852 127),(R (R Z7184 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z354,Z3769,Z354,Z354⟩,⟨Z1320,(R Z5070 u84 84),Z1320,Z1320⟩,⟨Z2199,Z6148,Z2199,Z2199⟩,⟨(R u63 Z3019 63),(R (R Z7282 u18 18) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u12 Z581 12),Z4138,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1478,(R Z5235 u84 84),Z1478,Z1478⟩,⟨(R u49 Z2510 49),Z6712,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3185,(R Z7725 u108 108),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z743 79),Z4458,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1753 106),Z5519,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2671,Z6889,Z2671,Z2671⟩,(R u63 (R u48 Z3274 48) 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34302 ok34302)
