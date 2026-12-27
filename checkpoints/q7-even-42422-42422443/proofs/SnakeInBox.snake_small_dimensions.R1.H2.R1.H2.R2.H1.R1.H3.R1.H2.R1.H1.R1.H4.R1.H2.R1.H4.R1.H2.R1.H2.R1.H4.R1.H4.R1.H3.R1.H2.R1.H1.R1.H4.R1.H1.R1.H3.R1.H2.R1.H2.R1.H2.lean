import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s24423 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008885487811264528) (lf 57349) (lf 57349)) (node (lf 11611218053) (lf 113255335444556) (lf 11611218053) (lf 11611218053)) (node (lf 51132995510293) (lf 909828284765110280) (lf 51132995510293) (lf 51132995510293)) (lf 14020102025498824769596)) (node (node (lf 42333143932939) (lf 9150666008041444212760) (lf 42333143932939) (lf 42333143932939)) (node (lf 7583686673) (lf 860268902083624972) (lf 7583686673) (lf 7583686673)) (node (lf 139103322218715) (lf 8117513225325939146764) (lf 139103322218715) (lf 139103322218715)) (lf 3424537)) (node (node (lf 46732801155093) (lf 1008898681950863400) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 1098983323579875366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925227) (lf 801734199140040746) (lf 1925227) (lf 1925227)) (lf 3440987)) (node (node (lf 12550627467) (lf 98961684267060) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 14965850180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 112434676557187076642734132) (lf 111055641034820) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 16107044899))) (node (node (node (lf 1597579) (lf 85772107743256) (lf 1597579) (lf 1597579)) (node (lf 100066833784966) (lf 981897974504915022) (lf 100066833784966) (lf 100066833784966)) (node (lf 1843415) (lf 990907372917112840) (lf 1843415) (lf 1843415)) (lf 2056439)) (node (node (lf 95118293082253) (lf 102265050841116) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816619585683) (lf 945860934504169484) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827031) (lf 8117369114535909539860) (lf 1827031) (lf 1827031)) (lf 3244331)) (node (node (lf 810733705035423890) (lf 113261241024556) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 136901614297269) (lf 1099000916034355242) (lf 136901614297269) (lf 136901614297269)) (node (lf 16913400042) (lf 8117477213021594533930) (lf 16913400042) (lf 16913400042)) (lf 3178857)) (node (node (lf 121506572230805) (lf 138550679928886) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053955576127045770) (lf 134153237332038) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16712130791) (lf 6641530507245635469328))) (node (node (node (lf 2617319431) (lf 1116976278525034520) (lf 2617319431) (lf 2617319431)) (node (lf 12349415590) (lf 14965792776) (lf 12349415590) (lf 12349415590)) (node (lf 138003542139091) (lf 6789167508031340363788) (lf 138003542139091) (lf 138003542139091)) (lf 8657969249)) (node (node (lf 13892706443) (lf 1134992876326453276) (lf 13892706443) (lf 13892706443)) (node (lf 64325524332597) (lf 105013293056020) (lf 64325524332597) (lf 64325524332597)) (node (lf 843811) (lf 990873288056537108) (lf 843811) (lf 843811)) (lf 3522875)) (node (node (lf 12282159239) (lf 8265123224305089069100) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 1098983324385181746) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1974385) (lf 9002956961756329164850) (lf 1974385) (lf 1974385)) (lf 3187075)) (node (node (lf 188431) (lf 688204) (lf 188431) (lf 188431)) (node (lf 1974479) (lf 122610311299164) (lf 1974479) (lf 1974479)) (lf 13872528070710125199416) (lf 8264916043329066860560))) (node (node (node (lf 5033271307) (lf 123155503644696) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898317) (lf 105015708942344) (lf 33538124898317) (lf 33538124898317)) (node (lf 68725718605909) (lf 828739304229896204) (lf 68725718605909) (lf 68725718605909)) (lf 3178761)) (node (node (lf 5570224147) (lf 102265856147496) (lf 5570224147) (lf 5570224147)) (node (lf 16443154581) (lf 860280998456541222) (lf 16443154581) (lf 16443154581)) (node (lf 7047274567) (lf 9002776811174164250662) (lf 7047274567) (lf 7047274567)) (lf 3359055)) (node (node (lf 10805780629) (lf 1008926169741606958) (lf 10805780629) (lf 10805780629)) (node (lf 68723570745373) (lf 122607895380024) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577880275) (lf 8117477220718175928376) (lf 16577880275) (lf 16577880275)) (lf 756690501989851164)) (node (node (lf 8191210140627507527822) (lf 16643981396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438020455122562727954) (lf 1098959680723648520) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16980599003) (lf 9297978747454954586128)))) (node (node (node (node (lf 155655) (lf 981863889644453904) (lf 155655) (lf 155655)) (node (lf 12081004712) (lf 123151745450060) (lf 12081004712) (lf 12081004712)) (node (lf 12544308438262509879316) (lf 1098979471933243400) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17249050845)) (node (node (lf 42334217707533) (lf 8264898035527627112476) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583637521) (lf 860285394758287372) (lf 7583637521) (lf 7583637521)) (node (lf 138553499295962) (lf 6272640663966070390804) (lf 138553499295962) (lf 138553499295962)) (lf 3522845)) (node (node (lf 83418980840614172431630340) (lf 819749693805674540) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813353) (lf 1004403883382341674) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056427) (lf 7453313361573549899818) (lf 2056427) (lf 2056427)) (lf 3318163)) (node (node (lf 51129237069845) (lf 1135006070465986612) (lf 51129237069845) (lf 51129237069845)) (node (lf 1663051) (lf 122610311200836) (lf 1663051) (lf 1663051)) (node (lf 139104933028021) (lf 115455700910148) (lf 139104933028021) (lf 139104933028021)) (lf 16913031292))) (node (node (node (lf 872488965) (lf 8264843990133075312664) (lf 872488965) (lf 872488965)) (node (lf 126456052375686) (lf 9298140911126400680014) (lf 126456052375686) (lf 126456052375686)) (node (lf 1843353) (lf 6789068428839538032652) (lf 1843353) (lf 1843353)) (lf 2023663)) (node (node (lf 774698310208405636) (lf 10469670940) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1089973376620331187) (lf 1004423672578670604) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1585320401457348640) (lf 828743699994705940) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3162419)) (node (node (lf 1237015) (lf 123156845821996) (lf 1237015) (lf 1237015)) (node (lf 136901614280873) (lf 105015306387506) (lf 136901614280873) (lf 136901614280873)) (node (lf 16913399980) (lf 9003001993354556440618) (lf 16913399980) (lf 16913399980)) (lf 3285391)) (node (node (lf 121506840682637) (lf 117660227125306) (lf 121506840682637) (lf 121506840682637)) (node (lf 42336231399437) (lf 1004423676739420234) (lf 42336231399437) (lf 42336231399437)) (lf 16577880247) (lf 702640712344371216))) (node (node (node (lf 4765048839) (lf 8043591147639215128600) (lf 4765048839) (lf 4765048839)) (node (lf 58827831894059) (lf 122609103093823) (lf 58827831894059) (lf 58827831894059)) (node (lf 138003407790235) (lf 8117333081340843999244) (lf 138003407790235) (lf 138003407790235)) (lf 17249018097)) (node (node (lf 9346855575561) (lf 1116978477548601372) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337364) (lf 105013293137940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1990887) (lf 1098959680724058132) (lf 1990887) (lf 1990887)) (lf 3195205)) (node (node (lf 1253401) (lf 12214255662) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 122607895019576) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2105585) (lf 909828284765143096) (lf 2105585) (lf 2105585)) (lf 3416479)) (node (node (lf 1319055) (lf 16107044940) (lf 1319055) (lf 1319055)) (node (lf 1843345) (lf 134155384815720) (lf 1843345) (lf 1843345)) (lf 17249018101) (lf 6715425569931664982032))) (node (node (node (lf 5033385995) (lf 83568521478168) (lf 5033385995) (lf 5033385995)) (node (lf 11611234445) (lf 12818350088) (lf 11611234445) (lf 11611234445)) (node (lf 53332555767885) (lf 945832893065166860) (lf 53332555767885) (lf 53332555767885)) (lf 3293449)) (node (node (lf 10134659219) (lf 11274977320) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 1004403883113906214) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16040911015) (lf 828753595465138214) (lf 16040911015) (lf 16040911015)) (lf 3539279)) (node (node (lf 1269787) (lf 819754093865517108) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 14965833788) (lf 1564859) (lf 1564859)) (node (lf 16309182643) (lf 990893080071340088) (lf 16309182643) (lf 16309182643)) (lf 107213926809644)) (node (node (lf 6509830173) (lf 131955757547606) (lf 6509830173) (lf 6509830173)) (node (lf 1089990970954113218) (lf 828755793682972680) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16846250203) (lf 8264979093723850162192)))) (node (node (node (node (lf 1106053) (lf 9298122862643030704144) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1008923970718318668) (lf 1368103) (lf 1368103)) (node (lf 47834326425623) (lf 6979813384) (lf 47834326425623) (lf 47834326425623)) (lf 1007735)) (node (node (lf 81000834017446539126980612) (lf 8264916049926136627228) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32439284424723) (lf 105012756185100) (lf 32439284424723) (lf 32439284424723)) (node (lf 138553499295900) (lf 6789167512429386874900) (lf 138553499295900) (lf 138553499295900)) (lf 3522847)) (node (node (lf 99516071190675) (lf 810742496564248620) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279136297) (lf 122606955561002) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040943787) (lf 93463186473002) (lf 16040943787) (lf 16040943787)) (lf 3473761)) (node (node (lf 51129237020685) (lf 102266795671606) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829979623499) (lf 134155384815684) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554908754100) (lf 134148204068932) (lf 138554908754100) (lf 138554908754100)) (lf 6641512492847125954576))) (node (node (node (lf 4630618117) (lf 756688305919426584) (lf 4630618117) (lf 4630618117)) (node (lf 7046766631) (lf 1117012562409111636) (lf 7046766631) (lf 7046766631)) (node (lf 51133398278219) (lf 8117234002149041668108) (lf 51133398278219) (lf 51133398278219)) (lf 1958079)) (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1099000914021089292) (lf 1482805) (lf 1482805)) (node (lf 1843421) (lf 828743702276407316) (lf 1843421) (lf 1843421)) (lf 3326259)) (node (node (lf 5838675991) (lf 94563637755948) (lf 5838675991) (lf 5838675991)) (node (lf 1116994424628740264) (lf 909832140035276850) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 7449960527) (lf 945853783786094642) (lf 7449960527) (lf 7449960527)) (lf 3195253)) (node (node (lf 990879889489084564) (lf 136351925076026) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 61028197556295) (lf 1099000918181838922) (lf 61028197556295) (lf 61028197556295)) (lf 9150697582724241866934) (lf 92368640737296))) (node (node (node (lf 13745036271621) (lf 819738700702728216) (lf 13745036271621) (lf 13745036271621)) (node (lf 129205167038635) (lf 105012755791880) (lf 129205167038635) (lf 129205167038635)) (node (lf 9224371956933029609626) (lf 801717703512834060) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195139)) (node (node (lf 9731956877) (lf 9150593952646429409308) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 945860935041040404) (lf 101716973740181) (lf 101716973740181)) (node (lf 1990851) (lf 9002956945263654748180) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 31337759285257) (lf 13825065006) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504349) (lf 122607895101496) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986896947) (lf 1098979471933276216) (lf 7986896947) (lf 7986896947)) (lf 3408255)) (node (node (lf 1269903) (lf 117661569302606) (lf 1269903) (lf 1269903)) (node (lf 50033618231379) (lf 76969840574472) (lf 50033618231379) (lf 50033618231379)) (lf 1153058410315284664) (lf 7600869285471334072336))) (node (node (node (lf 11476770955) (lf 9298086838244058185752) (lf 11476770955) (lf 11476770955)) (node (lf 7449468971) (lf 122609103093768) (lf 7449468971) (lf 7449468971)) (node (lf 53332555702301) (lf 945832893065232396) (lf 53332555702301) (lf 53332555702301)) (lf 3244301)) (node (node (lf 12013723795) (lf 131952670539816) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 122606687125542) (lf 135802102669491) (lf 135802102669491)) (node (lf 66527500754985) (lf 91264028999718) (lf 66527500754985) (lf 66527500754985)) (lf 3424597)) (node (node (lf 6107389979) (lf 113261777895476) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 122609640030268) (lf 614467) (lf 614467)) (node (lf 68727597867093) (lf 134148203774012) (lf 68727597867093) (lf 68727597867093)) (lf 13087719478)) (node (node (lf 10805813401) (lf 131956025983066) (lf 10805813401) (lf 10805813401)) (node (lf 8929206034056095482002) (lf 990885382684229640) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2072701) (lf 119856431841296)))) (node (node (node (node (lf 1138823) (lf 9298167898639304491024) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 1117015860944044108) (lf 100616656707719) (lf 100616656707719)) (node (lf 16577650899) (lf 120952453627912) (lf 16577650899) (lf 16577650899)) (lf 2105591)) (node (node (lf 95117487743115) (lf 810733699934355484) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816619602099) (lf 105012756267020) (lf 102816619602099) (lf 102816619602099)) (node (lf 778327) (lf 8117333085738890510356) (lf 778327) (lf 778327)) (lf 3309863)) (node (node (lf 99516071190661) (lf 7896026213243641315372) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524279119897) (lf 990896932791222314) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980517099) (lf 1098971775351881770) (lf 16980517099) (lf 16980517099)) (lf 3162467)) (node (node (lf 85837127663781805736280084) (lf 119858981978166) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291179273090748661770) (lf 122609640030278) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147479) (lf 990907373722501202) (lf 8121147479) (lf 8121147479)) (lf 9150269686876188377104))) (node (node (node (lf 1220741) (lf 774702704428941336) (lf 1220741) (lf 1220741)) (node (lf 7046897705) (lf 9150593986731289870426) (lf 7046897705) (lf 7046897705)) (node (lf 67626072629275) (lf 6789149493632830849036) (lf 67626072629275) (lf 67626072629275)) (lf 8658067569)) (node (node (lf 5301985295) (lf 963856087936237596) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834773) (lf 860285395295158292) (lf 33538661834773) (lf 33538661834773)) (node (lf 827459) (lf 990873288056471572) (lf 827459) (lf 827459)) (lf 3424567)) (node (node (lf 10268893319) (lf 1116987273641558060) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487979) (lf 1004423675128807474) (lf 33539064487979) (lf 33539064487979)) (node (lf 16175194319) (lf 990889780730953778) (lf 16175194319) (lf 16175194319)) (lf 3375481)) (node (node (lf 270363) (lf 9298140900131284402234) (lf 270363) (lf 270363)) (node (lf 16040714443) (lf 122609640210514) (lf 16040714443) (lf 16040714443)) (lf 66528306077753) (lf 6641602564839673528336))) (node (node (node (lf 9740061028098951421958) (lf 113259898847256) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 128655344099466) (lf 105014500835336) (lf 128655344099466) (lf 128655344099466)) (node (lf 53332555817037) (lf 828739301813977100) (lf 53332555817037) (lf 53332555817037)) (lf 3293443)) (node (node (lf 1543675923) (lf 6715425583125804515368) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 105013293416468) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852564549) (lf 6567806593440074252326) (lf 7852564549) (lf 7852564549)) (lf 3342663)) (node (node (lf 10330428900450345598984) (lf 15033172014) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 1004418177973239864) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577896691) (lf 990893079265837112) (lf 16577896691) (lf 16577896691)) (lf 9663963152)) (node (node (lf 1564823) (lf 14362001492) (lf 1564823) (lf 1564823)) (node (lf 50033618214931) (lf 81367887151112) (lf 50033618214931) (lf 50033618214931)) (lf 8255266907) (lf 819734302119346192))) (node (node (node (lf 13624369291) (lf 8265123213309972791320) (lf 13624369291) (lf 13624369291)) (node (lf 3154485265) (lf 12818645000) (lf 3154485265) (lf 3154485265)) (node (lf 68725718556701) (lf 990868890010042380) (lf 68725718556701) (lf 68725718556701)) (lf 3293461)) (node (node (lf 1220629) (lf 1008898681950797864) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 990896932522786854) (lf 135801968418983) (lf 135801968418983)) (node (lf 13282160193960349040680) (lf 1098969576328626214) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490135)) (node (node (lf 12550643867) (lf 123157382692916) (lf 12550643867) (lf 12550643867)) (node (lf 55531042086981) (lf 14966128700) (lf 55531042086981) (lf 55531042086981)) (node (lf 112434676557187077582389332) (lf 1098989367538040892) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 1597524)) (node (node (lf 319523) (lf 138553498501216) (lf 319523) (lf 319523)) (node (lf 64327135158341) (lf 1098976173398310920) (lf 64327135158341) (lf 64327135158341)) (lf 68727329235005) (lf 138548129792016))))) (node (node (node (node (node (lf 155653) (lf 1080943082922934288) (lf 155653) (lf 155653)) (node (lf 12148088965) (lf 981897974504865868) (lf 12148088965) (lf 12148088965)) (node (lf 64327672045589) (lf 945857082320945160) (lf 64327672045589) (lf 64327672045589)) (lf 16980599029)) (node (node (lf 42334217674763) (lf 92369446043676) (lf 42334217674763) (lf 42334217674763)) (node (lf 3020234769) (lf 1004384090159480844) (lf 3020234769) (lf 3020234769)) (node (lf 123709890977949) (lf 9002956940865608237068) (lf 123709890977949) (lf 123709890977949)) (lf 3490073)) (node (node (lf 46732801187861) (lf 1134999473396285480) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 1099000915765919782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7449960523) (lf 9002812842170206535722) (lf 7449960523) (lf 7449960523)) (lf 3473755)) (node (node (lf 14698111115) (lf 963869282075770932) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 111063492804676) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104933028083) (lf 990902974870536260) (lf 139104933028083) (lf 139104933028083)) (lf 16107044931))) (node (node (node (lf 1597587) (lf 702645109854011416) (lf 1597587) (lf 1597587)) (node (lf 126456052383911) (lf 8265105228598277226574) (lf 126456052383911) (lf 126456052383911)) (node (lf 2040023) (lf 1098993765584617480) (lf 2040023) (lf 2040023)) (lf 2056431)) (node (node (lf 95118293049477) (lf 9297996768450533867548) (lf 95118293049477) (lf 95118293049477)) (node (lf 133603213631667) (lf 1004418175020449804) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827023) (lf 9002812830075578630164) (lf 1827023) (lf 1827023)) (lf 3326251)) (node (node (lf 810731505810817156) (lf 11543412780) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107875993) (lf 860288695843356722) (lf 101717107875993) (lf 101717107875993)) (node (lf 138554573144236) (lf 909820590197129258) (lf 138554573144236) (lf 138554573144236)) (lf 3211625)) (node (node (lf 121506572230797) (lf 12482871354) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053962173196812426) (lf 134155384815686) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16712130775) (lf 6715317483540607893520))) (node (node (node (lf 4764803079) (lf 98966247473176) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 122605479125012) (lf 1400875) (lf 1400875)) (node (lf 138003542139083) (lf 765688906493804556) (lf 138003542139083) (lf 138003542139083)) (lf 17249050873)) (node (node (lf 13892706439) (lf 7896134290838605381660) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 122605479100436) (lf 64325255864341) (lf 64325255864341)) (node (lf 942187) (lf 81370840334356) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 14429642887) (lf 9298167914032467279916) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 1098976173398679602) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8657969257) (lf 9003001997752602951730) (lf 8657969257) (lf 8657969257)) (lf 3219847)) (node (node (lf 86441664369572614215221262) (lf 14362001484) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695889) (lf 1098999268176199772) (lf 1695889) (lf 1695889)) (lf 16712130805) (lf 9150359758868735950864))) (node (node (node (lf 2885804043) (lf 131951596797976) (lf 2885804043) (lf 2885804043)) (node (lf 4094009357) (lf 122607894986760) (lf 4094009357) (lf 4094009357)) (node (lf 51133398294557) (lf 9002839847275296391180) (lf 51133398294557) (lf 51133398294557)) (lf 3211529)) (node (node (lf 5570256915) (lf 837761894768394280) (lf 5570256915) (lf 5570256915)) (node (lf 1098979476296319124) (lf 860285396503117862) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7047274535) (lf 801731997163995174) (lf 7047274535) (lf 7047274535)) (lf 3408207)) (node (node (lf 12416393365) (lf 1135026961187029038) (lf 12416393365) (lf 12416393365)) (node (lf 516155) (lf 1098983324787834936) (lf 516155) (lf 516155)) (node (lf 16577880243) (lf 9002920936257845018680) (lf 16577880243) (lf 16577880243)) (lf 13087506460)) (node (node (lf 1318945) (lf 16912449620) (lf 1318945) (lf 1318945)) (node (lf 133605361377491) (lf 765703198936973320) (lf 133605361377491) (lf 133605361377491)) (lf 16980598971) (lf 102264245534736)))) (node (node (node (node (lf 155659) (lf 1008885487811330064) (lf 155659) (lf 155659)) (node (lf 11544100996) (lf 136347495596108) (lf 11544100996) (lf 11544100996)) (node (lf 12544308438262509764628) (lf 4563894280) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16980549853)) (node (node (lf 42334217805837) (lf 6641602571436743295004) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124825265393434640) (lf 1004400582834143244) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 123160135155868) (lf 6789149498030877360148) (lf 123160135155868) (lf 123160135155868)) (lf 3359007)) (node (node (lf 83418980840616371454885892) (lf 11543101484) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772813337) (lf 105014769451050) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925323) (lf 8117396148228301717546) (lf 1925323) (lf 1925323)) (lf 3375457)) (node (node (lf 33537319477261) (lf 981883680853753908) (lf 33537319477261) (lf 33537319477261)) (node (lf 50033081294923) (lf 12818645060) (lf 50033081294923) (lf 50033081294923)) (node (lf 138555110105330) (lf 1098993765584617540) (lf 138555110105330) (lf 138555110105330)) (lf 5637767203))) (node (node (node (lf 1409359877) (lf 9150287705672744402968) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 981902372551442516) (lf 1384489) (lf 1384489)) (node (lf 2039961) (lf 666609714691473420) (lf 2039961) (lf 2039961)) (lf 2023647)) (node (node (lf 774704907479523466) (lf 117658213859356) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1089971177462849682) (lf 105012756545548) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12987084341976450695200) (lf 7453313349478921994260) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227955)) (node (node (lf 1677910035) (lf 131952938975276) (lf 1677910035) (lf 1677910035)) (node (lf 136901614280857) (lf 122607492431922) (lf 136901614280857) (lf 136901614280857)) (node (lf 1957999) (lf 828760191998033970) (lf 1957999) (lf 1957999)) (lf 3457393)) (node (node (lf 121506572181645) (lf 119859250413626) (lf 121506572181645) (lf 121506572181645)) (node (lf 51132458688525) (lf 111063493050442) (lf 51132458688525) (lf 51132458688525)) (lf 16577781975) (lf 8264843985735028801552))) (node (node (node (lf 11208351879) (lf 8264952076524132401176) (lf 11208351879) (lf 11208351879)) (node (lf 90067113590792198824411146) (lf 122609640030271) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9224371956933029675210) (lf 765688909446594572) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1157563659344281824)) (node (node (lf 1140973577) (lf 1134992876326518812) (lf 1140973577) (lf 1140973577)) (node (lf 11363716797751741530132) (lf 122605479182356) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1892547) (lf 9002920916466635718676) (lf 1892547) (lf 1892547)) (lf 3260741)) (node (node (lf 13745439023113) (lf 12482723886) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998013082) (lf 105015709040696) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990771) (lf 945857082320977976) (lf 1990771) (lf 1990771)) (lf 3506557)) (node (node (lf 1564833) (lf 16643981388) (lf 1564833) (lf 1564833)) (node (lf 1974417) (lf 666609712007053320) (lf 1974417) (lf 1974417)) (lf 141303956283577) (lf 6862999522521609830416))) (node (node (node (lf 5033517067) (lf 981868287690899480) (lf 5033517067) (lf 5033517067)) (node (lf 1417357) (lf 14965833736) (lf 1417357) (lf 1417357)) (node (lf 68725987057749) (lf 990868890009960460) (lf 68725987057749) (lf 68725987057749)) (lf 3326217)) (node (node (lf 10403094675) (lf 117659019165736) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 105014501015590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577781927) (lf 828753595599355942) (lf 16577781927) (lf 16577781927)) (lf 3162451)) (node (node (lf 3959660571) (lf 102266661453876) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 12818366524) (lf 1564855) (lf 1564855)) (node (lf 9224480056519836713138) (lf 9003002001051137835064) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13087637548)) (node (node (lf 2214797329) (lf 136353804124246) (lf 2214797329) (lf 2214797329)) (node (lf 981902380672499858) (lf 93462515236872) (lf 981902380672499858) (lf 981902380672499858)) (lf 16846250171) (lf 9664299024)))) (node (node (node (node (lf 1138821) (lf 8265123208911926280208) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 1135024762163740748) (lf 30239724216359) (lf 30239724216359)) (node (lf 12618104422856248672326) (lf 134148203708424) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 974959)) (node (node (lf 81000834017453136196747268) (lf 10469359644) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 63225878437907) (lf 122604942229516) (lf 63225878437907) (lf 63225878437907)) (node (lf 1826911) (lf 765693304540315668) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 99516339626131) (lf 6863008545114027376684) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136281) (lf 105014769532970) (lf 66524279136281) (lf 66524279136281)) (node (lf 16846250187) (lf 909820588183748650) (lf 16846250187) (lf 16846250187)) (lf 3490145)) (node (node (lf 51131384569877) (lf 12214435894) (lf 51131384569877) (lf 51131384569877)) (node (lf 50032947060747) (lf 111063492804678) (lf 50032947060747) (lf 50032947060747)) (node (lf 138555110105268) (lf 990902974870536262) (lf 138555110105268) (lf 138555110105268)) (lf 6715299469142098378768))) (node (node (node (lf 4630683653) (lf 6641602569237720039448) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 1117024657037197396) (lf 57728185999399) (lf 57728185999399)) (node (lf 67626206978123) (lf 666609717644263436) (lf 67626206978123) (lf 67626206978123)) (lf 9445859000902036996286)) (node (node (lf 5301739535) (lf 136349911810076) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286643) (lf 860278798225293332) (lf 33538930286643) (lf 33538930286643)) (node (lf 2105569) (lf 9002839851673342902292) (lf 2105569) (lf 2105569)) (lf 3424565)) (node (node (lf 5838659603) (lf 963864884029259820) (lf 5838659603) (lf 5838659603)) (node (lf 1116994424628740248) (lf 1004413779524010034) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7449731119) (lf 990889780730888242) (lf 7449731119) (lf 7449731119)) (lf 3277173)) (node (node (lf 990879889489084556) (lf 138550948364346) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 43435743043599) (lf 990907379560972370) (lf 43435743043599) (lf 43435743043599)) (lf 2039929) (lf 8264898028930557345808))) (node (node (node (lf 22541666230281) (lf 102264782405656) (lf 22541666230281) (lf 22541666230281)) (node (lf 102266125508746) (lf 122604941836296) (lf 102266125508746) (lf 102266125508746)) (node (lf 9224371956382669815962) (lf 8117369110137863028748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3219847)) (node (node (lf 10805715085) (lf 9298167905236374257692) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025331) (lf 1004418175557320724) (lf 134702591025331) (lf 134702591025331)) (node (lf 133056612319426) (lf 990873288862040084) (lf 133056612319426) (lf 133056612319426)) (lf 3211591)) (node (node (lf 31338296188937) (lf 688174) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723570860085) (lf 909832140437930040) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255332435) (lf 101159767932984) (lf 8255332435) (lf 8255332435)) (lf 3441023)) (node (node (lf 1564827) (lf 123159127523406) (lf 1564827) (lf 1564827)) (node (lf 63227757764691) (lf 909804095508938760) (lf 63227757764691) (lf 63227757764691)) (lf 2056315) (lf 810727103401459728))) (node (node (node (lf 13624254603) (lf 981868287690965016) (lf 13624254603) (lf 13624254603)) (node (lf 3154436111) (lf 122609640030216) (lf 3154436111) (lf 3154436111)) (node (lf 68725987057693) (lf 990868890010025996) (lf 68725987057693) (lf 68725987057693)) (lf 3326221)) (node (node (lf 12013756563) (lf 136350717116456) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 122606687141926) (lf 135802102669479) (lf 135802102669479)) (node (lf 66528037642281) (lf 91264163217446) (lf 66528037642281) (lf 66528037642281)) (lf 3359063)) (node (node (lf 85232590957988797898440714) (lf 12080283700) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 680003) (lf 120959097602108) (lf 680003) (lf 680003)) (node (lf 68727597867061) (lf 111055641034812) (lf 68727597867061) (lf 68727597867061)) (lf 13087752250)) (node (node (lf 10805813393) (lf 136354072559706) (lf 10805813393) (lf 10805813393)) (node (lf 51132995625029) (lf 828760191729549320) (lf 51132995625029) (lf 51132995625029)) (lf 68727732084829) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 9150666003643397701648) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 1135030259721961548) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430134423) (lf 134148203773960) (lf 14430134423) (lf 14430134423)) (lf 2105583)) (node (node (lf 95118293049483) (lf 810733700471226396) (lf 95118293049483) (lf 95118293049483)) (node (lf 100617462112403) (lf 122604942311436) (lf 100617462112403) (lf 100617462112403)) (node (lf 778319) (lf 9002776801278559600660) (lf 778319) (lf 778319)) (lf 3326247)) (node (node (lf 99516339626117) (lf 102266124582956) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279021593) (lf 1004423674591936554) (lf 66524279021593) (lf 66524279021593)) (node (lf 16175161517) (lf 990885382684442666) (lf 16175161517) (lf 16175161517)) (lf 3195235)) (node (node (lf 85837127663781805736280076) (lf 123157516910646) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233316286277107722) (lf 120959097602118) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8121147447) (lf 9003002015344788996178) (lf 8121147447) (lf 8121147447)) (lf 6198808649475800924176))) (node (node (node (lf 1105927) (lf 8043555118842196099096) (lf 1105927) (lf 1105927)) (node (lf 7046766601) (lf 9298167939321234718810) (lf 7046766601) (lf 7046766601)) (node (lf 104576584825608357357961242) (lf 747674507984289804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067553)) (node (node (lf 9731956875) (lf 981870486714155036) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299827) (lf 1004400583371014164) (lf 64325524299827) (lf 64325524299827)) (node (lf 876647) (lf 81370840268820) (lf 876647) (lf 876647)) (lf 3506487)) (node (node (lf 12282175639) (lf 1135001672419475500) (lf 12282175639) (lf 12282175639)) (node (lf 33539064422427) (lf 105015306682418) (lf 33539064422427) (lf 33539064422427)) (node (lf 16040943823) (lf 1098976173398458418) (lf 16040943823) (lf 16040943823)) (lf 3424633)) (node (node (lf 270359) (lf 9298167921729048674362) (lf 270359) (lf 270359)) (node (lf 13893197967) (lf 1098993770618060882) (lf 13893197967) (lf 13893197967)) (lf 13872528070710259515448) (lf 6862963493724590800912))) (node (node (node (lf 9740061028098951421956) (lf 10201235480) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1417261) (lf 105014769303560) (lf 1417261) (lf 1417261)) (node (lf 68725987057755) (lf 7453313345080875483148) (lf 68725987057755) (lf 68725987057755)) (lf 3318163)) (node (node (lf 1812111379) (lf 98967321215016) (lf 1812111379) (lf 1812111379)) (node (lf 12416622741) (lf 122605479460884) (lf 12416622741) (lf 12416622741)) (node (lf 1892455) (lf 765703200144965670) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 10330428900450345582600) (lf 16107044910) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538661785629) (lf 990896933730746424) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846332147) (lf 1098979471933341752) (lf 16846332147) (lf 16846332147)) (lf 9664225296)) (node (node (lf 1826967) (lf 14630469716) (lf 1826967) (lf 1826967)) (node (lf 63227757748243) (lf 81368424022024) (lf 63227757748243) (lf 63227757748243)) (lf 8255135803) (lf 819734302656217104))) (node (node (node (lf 13624500363) (lf 9150566928849641881624) (lf 13624500363) (lf 13624500363)) (node (lf 7583686701) (lf 14966128648) (lf 7583686701) (lf 7583686701)) (node (lf 68725718491165) (lf 8117477196528920117260) (lf 68725718491165) (lf 68725718491165)) (lf 3326229)) (node (node (lf 29138736029715) (lf 1134999473396219944) (lf 29138736029715) (lf 29138736029715)) (node (lf 135801968320663) (lf 1004423674323501094) (lf 135801968320663) (lf 135801968320663)) (node (lf 13282196222757368004648) (lf 990883183661187110) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3539287)) (node (node (lf 14698127515) (lf 131953475846196) (lf 14698127515) (lf 14698127515)) (node (lf 46734412128261) (lf 134153237332028) (lf 46734412128261) (lf 46734412128261)) (node (lf 112434676557187077582389300) (lf 990907372917112892) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 14362894422)) (node (node (lf 352291) (lf 136355548954736) (lf 352291) (lf 352291)) (node (lf 46734814781461) (lf 101159096745992) (lf 46734814781461) (lf 46734814781461)) (lf 14020102025499227619420) (lf 79170474967056))))) (node (node (node (node (node (lf 286725) (lf 1134986279256686608) (lf 286725) (lf 286725)) (node (lf 12148121733) (lf 117653516222540) (lf 12148121733) (lf 12148121733)) (node (lf 64327135043605) (lf 990893079265738760) (lf 64327135043605) (lf 64327135043605)) (lf 16980599005)) (node (node (lf 24740957921293) (lf 756690504405811228) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583670313) (lf 860278797688422412) (lf 7583670313) (lf 7583670313)) (node (lf 139103053766813) (lf 990868890815528972) (lf 139103053766813) (lf 139103053766813)) (lf 3195163)) (node (node (lf 83417800140907063963435012) (lf 9298122875837170237480) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 860285396771553322) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181262891) (lf 828755793951522858) (lf 7181262891) (lf 7181262891)) (lf 3539291)) (node (node (lf 14698373275) (lf 981883680853688372) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 122609103093828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905641320629) (lf 111057654333508) (lf 136905641320629) (lf 136905641320629)) (lf 16107724912))) (node (node (node (lf 873778601320824964) (lf 702645110390882328) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 126455112851590) (lf 8265123242996786741326) (lf 126455112851590) (lf 126455112851590)) (node (lf 1761433) (lf 1098999263142838280) (lf 1761433) (lf 1761433)) (lf 2056415)) (node (node (lf 6346382602072256233604) (lf 10469605404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133602945163411) (lf 990868890009985036) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843297) (lf 828743699323617300) (lf 1843297) (lf 1843297)) (lf 3359023)) (node (node (lf 810733704834072708) (lf 117659287601196) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297257) (lf 1004403883919212594) (lf 136901614297257) (lf 136901614297257)) (node (lf 16108044460) (lf 9002920928561263624234) (lf 16108044460) (lf 16108044460)) (lf 3309929)) (node (node (lf 88521223348365) (lf 113262180548666) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634058124478159274122) (lf 1004418179181199434) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712130743) (lf 6862891436130552741904))) (node (node (node (lf 2617368583) (lf 810731500911099928) (lf 2617368583) (lf 2617368583)) (node (lf 32438747504683) (lf 14965833791) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510733373595) (lf 765688907030675468) (lf 121510733373595) (lf 121510733373595)) (lf 17249050865)) (node (node (lf 927820697673220230) (lf 981870486714220572) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64325524299797) (lf 105013293121556) (lf 64325524299797) (lf 64325524299797)) (node (lf 106994141370981130044981282) (lf 1098959680724041748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 14429905047) (lf 9298276000423524368428) (lf 14429905047) (lf 14429905047)) (node (lf 855786745484361882) (lf 1099000916571226162) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1657395039200723048) (lf 1098976173398753330) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375485)) (node (node (lf 1319067) (lf 14630469708) (lf 1319067) (lf 1319067)) (node (lf 16175079631) (lf 1099000919389798492) (lf 16175079631) (lf 16175079631)) (lf 136905775554745) (lf 810727101253926928))) (node (node (node (lf 5033287691) (lf 136349643374616) (lf 5033287691) (lf 5033287691)) (node (lf 11611234445) (lf 12818284552) (lf 11611234445) (lf 11611234445)) (node (lf 51133398229021) (lf 76970377838604) (lf 51133398229021) (lf 51133398229021)) (lf 3227913)) (node (node (lf 5570453523) (lf 11274911784) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 1004400584578973734) (lf 1499191) (lf 1499191)) (node (lf 7986798631) (lf 8117369124431514189862) (lf 7986798631) (lf 7986798631)) (lf 3457359)) (node (node (lf 12416458905) (lf 100067638165556) (lf 12416458905) (lf 12416458905)) (node (lf 516151) (lf 1099000916973879352) (lf 516151) (lf 516151)) (node (lf 16846315731) (lf 8117513249515194957880) (lf 16846315731) (lf 16846315731)) (lf 13087604776)) (node (node (lf 2214830105) (lf 119861129461846) (lf 2214830105) (lf 2214830105)) (node (lf 133605092909203) (lf 828753594659684360) (lf 133605092909203) (lf 133605092909203)) (lf 16846315739) (lf 837748700628860944)))) (node (node (node (node (lf 286739) (lf 1116971880478834704) (lf 286739) (lf 286739)) (node (lf 12080971908) (lf 138546787287116) (lf 12080971908) (lf 12080971908)) (node (lf 1761367) (lf 4698112008) (lf 1761367) (lf 1761367)) (lf 1153060609606975708)) (node (node (lf 80999653353768227677749252) (lf 94568469331996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 860288693293219852) (lf 1466419) (lf 1466419)) (node (lf 1135030266232520860) (lf 747678906030800916) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3440927)) (node (node (lf 83418980840616371656237060) (lf 94563637510188) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136309) (lf 122606955495466) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925291) (lf 828755796904312874) (lf 1925291) (lf 1925291)) (lf 3408225)) (node (node (lf 51129505521677) (lf 1008905279020630068) (lf 51129505521677) (lf 51129505521677)) (node (lf 58829174317131) (lf 14966128708) (lf 58829174317131) (lf 58829174317131)) (node (lf 1135043461982863540) (lf 120953259130948) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 5756068777307456864272))) (node (node (node (lf 4630585349) (lf 9297861658262689251352) (lf 4630585349) (lf 4630585349)) (node (lf 3825541159) (lf 1117010363385823316) (lf 3825541159) (lf 3825541159)) (node (lf 136354475983000) (lf 666609715228344332) (lf 136354475983000) (lf 136354475983000)) (lf 2023615)) (node (node (lf 774704907278172292) (lf 119857237147676) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1089973376486105234) (lf 122604942589964) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 12987084341976450695200) (lf 7748461254658811691028) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3277107)) (node (node (lf 1677910023) (lf 136350985551916) (lf 1677910023) (lf 1677910023)) (node (lf 136901614182553) (lf 105015306403890) (lf 136901614182553) (lf 136901614182553)) (node (lf 7584211023) (lf 8117396152626348228658) (lf 7584211023) (lf 7584211023)) (lf 3482023)) (node (node (lf 720662262378037388) (lf 123157785346106) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 51132458639373) (lf 122609103339594) (lf 51132458639373) (lf 51132458639373)) (lf 16577781943) (lf 9150287701274697891856))) (node (node (node (lf 11208417415) (lf 9297969744653746339864) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 122610311200831) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191345281055680184474) (lf 9002776796880513089548) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3162371)) (node (node (lf 18143082815497) (lf 8265123215508996046876) (lf 18143082815497) (lf 18143082815497)) (node (lf 11363716799950966136852) (lf 909832138022010900) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1990891) (lf 8117513229723985657876) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 31337759301641) (lf 1135009369000722478) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227823600260169882) (lf 122607895085112) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852679251) (lf 990893079265771576) (lf 7852679251) (lf 7852679251)) (lf 3359103)) (node (node (lf 1826977) (lf 16912449612) (lf 1826977) (lf 1826977)) (node (lf 131956429406352) (lf 765688905285599240) (lf 131956429406352) (lf 131956429406352)) (lf 16712114361) (lf 98965710602256))) (node (node (node (lf 9597722763) (lf 1134990677303197720) (lf 9597722763) (lf 9597722763)) (node (lf 3154468903) (lf 12818366472) (lf 3154468903) (lf 3154468903)) (node (lf 53332555767837) (lf 76972793757708) (lf 53332555767837) (lf 53332555767837)) (lf 3178765)) (node (node (lf 12013707411) (lf 119858042454056) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 122606687060006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135255904018598) (lf 8117396146029278461990) (lf 135255904018598) (lf 135255904018598)) (lf 3277139)) (node (node (lf 6107144219) (lf 837768491838160948) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 14965850172) (lf 565315) (lf 565315)) (node (lf 2007157) (lf 1098979471933636664) (lf 2007157) (lf 2007157)) (lf 1597486)) (node (node (lf 6509830169) (lf 138552827412566) (lf 6509830169) (lf 6509830169)) (node (lf 1089988771729391762) (lf 93463052107784) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16846119099) (lf 9664364560)))) (node (node (node (node (lf 1204357) (lf 9298140877041540218896) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1008926169741606988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12618104422856248672278) (lf 111055641018376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 115457138689183988937637950)) (node (node (lf 81000834017453136398098436) (lf 85767007617052) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 92487031301390908245950482) (lf 105012756250636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794719) (lf 765693305077186580) (lf 794719) (lf 794719)) (lf 3211559)) (node (node (lf 86321931657349) (lf 100067101294636) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638497305) (lf 1004413778987139114) (lf 31339638497305) (lf 31339638497305)) (node (lf 16846250155) (lf 990885382684377130) (lf 16846250155) (lf 16846250155)) (lf 3514795)) (node (node (lf 51131384569869) (lf 12214501430) (lf 51131384569869) (lf 51131384569869)) (node (lf 58829979639883) (lf 122609103093830) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 9002956974950468698186) (lf 2023543) (lf 2023543)) (lf 83572547584016))) (node (node (node (lf 10000375941) (lf 94568200896536) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 1135043453861691476) (lf 57727112241161) (lf 57727112241161)) (node (lf 67626072694859) (lf 9002677717688710758412) (lf 67626072694859) (lf 67626072694859)) (lf 2105473)) (node (node (lf 5301723147) (lf 138548935098396) (lf 5301723147) (lf 5301723147)) (node (lf 31339638579221) (lf 860280997248581652) (lf 31339638579221) (lf 31339638579221)) (node (lf 843877) (lf 81368424349716) (lf 843877) (lf 843877)) (lf 3506485)) (node (node (lf 5838921751) (lf 981879282807177260) (lf 5838921751) (lf 5838921751)) (node (lf 1116994424628641944) (lf 945860937054306354) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16175194347) (lf 97863514685490) (lf 16175194347) (lf 16175194347)) (lf 3309941)) (node (node (lf 990878240020267148) (lf 1116994970222952506) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12322920488879339945998) (lf 1004423677276291154) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 66528440393833) (lf 9297915697060171284496))) (node (node (node (lf 9740061023700435124228) (lf 837753099212242968) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128655344107691) (lf 105013292728328) (lf 128655344107691) (lf 128655344107691)) (node (lf 1810525) (lf 9002812825677532119052) (lf 1810525) (lf 1810525)) (lf 3260675)) (node (node (lf 87970662170764) (lf 94569274638376) (lf 87970662170764) (lf 87970662170764)) (node (lf 12148170901) (lf 990896931314827284) (lf 12148170901) (lf 12148170901)) (node (lf 7852597349) (lf 9003001981259928535060) (lf 7852597349) (lf 7852597349)) (lf 3260743)) (node (node (lf 10330428900450345598996) (lf 14362001454) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064438813) (lf 1004413779926663224) (lf 33539064438813) (lf 33539064438813)) (node (lf 8255332403) (lf 909828284765208632) (lf 8255332403) (lf 8255332403)) (lf 3506559)) (node (node (lf 1826971) (lf 136353267253326) (lf 1826971) (lf 1826971)) (node (lf 47834460741651) (lf 990868890009567240) (lf 47834460741651) (lf 47834460741651)) (lf 8389615707) (lf 8043591143241168617488))) (node (node (node (lf 13624270987) (lf 1008889885857841176) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 120959097602056) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 68725718556749) (lf 76972793823244) (lf 68725718556749) (lf 68725718556749)) (lf 3424531)) (node (node (lf 14161436819) (lf 138549740404776) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669463) (lf 1004413778718703654) (lf 135802102669463) (lf 135802102669463)) (node (lf 13282196226605860044900) (lf 990883183661121574) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408215)) (node (node (lf 10537361555) (lf 117659824472116) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 122610311200828) (lf 1663171) (lf 1663171)) (node (lf 66528305913909) (lf 6979895356) (lf 66528305913909) (lf 66528305913909)) (lf 1597516)) (node (node (lf 15100813469) (lf 131956428636256) (lf 15100813469) (lf 15100813469)) (node (lf 64327672045651) (lf 97860561813512) (lf 64327672045651) (lf 64327672045651)) (lf 68727732084797) (lf 131951059927056)))) (node (node (node (node (lf 1597575) (lf 6346382606463792283672) (lf 1597575) (lf 1597575)) (node (lf 127004935774343) (lf 1135043453861691468) (lf 127004935774343) (lf 127004935774343)) (node (lf 16577650839) (lf 120952453644296) (lf 16577650839) (lf 16577650839)) (lf 2105567)) (node (node (lf 86321394720901) (lf 8264952078723155656732) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945179827) (lf 909832137485139980) (lf 133602945179827) (lf 133602945179827)) (node (lf 1843423) (lf 6789203541226405904404) (lf 1843423) (lf 1843423)) (lf 3162411)) (node (node (lf 6641530511650192507012) (lf 8043618180232095678508) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107974313) (lf 105014769811498) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980467885) (lf 93465468239914) (lf 16980467885) (lf 16980467885)) (lf 3309923)) (node (node (lf 85837127663781805736230924) (lf 131953610063926) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1053962173398212802) (lf 122610311200838) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986667575) (lf 1098993765584797778) (lf 7986667575) (lf 7986667575)) (lf 6346382602065745772560))) (node (node (node (lf 1006706695) (lf 8264916047727113371672) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999369) (lf 9298276025712291807322) (lf 57728185999369) (lf 57728185999369)) (node (lf 104576584825608357357895706) (lf 8117315066942334484492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658034801)) (node (node (lf 9731956871) (lf 1008892084881031196) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412501) (lf 860288693830090772) (lf 64324987412501) (lf 64324987412501)) (node (lf 942183) (lf 1098959680723976212) (lf 942183) (lf 942183)) (lf 3522871)) (node (node (lf 12282159251) (lf 8265069181109560524844) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232299) (lf 122607492726834) (lf 67624059232299) (lf 67624059232299)) (node (lf 16040911055) (lf 1098976173398474802) (lf 16040911055) (lf 16040911055)) (lf 3449251)) (node (node (lf 270351) (lf 9298276008120105762874) (lf 270351) (lf 270351)) (node (lf 1071978770998050958) (lf 1099000918718709842) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 13872496543863466164280) (lf 94567664025616))) (node (node (node (lf 1138699) (lf 117657945423896) (lf 1138699) (lf 1138699)) (node (lf 4094009387) (lf 105015306240008) (lf 4094009387) (lf 4094009387)) (node (lf 53332555816989) (lf 7748461250260765179916) (lf 53332555816989) (lf 53332555816989)) (lf 3326211)) (node (node (lf 3422724115) (lf 100066832859176) (lf 3422724115) (lf 3422724115)) (node (lf 16443187381) (lf 1098983322371915796) (lf 16443187381) (lf 16443187381)) (node (lf 7449944167) (lf 765703200681836582) (lf 7449944167) (lf 7449944167)) (lf 3260747)) (node (node (lf 10268893333) (lf 16643981358) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810925) (lf 1004423675531460664) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443662547) (lf 990893079265853496) (lf 16443662547) (lf 16443662547)) (lf 13087408144)) (node (node (lf 1564815) (lf 15033172052) (lf 1564815) (lf 1564815)) (node (lf 102158438020456222141603906) (lf 945837291111350280) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16980599027) (lf 8264961079325340647440))) (node (node (node (lf 7453250302387237781643) (lf 9298140881439586730008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154452497) (lf 134153237331976) (lf 3154452497) (lf 3154452497)) (node (lf 105181121531399715726983244) (lf 909804097522712588) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3375385)) (node (node (lf 29139004497941) (lf 927833887852838952) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 105014501376038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13282196226605860044840) (lf 9003001991155533185062) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3359067)) (node (node (lf 12550627475) (lf 136351522422836) (lf 12550627475) (lf 12550627475)) (node (lf 11953940561512599404548) (lf 134155384815676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 112434528969722038816768052) (lf 120953259130940) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 14631329882)) (node (node (lf 417827) (lf 138554572243056) (lf 417827) (lf 417827)) (node (lf 64327135158293) (lf 101159633616904) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792889672658288700) (lf 963849490866470928))))) (node (node (node (node (node (lf 90119) (lf 8265069165716397735952) (lf 90119) (lf 90119)) (node (lf 98967590600836) (lf 119852807913548) (lf 98967590600836) (lf 98967590600836)) (node (lf 12544200348022960848916) (lf 101162049536008) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 17249050869)) (node (node (lf 42333143965709) (lf 756690504942682140) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583670289) (lf 860280996711710732) (lf 7583670289) (lf 7583670289)) (node (lf 139103322218653) (lf 9003001976861882023948) (lf 139103322218653) (lf 139103322218653)) (lf 3391773)) (node (node (lf 83418980732527781374738436) (lf 9298167911833444024360) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 860288695306485802) (lf 1515577) (lf 1515577)) (node (lf 1958123) (lf 828755794488393770) (lf 1958123) (lf 1958123)) (lf 3277149)) (node (node (lf 1286173) (lf 1008905279020564532) (lf 1286173) (lf 1286173)) (node (lf 12027736550504384708614) (lf 122609640030276) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104664576181) (lf 990907372917112900) (lf 139104664576181) (lf 139104664576181)) (lf 16644595832))) (node (node (node (lf 1089541) (lf 8043483061248158040088) (lf 1089541) (lf 1089541)) (node (lf 1035927981128999046) (lf 9150566958536455831630) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 2040033) (lf 6272559594774731063308) (lf 2040033) (lf 2040033)) (lf 2056383)) (node (node (lf 702640716170477700) (lf 113260167282716) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 837769598330101906) (lf 990896930777956364) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1585337444088922204) (lf 828743699860488212) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3244337)) (node (node (lf 810733705035423876) (lf 119858310889516) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101716973658265) (lf 122607492366386) (lf 101716973658265) (lf 101716973658265)) (node (lf 16913350828) (lf 990885383489945642) (lf 16913350828) (lf 16913350828)) (lf 3342697)) (node (node (lf 121506840682645) (lf 12482936890) (lf 121506840682645) (lf 121506840682645)) (node (lf 51132458688581) (lf 990902981514461258) (lf 51132458688581) (lf 51132458688581)) (lf 16577880279) (lf 85771570872336))) (node (node (node (lf 4764917767) (lf 810731501447970840) (lf 4764917767) (lf 4764917767)) (node (lf 32438747488267) (lf 14965850175) (lf 32438747488267) (lf 32438747488267)) (node (lf 138003407855819) (lf 765688907164893196) (lf 138003407855819) (lf 138003407855819)) (lf 17249050849)) (node (node (lf 1187857) (lf 1008892084881096732) (lf 1187857) (lf 1187857)) (node (lf 11363464596172608782356) (lf 122605479165972) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1925351) (lf 990873288056553492) (lf 1925351) (lf 1925351)) (lf 3178821)) (node (node (lf 7896026202252887867526) (lf 12080021550) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004372998078634) (lf 105015708975160) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1974511) (lf 101159633649720) (lf 1974511) (lf 1974511)) (lf 3391869)) (node (node (lf 1319063) (lf 15033172044) (lf 1319063) (lf 1319063)) (node (lf 1974497) (lf 134153237332072) (lf 1974497) (lf 1974497)) (lf 16712130745) (lf 9664053264))) (node (node (node (lf 2885902347) (lf 138548666662936) (lf 2885902347) (lf 2885902347)) (node (lf 1417387) (lf 14965768200) (lf 1417387) (lf 1417387)) (node (lf 68725718605853) (lf 909804095509331980) (lf 68725718605853) (lf 68725718605853)) (lf 3260681)) (node (node (lf 82814444134824463330082835) (lf 113260972589096) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633258023) (lf 860288695038050342) (lf 65424633258023) (lf 65424633258023)) (node (lf 6912794663) (lf 9002812839971183280166) (lf 6912794663) (lf 6912794663)) (lf 3490127)) (node (node (lf 828750302635278484) (lf 819754093328646196) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 516143) (lf 12818350140) (lf 516143) (lf 516143)) (node (lf 16846315699) (lf 9002956965054864048184) (lf 16846315699) (lf 16846315699)) (lf 92364614205475)) (node (node (lf 2214830097) (lf 123159664394326) (lf 2214830097) (lf 2214830097)) (node (lf 133605361344659) (lf 91263491948552) (lf 133605361344659) (lf 133605361344659)) (lf 16846315707) (lf 837748701165731856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134986279256752144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12081004676) (lf 981902372551442508) (lf 12081004676) (lf 12081004676)) (node (lf 65426781003847) (lf 120952453562376) (lf 65426781003847) (lf 65426781003847)) (lf 1056887)) (node (node (lf 81000833945388945089052676) (lf 774704903452196892) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32439284441139) (lf 1004403881369075724) (lf 32439284441139) (lf 32439284441139)) (node (lf 1135030266232520860) (lf 8117315071340380995604) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3490079)) (node (node (lf 86321931657363) (lf 98967589650476) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772715033) (lf 105014769516586) (lf 31339772715033) (lf 31339772715033)) (node (lf 16040943819) (lf 93463052255274) (lf 16040943819) (lf 16040943819)) (lf 3440993)) (node (node (lf 33537050976269) (lf 8265123228703135580212) (lf 33537050976269) (lf 33537050976269)) (node (lf 43435877294091) (lf 134153237332036) (lf 43435877294091) (lf 43435877294091)) (node (lf 136355885498548) (lf 1098999263142838340) (lf 136355885498548) (lf 136355885498548)) (lf 6346364587667236257808))) (node (node (node (lf 1409392645) (lf 92369177608216) (lf 1409392645) (lf 1409392645)) (node (lf 2751782921) (lf 1008926169741606996) (lf 2751782921) (lf 2751782921)) (node (lf 1794139) (lf 7748299120674179547148) (lf 1794139) (lf 1794139)) (lf 1958111)) (node (node (lf 774704907479523460) (lf 123155772080156) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1089973376620322962) (lf 1098983321835044876) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1585337444088922144) (lf 8117396136133673811988) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3309875)) (node (node (lf 3691192343) (lf 138550008840236) (lf 3691192343) (lf 3691192343)) (node (lf 833265998702641304) (lf 122607492448306) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 7584210991) (lf 9002839868166017318962) (lf 7584210991) (lf 7584210991)) (lf 3178869)) (node (node (lf 8117288054694580748428) (lf 131953878499386) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1695823) (lf 1098989372571549770) (lf 1695823) (lf 1695823)) (lf 16577650871) (lf 6862945479326081286160))) (node (node (node (lf 91269532598407) (lf 100065759117336) (lf 91269532598407) (lf 91269532598407)) (node (lf 102815948431499) (lf 14966128703) (lf 102815948431499) (lf 102815948431499)) (node (lf 9224371956933029675162) (lf 6789203536828359393292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3187075)) (node (node (lf 1140957193) (lf 9298140883638609985564) (lf 1140957193) (lf 1140957193)) (node (lf 12416622771) (lf 1004413777510744084) (lf 12416622771) (lf 12416622771)) (node (lf 1925315) (lf 945837292588253204) (lf 1925315) (lf 1925315)) (lf 3342661)) (node (node (lf 18143619751945) (lf 622638) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064504365) (lf 105015709057080) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852679219) (lf 101162049568824) (lf 7852679219) (lf 7852679219)) (lf 3383707)) (node (node (lf 1269911) (lf 13825114190) (lf 1269911) (lf 1269911)) (node (lf 1728595) (lf 828739301008310280) (lf 1728595) (lf 1728595)) (lf 17249018041) (lf 810727102864588816))) (node (node (node (lf 10403029131) (lf 927825091759816728) (lf 10403029131) (lf 10403029131)) (node (lf 3154468879) (lf 14965850120) (lf 3154468879) (lf 3154468879)) (node (lf 68725987057741) (lf 1098955282677465100) (lf 68725987057741) (lf 68725987057741)) (lf 3195149)) (node (node (lf 14161191059) (lf 123156577386536) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 105014501081126) (lf 101717107957927) (lf 101717107957927)) (node (lf 62129454243881) (lf 828753597881057318) (lf 62129454243881) (lf 62129454243881)) (lf 3293523)) (node (node (lf 3959644179) (lf 12080218164) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 122609103093820) (lf 581699) (lf 581699)) (node (lf 66528306159701) (lf 120952453627964) (lf 66528306159701) (lf 66528306159701)) (lf 13087703092)) (node (node (lf 6509830161) (lf 123159932829786) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970752647314) (lf 909820588183601160) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 9298289549712696230074) (lf 117657408552976)))) (node (node (node (node (lf 1597573) (lf 9150593946049359642640) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1135026961187029068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12618104422856248573974) (lf 115454224400392) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2105595)) (node (node (lf 86321394720907) (lf 98966515908636) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031319405306755432466) (lf 122604942295052) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778331) (lf 7453250299084138692628) (lf 778331) (lf 778331)) (lf 3227943)) (node (node (lf 99516339658901) (lf 819749695282135084) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524279119913) (lf 945860936517435434) (lf 66524279119913) (lf 66524279119913)) (node (lf 15772246187) (lf 93465468174378) (lf 15772246187) (lf 15772246187)) (lf 3539297)) (node (node (lf 85837127537679366701088780) (lf 117659958689846) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 58829979607051) (lf 115461539381318) (lf 58829979607051) (lf 58829979607051)) (node (lf 8121147495) (lf 990902975675990090) (lf 8121147495) (lf 8121147495)) (lf 684626313297985552))) (node (node (node (lf 1155205) (lf 774702703892070424) (lf 1155205) (lf 1155205)) (node (lf 3825541129) (lf 8265123247394833252438) (lf 3825541129) (lf 3825541129)) (node (lf 50033349713947) (lf 6272640659568023879692) (lf 50033349713947) (lf 50033349713947)) (lf 8658067577)) (node (node (lf 5301723143) (lf 85767544733724) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864371) (lf 1004396185324437524) (lf 64325255864371) (lf 64325255864371)) (node (lf 876645) (lf 81368558567444) (lf 876645) (lf 876645)) (lf 3359031)) (node (node (lf 10268893331) (lf 1008900880974053420) (lf 10268893331) (lf 10268893331)) (node (lf 1116994424494424216) (lf 1004418177570586674) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16175194343) (lf 1098976173398392882) (lf 16175194343) (lf 16175194343)) (lf 3252619)) (node (node (lf 990879889489035404) (lf 9150566947541339553850) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12322920488879339913230) (lf 115461539561554) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 70926621122665) (lf 774698303832293392))) (node (node (node (lf 9740061028098481635332) (lf 10201169944) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128654404575370) (lf 122605478772744) (lf 128654404575370) (lf 128654404575370)) (node (lf 53332555817045) (lf 828739301277106188) (lf 53332555817045) (lf 53332555817045)) (lf 3285391)) (node (node (lf 1204243) (lf 11274666024) (lf 1204243) (lf 1204243)) (node (lf 16443154611) (lf 1004423673115541524) (lf 16443154611) (lf 16443154611)) (node (lf 7047258181) (lf 1098959680724336660) (lf 7047258181) (lf 7047258181)) (lf 3293511)) (node (node (lf 10330428896601853558792) (lf 14630469678) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860077) (lf 945860937456959544) (lf 68723570860077) (lf 68723570860077)) (node (lf 7718199347) (lf 945857082321043512) (lf 7718199347) (lf 7718199347)) (lf 3539327)) (node (node (lf 1237135) (lf 138552290541646) (lf 1237135) (lf 1237135)) (node (lf 63228026216531) (lf 828743699054886920) (lf 63228026216531) (lf 63228026216531)) (lf 8389615675) (lf 100065222246416))) (node (node (node (lf 11476885643) (lf 1134990677303263256) (lf 11476885643) (lf 11476885643)) (node (lf 3154485289) (lf 122610311200776) (lf 3154485289) (lf 3154485289)) (node (lf 51132995575837) (lf 1098955282677530636) (lf 51132995575837) (lf 51132995575837)) (lf 3277077)) (node (node (lf 7748434236364146507923) (lf 92364614500392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1004418176765280294) (lf 100617327796375) (lf 100617327796375)) (node (lf 108807751488355205487820840) (lf 91266444918822) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424599)) (node (node (lf 10537361547) (lf 119858847760436) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 12818645052) (lf 1728707) (lf 1728707)) (node (lf 68727329169461) (lf 990902974870536252) (lf 68727329169461) (lf 68727329169461)) (lf 13826023502)) (node (node (lf 10805780625) (lf 136354475212896) (lf 10805780625) (lf 10805780625)) (node (lf 51132995624981) (lf 990889780730806280) (lf 51132995624981) (lf 51132995624981)) (lf 70926889558109) (lf 136349106503696)))) (node (node (node (node (lf 1204363) (lf 6862891440528599253016) (lf 1204363) (lf 1204363)) (node (lf 127005875298439) (lf 963883575726997582) (lf 127005875298439) (lf 127005875298439)) (node (lf 1108007568553951382) (lf 990902974870536200) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105535)) (node (node (lf 95117487743109) (lf 100066027552796) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213615283) (lf 1004413776973873164) (lf 133603213615283) (lf 133603213615283)) (node (lf 1827035) (lf 801722101559345172) (lf 1827035) (lf 1827035)) (lf 3195179)) (node (node (lf 702645114753925252) (lf 11543347244) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107974297) (lf 1098983323848310826) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980517037) (lf 1098971775351947306) (lf 16980517037) (lf 16980517037)) (lf 3342691)) (node (node (lf 86322065875085) (lf 136351656640566) (lf 86322065875085) (lf 86322065875085)) (node (lf 981897982089117834) (lf 12818645062) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130803) (lf 1098999263142936668) (lf 16712130803) (lf 16712130803)) (lf 702640709794234384))) (node (node (node (lf 1543577607) (lf 10200924184) (lf 1543577607) (lf 1543577607)) (node (lf 12416524455) (lf 9298276029010826690656) (lf 12416524455) (lf 12416524455)) (node (lf 121510733439179) (lf 6567806579146423091212) (lf 121510733439179) (lf 121510733439179)) (lf 8658034785)) (node (node (lf 13892722831) (lf 1116978477548535836) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286613) (lf 1004403881905946644) (lf 33538930286613) (lf 33538930286613)) (node (lf 843843) (lf 945837291111743508) (lf 843843) (lf 843843)) (lf 3359035)) (node (node (lf 14429642899) (lf 1008900880974118956) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949019) (lf 1098976173398417458) (lf 67623924949019) (lf 67623924949019)) (node (lf 1080995317913796814) (lf 9002920932959310135346) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3506553)) (node (node (lf 221207) (lf 13825065036) (lf 221207) (lf 221207)) (node (lf 1843407) (lf 120959097700444) (lf 1843407) (lf 1843407)) (lf 13872528070710259417144) (lf 774698306382430224))) (node (node (node (lf 2885787659) (lf 119856968712216) (lf 2885787659) (lf 2885787659)) (node (lf 3020251149) (lf 122607492284424) (lf 3020251149) (lf 3020251149)) (node (lf 51133398294605) (lf 8117396131735627300876) (lf 51133398294605) (lf 51133398294605)) (lf 3350935)) (node (node (lf 5570207763) (lf 9297978760649094119464) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025301) (lf 1099000914557960212) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986815079) (lf 8117333095634495160358) (lf 7986815079) (lf 7986815079)) (lf 3293515)) (node (node (lf 12416393367) (lf 16912449582) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810909) (lf 105015709335608) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443662515) (lf 101162049650744) (lf 16443662515) (lf 16443662515)) (lf 13087473688)) (node (node (lf 1826959) (lf 16107044948) (lf 1826959) (lf 1826959)) (node (lf 102158438002440724053245970) (lf 990873288056143880) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980599019) (lf 9150404794865009737744))) (node (node (node (lf 1155085) (lf 9298167903037351002136) (lf 1155085) (lf 1155085)) (node (lf 7583686697) (lf 134155384815624) (lf 7583686697) (lf 7583686697)) (node (lf 105181121517887267174711324) (lf 9002920912068589207564) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3408153)) (node (node (lf 46731190542357) (lf 963862685006069800) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 122606687420454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13282196226605860028456) (lf 801734196187250730) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3391835)) (node (node (lf 14698111123) (lf 138550545711156) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 12818366532) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 112434676543674628493180980) (lf 1098999263142838332) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 15033983072)) (node (node (lf 12148121769) (lf 138555109113976) (lf 12148121769) (lf 12148121769)) (node (lf 64327672045637) (lf 101159767834632) (lf 64327672045637) (lf 64327672045637)) (lf 14020102025499227422780) (lf 981863889644388368))))))
set_option maxRecDepth 524288 in
private def p24423 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19aa358c6c30d61196638486588ddf1c24377472b8e5a1caa372c72d0dc9039e39e80e68de31cf437846b38e7a1aca37bc73d0ded1ca63a487468dff1d2437f46918e9e1a4232ec74f0cb91bf63a786fc8de71d3c37946e18e9e1b8235fc74f0d7d1ade3a786b68e3f1ca439947078e521c1a353c7370d4d19c639b86708d1f1d04347464d8e821932375c7410dd518563ab86148e3b1d4430a471b8eaa185238cc7530c291a463a68614898b1c6c262468f8e321312346c71f09891a2e38e84c483871a3c0e146858d22070a33ac68d0385197634581c282e71a140b940e78cea039a007c65d001d196632c800e8cab195400746518ca2003a326c64d001d0d061b1834086870d8c1a1443b892e10ea209c4990825105624c8414882f126420b43b789360eda1cdc37107350f861b983e09cef125425544a7892a129a254c4950951397624f8e5c9c9f0da47274127893e049a711c3691c4538ce1bb8e329c1b14147064def86ea37ba6fac5691be9378e1ba8de29b9f0db46e74ddf86c6377a6f3c3751bcd1d0e1b787429b870da46e14db9890a36e2103c039040d0ef625183bc8897127c22543a586ea0e921cfc375073d0e761ba839c85ff0dac17f430386d60c0a182c36b06090fa61bb83e8869b0da41a6434786d20d1a1a2c36906890fc61bb83f087d70ddc1f5441f8942107a17ec36b05f90c061b5830087430dd41d043a386ea0e8a1f7c37707dd114e24f8452889f127c227444d893e1132228c49f08a136be1ba8dae9c5f0ddc7174dd186d63742343c49509561c343a4868706c605ac6e5819b016201fc06a4e7582aa39ce38786818e7a1a02738c03306fd39be703837e8df31c5437c46b98e7a1ae2736c22100220832735c57d1cd30dfc733c6cd0e69399606e8e469cc719e439a4e6189d6174272fc51909a539760c181269cb7178c2ee82ae9cb337ac724437f86da0dfa72bc5e1090a18321f6c37707d939561fe8d869b1310141fe8d888d1318fc2368e4903d21c5c0cc86c50d11394e0b885db07a210ea728c1f702cd393e2f18346895f12542574e4d8a6e14d42694e4b8e1e1cee39e873a9c9312540f4846d0955366e6cd882f062623726cdc31b0622213a5e5cd9b1c92064c0ca8bca9c932f7c0c78bd49b372f645e88191181d363e66a8d8f07f6366a723c36d00660424703837e87db15a41f64e399c722192713ce271165391656f8bbd07f62e42721c3fb1ae10fb607a83ec9c8339044688469117d390623684771431389e713892c9c7f00dc135820a987b323c61e818f19e90d261b483489c7b07140e781669c7710941f446a38d861a8a71cc8f3061e267a71bc1cd03b6059a71ace2b03e2073c0d84e3381de0fba718c4a1093a10b2717c49f09420fa2716c4eb09d218ca14ac1fd052938ae0f881669c531fdc4fd828112b9389e1aa89b09c4b0ddc07783ec9c47178c1a44e2186ee0fb270fc20b0cd31474269465f89c2010c27d80570aa31c94272c7090cd10b9e272855105ce131410b865f0e3d0d2e1b4834a9c3b0da42f1834a9c3718dc2b985fc9c330b5c1074e1789ae13ea125c1fb00be092a70ac1fb00be0932709c4d706fd384611f8301045126ae4d58e1112ca0c4c4be4e119356210a707c039023938360fd806b04991b3638486cc8cf31c2433c4e0b806e083a704c36d075a06446e78dd71c0f1b3c33dc6c30cf538166108c2507f23062701c103033138061708dfa9bff02bc32186328d531d043544dfd85b637ee01c820c9bf309fc3e34df789a6160c2904df581ea0fc2175c36505d537ce33186c89be300b41be42a5804a36ec15283009bdf01cc1cf4ded894236f4012817503c11a963a786a4895b125425681971bd71c346f4c7490d0d02be2ef85dd09a502ae0558013015d379e03983a09bcb05b421e4de380e60e8a6f0c50b0a491c4e38a87129bbf176c0b883409bbb0da42f585350c65376e24f83690bda18ca6ecc56901ea0aaa0dbc55909a616842c741b5836a07140db4dd7857a101406e810a8e87139c02483868cc71d0c3314dd58bc618ca6e9c6f30e9e19f232bc6570e6615fa6e8c5af028a0c0236dc6db0e821b1a6e7c4d9006610141c04dcd87fa037c0854dcb83d2070c255868b0e9e1c2a33bc7290ced372634187150e7d049e2f0844e8243049c00a81209b8f0dd428b807b0741371665e82dd1949370e2f583469b83134c29f855b0c651b7e07580e903c1081e16d823f040d1a4e6e086928d3704ec18f81668cbf197c34d46d78e121b5a368c7410db5193e32786d0800b001400182bb0dbd37063a087208d3b1d0434e46ed8cae1bb2391c4e10709194e32987228dbf0ce42a782968d5b195c35646d38ca61b4a34ac7430d29196e32d86de8d571d0434946a18d561cdc3504dbf81de04926dec13f028600926ddc141027a009209bc139026e00926dcc5e102f6113a6dbc0ed055536d66da899f061223ca6dac30d062e23724d5c9ab06320c3442749ab933e0c2c432434f9b6a26ac1a7892708ae24a24d5c9ad08ae26aa6dac9231b670d3c4d34db198be033c6024d61838e073c0d94d559aaa35641d48d609aab0eac1d68d549b5f05dc0bd83a29b5b07240e881b29b570ffc1f98d669b53132415182289b4f1e143ae82810ed93696076802509a20ab26d1c04b009a07826d0c0350249) (q (ReplayFast.packedGroup 6 0x3c9e03882589e4b131c26d8de71e470ebc1c24f2180be024278fc4e114d93c76244843f083d3c6e37c871a9e3338845dd4f178502253a78ac23f1bf93c2e26482ae9dff08fc5af4b359c422cd2580c4c715fb00641144af98a16378a575c019014d2b9e305858a8d071a0c0aa4ae386d62524189883e95c30da41b58ab381ea15a41574a858a16148252cc9fb0626267225bcaf9150a3bfc5708f0b15ce12dc1b4861f0c5a2bf452c8ab305c20b5458085d115c62bac2dc833913613c363fb827912b909161b4824494b303e457c8a851dfe2b847858ae703b20da40e58a5902ce0544122c853107e091441a4eff86d23bfa542ca8515f212dc0e581d315d63c3478a82e11e2d3c5678a8aea9e2f2acc0d6818f11193c565808af9150a3c347858ae70c3e18b457e8f138ba23c462dc892c9e1f033c3de4f0d84c23c1c5704f0b896e0b3c5718aeb15f20da47838ae11e13097419c891a9e0f0da47494af9896e07fc71f84b703fe2be47838aeb15ce2acc54281cb03a6063c0d6888304722bf2783caf915662a1425b83690396074c1678aeb035a2b8c0c78f0711412be625b82db15ce07fc57c4f078672099c5704af9950a07740e58a5901aa033c11b87b0896f12dc5778a850052296225bc4b715660da41b58aeb15f20b1415c8b0115c63bce2af82a895f32bbc5428ab315d6063c0e581d3035a225a577c26b1c1512de01c820f096e2c041b583691d822b8c1338ae115d60aec337c33912d512de25b8039041e096c133826b15c22a1402f8ef315de2be43058f05030e19bc0464f0589621242779c039041e09ac542826715c2017c25b825b012219be0678a58896f00e4107825b06d60da47608ae30cda19bc34e865315d6099c1358ae1150a0ce470a84b709761404779836913453bce01c820f04d62a14779822b15de2be430585930a4216cc2a084f715f93c0e19c829695df0eb45774f018c16164a77fc07104a53bf62d983329df7138402183869df3138470b4ef581de048a426c84b1092116c4264ef39dea0dac7798ef506d62c046fd8ab312ca3bc415e8ae29de73bcc4b24ef791b60c3c4214ef59dee0dac77a842b065d3bd677a8dfb156607640e58ae714b2059c0a888429def3bd41b5897d06622b9c18888da9deb3bc4571836b1de62c0415e82b715662b9c0b1832e9de73bc4571836b1c022acc15a8ae70b9a0cc2778c36906d60a9c00a820c9ddf0d8c2eb869087cb0f9420f45638ace158a2ffc5d70bfd3a7e05c8e9e9ddb166409884169d9307bc0598ec9095d3bae098863f1dd307b4773c1550d021c3c2574ee5830a17b42274ebf8c763afa771c0bb017a0092176c59d026a0bb238bc1310b321052309c70f0e221cec39585bf0c26151235ec4af1dba1af438b4ee19b76009414d83009dbf04d43434ed386263b4a76ec313025e166c176473f8b323b6439f87130df212bc0dd84149db7051420f482d88b620b276cc5990b752466097813112313b4e0978ed29daf11bc2388459119d3b56237847108d2232a769c63f1d1b07b47464ed1802200640564ecf82f20d2a2f5c5e70bd6134a766ce670af13aee09a8eba9d970b5474d4dd980e21aee2868256838704d42ce81c30d760baa6e5c4950262372c2574a19943205fc15342178082085a50ccdd91d960aa2468c0fd03ca066245fc8bf11a211ec50c48bf88e611bc45f4ecb8ace113a764c3b51d8f1b943884ec588d607b475f4ec398de033c6094ec181da0a9a75fce771c2338442fe46158d7a1852709c63b1c253af61bb837508993aee2ce82ea8dd31a143744eb982c60482262c65309893ade04886730d9d3ad627d86530d913ace10882409d6317ac128834a9d3b0da474e4eaf9c2239da739c1e901fe39cc7244ead81fe065a755c6ff0e193aa60a4865e9bdb1bcc38584ae8d5b02746f64655825a04ac14a86ad0ca93a9e0ba817700491b8e37f86e29d4b12bc739ce7302b53a8e2d386329d430e2c74fc53307693a762f383490ac7158c3194e9b8072083a74cc5eb06953a5e01c81669d2b11cc31d8e76868705ac2eb83429d27143412a4e91822a043c0124e8f8e321bdc20b4e8d895e39cc0ac419b82d6066c6f4870d09513a2e0fb8e811d13075c0b34e878bb60e2c21e4e858bda114a741c09f01320092740c1f701a939fe09d83009cfb04ec1814e139c2639da73dc17b08a139e603980ac9ca7066c6f58e769c7717842284e398c9a1b1a709c5ff1c231ca43864e09802a38826fcc0c103c137c6366868a9bcb1a8c3464dd78d221c2a6e5c65d0e151d5e32c868a8eab070c38d475389b239aa384c5d50e111d4635f83408e9f03d42b482ac8e9b004400d81248d0f07a4343474986ee38ea3a3ce1104490a961b582a48e8312546e542e783f20b9a256c1e9095912ae31f84aa8e7b125c7294737805a384a399cd9b1c711cb61448df88e470db46f8471580663822384c4971bc91b9e1b787228d8b00cc6eb424d83f609321c3c36f070d0bb61b282ec842f07e410b421583f208521ccc37107310ba61b282e884eb0d9c13a429783fa0a5a1bec36d06f90e061b6838087bf0dcc1ef438586de0e121eec37307b910f624b843c876b126c1da46858d8a1a12360c6c50d811af636286bc83871c540e146c38e2a1b9a341c7150d05003e361800e8ce71b0c339466b8d86) (ReplayFast.packedGroup 6 0x7c00d864d04520e3c26383a115392b8e183861f06d618b42e88aaf135616e475447b980861384016836b0f72385c27c85b30b7215044d5814900ae1984335864f0d9e0e141be83af075a0ea454c8f4717852a661b5858f0b261324266822900320e843058ba68f73010c016872509ca3cd21e9c0050f4a2dfc5348043047a1ee40ff83d31e561c9459484e515322a540148f34953309945b3866f161d1ee63d28a69047a2dfc002881f06d639b43dc8a990cbe00a47ab4a99860e07640e5836b0b72366c5c78a6d85c2059a3dcc3070c3e0dac316814902a21ccc562856f9c021742122c36b0022080411040058f4a207c5808b5f045608fc1228b4b16fe29a402183d30e421c9435484e5000a009c01c805702a22b12002cb0f16962b8c0158ac504922e3c7658b29000a2d9a1e9cb7f09c208fc5a5822b103e13ec2dc87b8848b2d7c11f822b16020da41b5824507a600b4536856f169e2c1c3db84e10086015406380a900ba006400f807304522d4c26384c90a0a0abc59185250a822d1c27c825d06721c8434e824c8adf09145af823f07a629b4016836d04562c041b4836b15c62c4c0fd8b9700ae016c01d80c7019e08a454c84c909b6382c054856f003e01cc5d082af172616e459685051c2e153c2624b978c3e18b40a88ac9049217445d085b9125a09745b54ae386d2187c31680431e7601540a88ae30ba238641248ab9156a3c245604ae382920dac5718b73925a0c4c48a4ae384f22b8c4ae4a6d805a2d7c11f822b007200dc3db8a6d019e2a047968a9894db015402d804302a22b223dbcb4f151a010c79a43d39602296c1b48a6107a62d7c3db8e1914ba3c2453247b79602296c01c8037040629545288f2b04be297415a890e87a7187c31685d11e722c0452d8a6504ba24b2122c66b0e4e0914013802d00663c7c52a820714c2092479c82391c2d0926170820e848b19ac39386cf16020dfc1be8b5f045608fc1248245169e138427c85410a521494305850b16b60e9c5a9424596be08fc115866b0e4e2c040ec81cb07a6138477c84f90b661edc17081670a8229b41228ae314b62ad413d8f4e94db14a43058ac108022dca122c36b04ba245418982448f6f07640e5836b0f6d0f4e5af823f160207640e5836b16260f4c2d9856f0f6f083c74b89aa8adf29b40ec81cb05c22dac7a88ac887a72d7c115836b1c2e13fc26d854104520044294820f0b120b845cb8ac8849319ac367837d06fe0da430f862d0ba209242b783d3174216e41ff840517362b240d58e2716d50f4e33586cf06fe15bc39386610c9e0db42708ef909f216e479c8541163e010c0fd8387081a2eac292850500d61334347864d07a6035c78c456f8e4e0db45b18b4f160e138477c81fb09f215bc2a0868d0a021492124c72706da0da40ee81cb01aa2e7c5b18a61169e2c1c54684e11df207ec12f80cf0ade1eec3db82490d192e7e0ee81cb01aa2e7c1d48bab174229b458985b904be033c3e14bab89c23be427c85b90a8237845d74b9f95322abc2dc8ef88f4b207c5c587a51eaa2c7453c802d16be2eac1158b5f047e3bfc779820f1e1e2e7c53c80430c4e187c1b5805500ae031c0a880ab01522b64792801905c208a43068f59898e149a5d5cf55163a2d7c11f8eff1de6083c78781fb173e29e4021802d06da0dac330866b0d9e0dfc1be8bab045200640568f25177e0ffc2008bc705c22b62792ca7903b2072c0d58ad902ce2ede0a882449757193c26484db1e4a0e141c38bab071a0e3c206868f0c9a0f4c06b8e21176d3c3e53c81dd03962aac06a825f1e1d3bce53c81d903ba072c01c803715b2059c55580d502a2097c067878e96bf0dac110801104151e965c58f55163a07ec5cf8a79008600b41b681dd0396096c1358b771556035402f80cf0f4a015433086650c9a19c406b808d030e063c56c8039024a07fc3d847a5955629e40678b7706d2072c0e9822b046e3c2c5af8b3b1e2a0ce456c81ad031e1e92580c36906d609545808252903f207c5c584d9178e3d4c7798b1d1eab099c7834f5386d608fc16e8e6c9de7207c5c584d9178e2d7c7798f2b167619bc5bb4ef396be29e40ec836903960b5c1708b3b16ee2b640b3833902a2214a40fc1d906d2072c0e9836b09ae13545c78a690f7208841118e6d1c023c2c71f8019098e0b74562816716522a540d6825916962d9c0a8818f161e0ce440f47b994d22e3c0ec81cb047e2d2c7aa8f591e0e2c3c3dc82e11ea51ee67838b0f03ba072c577820f1de62a5406a803904be1ee415a8ac49eb3099c0ff8b67161e3bcc337c2b30cdd3d565348f55019e3d5e1358a949eab07640e58f0714d22c3c0678a951c7e2bbc11f82e116963d4e5b38ac51ea3059c12e8f4f82a220d27a6c3c712513d2e26385209e93194c70b4f4789620f327a2c58b1e8713342904b9787f610045cb8b9b0aba2b9a7a0c1311db237266e481549e7f0a044a94de78a16379a79ec3a70862271277bcef711b139962028e649e77010c02b4f3994fa16e45304f378b9a3c0279ac0cf00a93cce5ad83f316ad19be1b4866e9e6313342c64efd82923bf2336c0cf0c9a19b40464f2f8022006c0914f238dae3c8c1d04f0b86d20dac110822300363c2a796c04302a2015a795c36906d60aa415384c91e53006c1144ef386d20dac5c78ef31651))) (q (ReplayFast.packedGroup 6 0xa5c358868c808b07e40318045001d243621883e0903f0d644d34679921a19e440f490d86d20dac4c8467995320db45408a6d15c200147aa867915422a1c1fc890d151a0b3c778822b14a22aac020873709c609b436386ab04292a061b4836b05aa3b02486ca8105863d54543800515222434116826d128e07fc46b490d9eaa2a2454347358ba216e471346799eaa2b841358aef1d960ac4167890d156a2c5c5838033080a037c33c810902a2296a33cc54d080a19e439a857d0b722c72486c26b000a2abc55e8b47080a0974136890c955f09ac5578ac103b2072c0b38bb714c92abe1358a88953b05447234a99952a3d541358b0f16ce2a263dc800494db001453684d9152a3d541358b670f722c3a536c36906d6207c4c8c55f05ae0aa240fc005155e3d541358b7b163e1ee612e8758814f005400f80a68f6f0d6447047a586b226423acc26d12151b9e02a856f04291b562dc857c8d5f09b458746a386d21434793456f850213e225bc43107350f4e02a83af8aa213e21c7c27912b50a4627084f884b30a0441f42478aba3882110cdf306fd0206016837f1be60152002c4b706d6207c3d2800504b60204110822b047e07fc5a58a61169e3cac1b684e100862c8c0fe82470c9e0e1c20682590a02131c266868f0452155c00d829084b32d3c53080430c9e0e1c20681fd169600b41b6836b071e2d3c3278385075e1a740fe836904b21d641d08b070d1e2d4c0358e0d052619321c7c05d0032007c11484c90c9a0394148ce2116ad091e016866104d61eda110c081000a1e9440f836b0442088c7368f0b0076006400d84c70992136c158824714d2298452e8dfd1ea6295453e803301ba101436a81491c8d091e1b4836b0446131c110801904b239b415884db00763c2c040800504b6207c1238b7f16962ca4587836f1bfa3d4c0fe8ac5171e2d9c06e854f06720e3c14b8b831e461aba123c36906d6088c26382210032096426d84c9003600ec7858e6d0102001412d87a5103e00b412382910ade1b5437384c30aae29b45a78b07157a2d5c5a383390f721b6432786a30d8e3854706837f151a2d4c20083d31bc529b61b4836b0446131c110801904b2136c264801b00763d4c56e8ba1163e2dec5dd83390f721b6432786a30d8e3854706837f155e2ebc2008de3087e2f0a3dcc387081a3882373c1fd06da0da41b58223098e088400c82591cda0ac426d803b0dce0dfc363864f0d521a3c3ac8f5315ba2c7c5bd80dd1e051d661b48259169e2c1c1c28505075e0e845a946e783fa0db41b4836b0446131c110801904b2136c264801b00761b9c5a78b07157a10041fd8b5b16ae38841f7843f081a2d4c1c385050dae1a2a373c1fd06da0da41b58223098e088400c825909b6132400d8f5315ba2c7c5bd840107f60ce45e18bbb071e0fbc21f8bae8dab096c2b781fd06da0da412c82b106d6153c36a83350b6639ac20283ff07f22b0456a8ad107de10fc5668ab506720e3a36ac56d05c515be0fe836d06d2096415882db1c022d3c5838b63168e153c19c838f16a60e841d183af0dce1b6432786b10d8e0a5c1bf80e507fe2d5c1e9c43f16b50a460fe802d06da0da41b58223098e088400c825909b600ec12d81d9039605241488b4f160e059c7008b63168e153c19c838f16a60e841d786e70db219ac1c6c23b00ad0a460a4836b1cda0ac411182210036006401d8dfd1ea60a445648e6517410a460fe802d06da0da4263825909b60a4455a8ac115ba0ce42a7838d01ca2b441c78acd07420e8c21f83af15aa1b9c1ff85f90cae1b521c7c5051bca38321c6c36904b22ad40fe82970d5e1b5c32c838500d60ebc1d08acc8523052426480dd1c8e0fec2028bbb084a3882123c02d06da0da41b58223098e088400c825909b6132400d803b1e16020440f8b2d16462c146fe8f5303f62ae45a0840506fe1b1c3278385070e0ebc20683a116621414035868f0c9a0f6c59a4081800a1e9440f861f06d618b418383d3071a08841118e6d1e1600ec00c84c709b602045968a5d005a08f4123865f02920544399856f1571091e18381d903960dac2dc8d9b14da2d02040c36904b20c1c0ec81cb06d60e3c016823d11ca1d64040824700ae19ac3938e170b72366c0b38e0104d62aba123c23d005a07f41b6830706d2187c1b5862d0292054418987331c2e235c47085d10e420a44170864d048e2ad23acc36b11b9020611e802d03fa0db418381d906d2072c1b5875900ae198433587271c2e366c0b3811711c2220c14880810c991d6611e802d03fa0db418383690c3e0dac316814902a20c4c3998e1711c21744390829105c2193402f8ab48cdf08f401686cf0d9219ac32980570626385a1c7ca5b06d208e4532833911c10e3600281ff1e560e3452e826714b619bc532438d800a07fc795838d165a099c589866f16d50e3600281ff1e5608ac3d283d3048a207c0ee81cb071e09ac06a8a89071a033c3ac438f87a6207c3d2822b000a07fc12281fd04d60e36016838f06fa0dfc0ee81cb01aa1ee41c68ae2871f1384016836b0d9e1b2433586531e76385c0a485b313550e3602184e1005a0db41b5838f0b6626ac2c781490a96157402b8aa10cc20fcc327868f070a0e341d78a98871f010c270802d06da0dac77c865f0e4205240a8864f15020e1409183af01ae) (q (ReplayFast.packedGroup 6 0x1b1406e857d03ca062414a887f08e615fa43fc49d0942124c24f84a3146e289409a8717016a21f637b867490d32f24365871f0d9e19ec26c88690be2128424f83771bea2cf424e8b83091a2b6c0c386c490d32f24250849f06ee37d459e854f021a052424e8bb70af111f65e484d907021b2c38f86c70dd604340a4854d07ba0f8406f847d10d621a42bc88718b6638c2435c10d029218743158307173521a6086849d093e28bc424c13103da18ec73a8e7688fb2f2426c83810a9a1b2c38f847d109215fa23ec4d907021b1c375854d07c2037c08683dd0d9621a423e88498bf22de223ec7070e3e136423e8eeb0af120b620283f9105a2b6a32bc6570d9521161588aee821b128424f810d17720ddc6fa8b8307d638bc5c98b3d15b6035c2a58bc9057a1c545e08403171a13647234715857a127424f88450912122c5c685f1030e13642bf8e630d89043638a8aad093a127c4358bc90a9a21245e0848909162e342f8818703562de426c83f915b60b140198a1f021921ae4118bc110932d6c5d6843110920fcc5c6484996b62eb424f8a07074e2e3238acb5b175a127c38a882317820eac5c68b93177210c41f98a069047182c28b471590462f2438a8bc1109a21ac434884890db0ea41c0486b97062ee42a68b5b175a0184411849d093e2e341d4803109b20fe41c086cf0d9619cc38f857f0be212340c38bab04b6024a434c2c116f1213603f884b893a07340ea849f171d21162028b8c8e2b211438a484982c62d82422c02f108a2b6a38acbc90e2a21165ad8bc917062ee41fa8bad0c4a2b8a38acadb171a100c0c88b5b175a0eac38a8dcf167a1b3c515867b1772037c083483d8942127c251839f073a007c26683f08a2f127424f848880f7127c251807b0a2e0e9241dc55f05590ece208840f07660ec43aa482d97062ee2411c49f1046127441685f1091102de06f8e6f020d02d605a80b70c9920b641d8823093e20b443e860b17922e345c1887307f22ee2416cb5b175a20ec50784a3170620b41e88bb89077127c2518b5b175a20ec43e8871071621b241dcadb16b62eb4411849f0946182c5e48b8d080a21cc416c869071621ba411c49d093e2f044118849178220f441d884b093a127c411882d10d618940e681d516f206cc0d882df109a09a41a9834b10a520f64258bc1093a127c411882d10d607340ea8b7903620d7416f88449077127424f883b08b620f2424c87d109221fa426c49d093e2132515c4a1093e2daa414c3ad0701208e5e181cd03aa28ac411482781da048a411c82317860482411cb79178212740e681d5093e2b6c0d881931052208c4134bc38c4a18746ea860c943f398c2bf482388b2208a43cc21b09a521ae5e1884b9096287c5e4484b978212744258bc1093a127c43c887d08de21aa416c82d1bca21e4239887c9bcb1174233887e9bab12742508de297872f0c4228bc1093a12846ea8de38b1210b26eac49f10be1274425c84b10fe118443a484b88b6212622b8876908b2f0424e849f1096212422c88449b370acc5bc4bc397862d845bc8baf85620afc1598adb175e2cf25e1c2b1039a0754515caef0365287e312861d0ada1832507c49d0942127c50f8a2b1782283c51b845f1421283e5e084a1093e11a422b8a0e849300e41244bab822e3a6a515ca1f171a2eac24f849d09122e0c5dc83f90c162f2250fcb7b093e128451584a3143e0e2c5024bab97562b6a5ddce4b094d2eae20283fb17922e4c5dc4b7f8ce219925bdcb5b17592d7e07783f096a72ab426b8a9316f62dfc5af8a8300662e5c1bf86c90ca62d4c2d98033172e0dfc367866b0cf638c40a48bab15620b14723800900ae294a5d5c5930b1e182c2ae855f15522a8c545819301be0ae40854b5f96fe2ab45dd8bab17062a8c5bd84d717862d7c33586cf0e4e0dfc5a983f30b663c045544bc3893a07340ea849f024206cc305848897772e0c5518aad16f6135c24e84a115622eac1fc837f0d9e1b24335865316be2d4c5dbc5b308592e0e250849f17052ebe0768e0e96ff2dfc5d5c02d14a52e6e2e88e3096ff0ac45568b7b09ae2dfc5478b9b06fe1b243298b530b6616e455882e105ae2a0c5458ba181ba391c5cfc1491c612e6e30e862b172e2a0c5cd8e3105c217425cdcb971506128424f82e102222ac41f583f915452e5e20283fb15622a8c5c9c55d1c5d2dfe54984d716fd2e3e0d6848a970703bc1f54b7f85620b6c16e82cf15062ac45458033080a2a1e2a780dd06fe1b1c36786cb0d5219ec5434b7b8476294a5b5c3771be92d7e0a48a531e762a6a5adc49f09462d5e285839c96a73be454d4b4b927624dc22d89348c0318ec30048cb9196116c4624b478bda06141a545558aaa175c14b4b3588de16ec7258e7689571254235857109562cc672585ba905b209c4168828965b19146ea4b1786460c0a589c049042912de03083ab096d2b8e1e7845515c52c062f0844a95c7112c21883ab140d2b86286852495a3142c1d04acd829210b2557c48902f61242555c48909222a860bd8452953313840218384951b138c10b46a78d2a194234bc5af1db5093e127818106890a2e10a828b0d4e1a5a544c01f01592a1e38f82970d8a0d642bf4a6d803e02a2528c0e50aae0f824ddc60b0b2126e62e6858e932317342c948a3937226ec22e88a28d63) (ReplayFast.packedGroup 6 0x2541d48046812b208c5c84047808a135c02386cf0ce60252066c4e3008208d410a4095893a127c251848b079a061c063809481932ef42dc8b58808f0ea41be400d909a0026022874b00122b3c56f8ad7158e01fc0e681d5035e003456f8ad7158e0ffc1d5849f140d003604883ff09aa00c441486cb0e3e1b1c327837114861284249849f086210cc56983771bea2aec0fe854f001a16d42db868f0a060e5438d86f90192104c20a80470709032624e84a10946288c22e88c281231384565400d8a9e15e42fc8ac28017058c718400987061d2c0228b83001a0db426b8031075a00240058ba517620fcc2a683810d8e023c34781fb03fa2c544358b32811f13845ca400b875a00c402284d706da2e0c24980610122292c5de800b07fe1cdc36386cf0d92193c368866b0ca60e6c1cc843304762e6427080430762023c1c34091875a00c41f984b70db60e02005cb8314e500261c1874b001a01145c18009174a2ef40308a731706033c005408f89f6015c2da85b71e361c5a005c3ad07fe00c426b83810d9e19cc047819516e1002626184bb07061d2c00683ad0062011426b849307e60e0436386cf0dd619cc1638a49176229c423f8a5107ba0f84005800901c2038c3808531021a2bd4066818d01920204048823d04b6081c5aa418d8dd20ed2066c3ad00620634066808e821b1b1c35583ad006208d45468215021a19bc05c81c288ff0eb401884d707e60e04363864f08fe2a645ca447f94920eb41f9849308fe14c42ec83ad0062135c1f983810d961c7c261845b0af216d42db86910e361c2c2f981bd095d17ce36183b488ff127450442c787061d2c00683ad0062011426b83f307021b1c375850510d20b1c590886b16890b1e3a58383001a0fcc26183ad0062011426b83810d8e1bac21883dd07c204cc03088690d92194c36587070e3e1b3c33984bb0c3a1274315849f08fe39ac2bc84fb0bf217dc2f986ed0ba20c1c4398a2f058e07b434186b48ddb127424f8a3910f611cc18a8e8d0dbb014c04745f3885628c223fc8690a0a01142dc847f02c62c944358b0888ff01142dc84c308620f8406b8869093e17cc707818708fe15cc4c245f385aa0b6c592400d970601145c28b91170e13542a683f50be616e45a68935001a141458882670cb70b6c74d400d88620dc425b86dd0cb61bb4345800d07c124d62708b80821b0634066810d011d17ce5c88b83170e011426a8a0116560fd4218854d06e22914249893507ba0f840068133140612dc36e865b0e3e1a2c2bc84dd09be13842f985f71d1d280e282886b162128061fa854d10d224d6375872f0af217e45b448b98942127c5af489b81da0ab243fcb8317690e0e3a5838287b31274251808109f2031c2a083cc87070e0c0188b8887072f145c18bb5008a13545d4806110e22e241fc83a90942127c2518a05140e28041c083d9072a0e0c363487183f607f458d8b3910d7099c765478b89c22e723a5c04510e2226c435874b17110e0e368837107060e623a5c3a90062011426b8b93176a01841b884a1093e128c3a58a05140e28043c5838107b21b1c1c1c64d07062e723a5c3a917262ed4507887f0ada01fc0e681d5093e24d43a58a1705c226140d98b7506be22ea3a5c49d094207340ea843507a22844509863b0bf61d2c3898e49036622e249ac51f1267077c24e81cd094603541e6487f8942127c49a83d1126521ae44d80610756280c26b803110fe0df4367867310d6024c507c25b049121ae24e849f08c621aa43fc3ab00fe21fa501c3ab172601fc312849d039a075424f8b8708622b8c50a846d036622ea4ddc50d0a45226e5c9807f174a2ea45c283ad07e621fe24e81cd03aa127c5038a0908ba06cc45b4871972601fc0e681d5093e2b5c56781af15a610c443888c507e62b1a438cacf15ae2e4c569843107561894571849d093e21ae2368a1490d310c452848458672383216cc55f01da0b64156482d84ce092238ac49f094637ba382c1b101551c0624f84a314051b0639d871888fb182c247410d96fe0152022cb8d008a2e4c5dc810d07e611f22aac26b04910436022810d05ba15542af89b88aab2de4022810d05ba2bbc55681db039a07543158b3d0aaa0c1478a8adb035a0ae40c7889a8aab2cf4022810d05ba2bbc556862503be07340ea834914f6035406787d30fb60a3c3f3410d808a04345b08555167a366c4b982e115b6054453d4555808a04340a481cd03aa157c16b89bb15de2f045568b79036606545d7889a88fb208c5e04045893a128424f8bc9008a2e345ad84d9175a0e9c1d48bc1155a20b42458489030e06ac2f88adb0066211423e8bb906ee37d47178b3d0a961c5223ec54d143e3732022cb8d179220b4022803100662ab456d886b16c20b6c577443b829221c2022c10d029221c4022434381da062601c8122808b2f24022854d031213641c086cb0e3e15e41a185f10a2e2f021a1c43116f501160c48bc909b20e04365871f0d8e1aa4367810d149e1284249849f17720ddc6fa8b3d008a2e0c56d40458a9e19ec26c836d057a1b1406e857f0afa07940b68555052e0a54233843b06b204bc38087050d721b043428edd008a0d0a0c4cbc909b20e04365871f0d9e19ec36386a906da043452784a1093e11f45dc83771bea2cf40fe854f10d22f045c18adb057a)))) (q (q (ReplayFast.packedGroup 6 0x15f21cac2c515d90ba657884a1093e0ddc6fa8ae5044e02d424e84d702962e4c7178b030a960af47358e470b662b32113c4a1093e037c06e8af716d62b920a5c033012902d60a580b501f21274250849f07360ba42028e45044e2c0a174c49d0942127c5788b87044f08fc1f58e2f002a006c2648227041902d60a5803f17262e1c26b803305d22d6407c8a731c6e02d2174cb9308022ed414ac2dd1e6d052e1fd83f707fa2e444118b8881f70b744dc40b59c6208f40a885b30cbd02460158f2c811f187424e84a10c5638dc1c1403f807e135c5c0403f812a00fc1748b80807f2e041b68a6f0e6e1b24329800b093a128401f842d0b6608ec70b403f86da29bc39b86cf0cf62bcc04a803f005603e40a48e371c8e041c11f82b1012a083401b8a9b031e2db2032c0ed024900fe06f80dd007e2e642b48b2e80c70bbc198403f8942127c06b80df07e22e6201ec3fb10d9002e2708a6f012a13840058ba3126a00b414a8a4709be12d425e849d0926127c20282bd06fe1b1c36786cb0dd619ec335871f165e28ac5cc803d01be0f7c08383e1030e05b401f84f10af217c4233848f0f1500f6270800b17460a5415e8b2f14562e6449a802d096a10141bf86c70dd612f407d83e1029e138449a800b17460a54162840501f600f4523814b0926137c25e802d096a0dfc36386eb057a2cbc5158b9907be105c37d8685086e2d6c047403d805a12d41bf86c7097e130401e864d00c60194047807b1619002e27080b5001602442e68935005a0a541588a4709be12d425e849d0942124c5c98593085a2e640a483fb01be0dfc36386cf0dd619ec33583df07c2041c0b6803f045613bc2788a330a3e082201fc05b00ae079c01f803d10fa105a05ac09509c22d4407c8e3702a213841ca8ba3047a24d40168a47096a12fc260849d093e128c5c98e31173216cc1fd80df06fe21d443788730d8e1b3c36480b50cf619ac329810700ae13fc0b6845d007e19043a04395852a0b0c04a4227844e0c7c190842c852b24d42708095052a0ba620283fb17462e4c5cc4295812a00cc25a839509c2138c1748ba30b9a0dfc36386a9097a136c579829517422cbc2af82d30556006c11f8226852b0b941778b2f01ba0a52174c09500661384271839509be137425a84bd1cd616dc2788af300660dfc365871f0afe39ac1838a47092608fc1ee87190d72104c59782e9059e0bbc46c441380660dfc36386a901ba0a5476e8e4687bb17d45b6439589c22d4425a8395145629bc04a8b99126a037c1fd8a9c8737187431585d10733127425080f91c6e10b21cac4e116a2038c0488a6f02a208f471b86250c3a07543158e310ba20e5442388310b1207fc1a48b6d10ee20e41ab8854872b13845c98b9907f624d2071c0f901c50e0e2e8842c87031aac33042c7899a149a0e1c269021b01c412b400b8b9a002a064c66b0db102560718045012a03240868ac709ae2e4c569837301222bbc71f826b0c160b5c11585290a4e2aec2a0850103fa155c26284f8821b03240868aef1c7e0c9c1948e30821b011407180c9012a2b7c55f85b9093a127c5778e3f056208ac1718a2b15a6153424484d5012217c42bd87311e922b1a071c095019206ac24e849f091503260048206812b002431281cd03aa127c04a8a8315ae00dc57c826b159e032470c8abb069206c456180ad172601c45698ab708620ce412e891c8193002404a8adf150609ac577803715ae18940e681d503622b0c0568071156e0d2c08680e315750256312861d012a070c163860d0192011430e862b16b62a7c5b78bb115de17e416d85d116aa16e450e42c785c22bbc103cb53152d0326312861d0c1a070c04a849f01922bbc5498ab1170617e45518431142d032604a80450c3a18ac16d85d101922ac454785b91395032630e862b05b61744312860d03860254022849d093e09ac10385271696133428688b901922df412e8b208193127c1ff8a0b0b7203245a484310bf2285a0e1c095008a189430e81d50c562aa45ba8aef04d60b8416a82db0c1a2f141a485d116ba16e44da893906ae287204ac0450c4a18740e18371012a2aa43c5887115de38fc13582e105aa0b6c115860d178a2ce45ae85290a4e13542a785b90a82140426284f6812b070c1d382c7105a0252163c1c3074e0b1c5778a96858f189430e860d03860e9c022862b093e0b6c2e8820715262ac45478b830bf216e455184311479081e13585270a1a02520e1cb5b008a189430e849d0c56127c54f8ba916de2bbc17082db0c1a2ec42e88b550bf216e451f84591479043656f80450c4a18740e681d50c560b3c0d88ac306961cd455f40e38c4a187424e81cd03aa127c2fc83390362183445140e184d6376204ac1d50c4a0d2c022861d0c562c445c48a9716d22bbc17082d505b62e442e8860d16562d342fc83390b7226f2006c26d051500265ad8009006200a45354009801a002412d862503aa3b2c1a48e9304c6097c5864009801201fc4994047935e0a044a5400980121874023856d001a0114315809501c20ea428b851f1d360b6c7898b5481c3127424f80e10a3e1222070c56d008a18743158e9b05b617447888b4c812b03840044047801a0024023882317622e4404a83a901c3145c28f891e808f00240068095008e208c5d8409584b6098c1248b7c808f) (q (ReplayFast.packedGroup 6 0x235413c88d690e70514182419d86be0672300ceaf0c011b0e39d86c28daf04d420a466f8dae19bc44546d781fa03fc48840c980863bec064805483771b5c0dd461586ca167430a82ec87af052407e83d690e3374c0ac486f83da208a436c2991c4521ae0df84ac8cc704bc175465180aa198c328486988a2112c0bf8e208d7b07b435e48558c8212ba428c45f13dd213632084a6908f25944cd8993132a265c2ba846917763b62418c5750b7520b6245860c9057218c13d883e8f231e4414848298086154414848238c82151425747c981e607823c9c18502fa0fba3c8c7210d5606ea3c5c14506051a161c785f58d0a24aa0ddc4e71625056e14285f482af056c0dd81568ecf05ac344c1030d1106660df819889771ae4175419d88e612ec6f5819c8e971f5c18687cc8e871d0c3a58791061a1e4a3a5c31306321f223a1c7df12fa0c2c3cc438f871e0a1c13d87c68e6f218c18c89fa8e6b0c6c43147118e22301c1188be48e2308ec1178cee80e701cc0544285850a1c42395c18506991c4638888f08e3337cc02d469389c6033434984f88e0307b4380438f871e1fd2380c59b025e18fc380471184ee256a383c28f0aea040c6514701895e1c3c34086b90e760bac0aa82bd0b751bee33080548df3330c2098cd68de704042ba82cc8ddb18dc2b985ba8dd318fc373c1ed095d1b5e34c86d70e851b6e35c82ec8db310a421383328dab0c3448a46d181fa3b9a361c59b0b75047636f811c8d83075c06a45518aa2015235ac16b0e811aa62ed8dd68d0b242c14087bc8d07243c2bb89228cdf040444745bf8b3616fa30ec02d00aa37cc39145f79c9612ba2fac5f512551516388872b0a8917d646a827f121517ce2f989fa850b09ec14288d68be709ec4ae45d992360d4c49745b780e202a22d3c1c503a203522bec34b1d9e0604056457b805a0104066838100a9154e0f981ac8a9700cc202854f0ea514ee0f980d48a631a4439c85ba8a2f010436386cf0d921aac33586530dcd140e1a3834900ee095a27bc1ed1d4913c60f68dca854b134415244ef89aa1b5201ec033007912ae31b84aa89bf18ec76243d983d20f6205ac3f70169137626b8e70898b0da459644c381723a82260c1711d0d105e0a08416897f08d454644bd82762c5a1f2c5a707c912ee0f48e94896f0db439b4493893e36e20a5c14b15fd123621f83a288ff1b7c09242d38abe0b4c2c742eb8b360baa222c17b089d10ce28384d2882f0864181441387fe1014669440f89c608521eec4a3017e07821ecc45d1ced0f5e415810111910e661cc83d712e603f442d43d7820603fc42143999042225c08088a8872b14ec269438780f211141d142e983e23a2c04e8097026e059a11ec63f1db1089e5d8807b1641088631f81ed1bda1c5a084c269015102d606f890c80c7025405a822100c62e4c0a5803f170e037c535802b044e2d340a88f2d0cce19dc08482bf16d1089e04a8227047e00dc54b80f9039a07545b481ad031e221a110c063047629aa085c8cb118d018e174838700c6088411e84d7012a02d401980df02150886031838705d2135c04a80b50066037c110810b86fe1b3c33d8a6714a60afc0854221805a00fc26b80b504423cb2031c3870732025406f80b50b9a0e5411582e902960f5c169806287af00cc26b837f0d9e19ec11582dd066e0524723810707ae08ec53343d7831e0ae45454399872a08ec531439585d200fc26b8399012a02d40198a5306fe1b3c364866b0ca60e521ccc009016a0f5c1cc410b831e042a1ccc00b09ae0024017837f0d92194c27d85b307310f5e01f800b09ae002401780b506fe1b2432984fb09f21b3c33586c7070e037c2b6814b06de08fc1ca8a4107ae18f42508493094623f447f852d081e1b0476c43d78dd6154c1f085d90ece1a3a1cac00b09f616cc5cf8f3a870f0ba401f84d7172615b40058aa3001200bc05a837f0d8e1b3c364864f0cd6194c1ca83d709f613e431e8a7300863cec1c387171db21bcc39c43d7972608ec5394395801200bc01f84d7016a0dfc367866b072a08f45394395805e3cb453942e9807e0ba404a8033016a2e4c53984d706fe1b24329800b008608ec1ec42e989ae025405a803301be0dfc367867b15de0ac408481491c7e025401984d7016a0dfc364865300161274250822b176e13ea113c2dd047e08320a5c095016a089c57884d7072a2c0c1ee854b0826391c158814b0b66163a0a5c22715e2135c05a803f0826391c1ee83951606052c1bf86c90ca60ba457b84a1093e3be420b8a2d07ae28c220bc1db0c5617345748303061210ac428441385d22bdc1ee855715ca0e5458180b5007e2bc40a584d706fe1b2432981db0c56052420b8e310b66173477c8ae906060c3c16b896887bb0e5458180b515e2052c26b837f0d9e19ec36386eb05d22bdc113849d093e0f842098e47021605240c383dd1c622bec246858912e5104e05a8af10296135c1bf86c70dd6089c1748af707c21b3c33d849d093e105c083818707ba104c2468afa882f0e5458180b5007e2bc40a584d706fe1b2432981491c6216cc2e68ef9062a2ba2209c0b515e2052c26b837f0d8e1bac11382e915ee0f841ca8b0307ba182c57d43dd816a127422e846514110e5605a8af10296135c1bf86cb0e3e0ba457b82270a9a0e541cdce470876) (ReplayFast.packedGroup 6 0x24bc4518926859318a429b85350ed6134c13b8915121614e449080b906ce18fc236833f123605ac3a0813505910b3631485370a6a1dac2698277122a166c48583670a72248431f84950c46186c29582cd0976246c1f1892f0b0e395c306892708aa1c5c48f43e38ae214c2166c6290a6e14d43b584d304ee245431f888d1c921c3c20a82c9884a249213bc31f106506e6494890f059201a451989230a6e14e429a862904ee0c1c36a8e7f12161dac490828d137a134c151891b0372124c493891f08ae23fa0dcc91b0aea24bc2ec846b0bae386c0dc8ebe84ef09dc0348a3312460b242ba83e30599140e0f784ae87c714dc29a876b09a614e4314813b06460c044de855f0546183c249839d0da6358a13bca3312460b2413b882d059b24542cd8751123d09de491882d0c7e14dc29c85350c46242c3b5892109a609dc48f84690ea2129c2cc870b124a1b841f184c3124d09de416827708d624cc28185d8859301a45198923059a0b2448746bd968e122a164c5370a6a188c31482c9060e1b5473f84170ed6223425e84d30d7a36a4344816b12350b26164888d0aea18fc4478e48859314dc29a86230c5204ec1918301051a22342ba863f02063924387876b0d66134c35e82c8859b243c31f8575105a223472482cd111f1c3c3618914859b15d431f85350c46040c724870f0ed61acc72686bd059920b618b88d48bfb18dc2b885fc8a6318dc485891b122a0d9c2eb859b0a611da62c7871d8992133429f4717893613042ed871c8da7248448f838b124d01a603483c714650cfe29a8623053e0cfa110c12f0b36223a034c835125a24a411086d300d228cc29b85390a6a186c485876b09a6161c72b891c82af188c30d860c80d301a411086d31192031c51b892b0ed6243c29c8e4d1242248c31f81ed0aea04047a0892507c6249c22b8e770e1e1c2c34086f10e761bf40aa8157081616ec2de81bf025a135c308823b087a0e2c30e43e387c6124a369c2210da61c5c5b9863f1486223238bca370c7e188c314892b0ed622347268587053a15ac1e789230ed23924183870f1ba21bdc38b89248ed32234311861b12462074098892507c620b2369c8c90da6243c38089148da728dc31f88c90c4624ac3b5890f111a14d472680fd0d7a0664238891e8d7b0d44281891a8c1f17646a845bf86020bfc0a082248a070a8c28144bb82f2291221ccdd108590d3e38687290bf50cfe522834704af060412b4221946e24ac29a852682e712ec33a40698f7a24b441a806912520a0c0b989b9122905ce41a892903da28dc4958539124221f4385863f0a563b241c480b3092a188c31481731192242c3b583671c9a20e409481cf028a19744928221079e10dc5024173906a24a451b892b069e18a40f6887d0e1e1cec311876b121e393441c829d028a2494110823d079e2842034c7bd125218fc0f68307092a0a0c1158a370a5624ac29c892101663b2443e870f0e161a0435c873b0dc20edc30786bd06ce1dac48a8e4d025e166c769841505d616fc52181550cba1a4477d80dd00d20cfc21c86d302e51af60f6887d0e1e18fc3b489091c9a1af420a81ba9487248c52089148c1f0c1c141831d121e0d3e4948a47111a28dc4958a43146e24ac29c863f03da188c295887d0e1e1bc439d8a490bb2248c49081010aea183c764892507121a5c45183cf069e1022524c1ed10fa1c3c35986f31245290e29a862302f23b3c1a482570546290a523c877124526e631f89b8948b14d4311834906960a7c12b8a4380423932520c12f103928fe267853e947b05ac1a88e02895707b425545238a0e148a0ccc1e51cee1c3c38686811bd206640aa45fd9dde175c1ac87450bf91c7637f871c947318c431781a102363b8c0f04a258c8215c4235889514490b2e0808575059528de2a08a338a0e14921cac53d072928c62ba8cb2945b12bc20a870e944b18dc2b885ba94470d7c44644158e7610542b68ed8943f04042ba888e8da304bc0f6830b0da1284e01a811e942315b42b54a0f805a0322502c453124d280e30d8629065216142e84a018ed6134a4dec3770ad2134a4dcceb30d7926d60d180ac90730a7418044158b3a04d431186290dee1ae420a4833853a39fa40ec1ed01fe39d4724466f85460d22307c13104423b641fe8ee68b8319bc41988390206207220ac4151d760f3c146856a8b7b170430785bc8d071a0c4af49698fe609e44ac49358c7624d2461c0c503c11d4631f857508d2230a0dcc74503721d4249ac46f094d24ce31f8573094e1c3c386873b0e5216ec3088e1a923b24a4490891f124e07b443e8ec709852446710845284ef24bc4af827711e9243650e8575131123fe26086e38dc6130a47ec1ed025e21ea341c68312b923662bb897c85cf3abc2ff427585ce09d2465c31911b5232641a8319121d230e59884a6917318dc23781ed1d7e184459a46838ae2254a26fc1ed095615c430884de833b07bc158863b033a11bc73b870f0e161bc4370890b124222342618e9f124e0e240bd8453079e248c34181010811228e2428e7a912b18442fd488f9b9216ea445c089010a225243ec63f095d21ee73a84a890ef11b40f583190c7e21d40678e7290eb03f418c863f10d63b9a0cec1eb01fa021c0ce4283850621d43de82770f8d21d63d8828390ea0a0c13e890a90eb))) (q (q (ReplayFast.packedGroup 6 0x1c5a13bc09f04b205b40348a8d03fe220450080fd04ee048479f8281129e198e0438477096230c213bc0fd1c5218f418c871709ee033c43a416d813e01a40b681ff04ed0f8e35986f284ef09643e68adb1c52226c54787a701fa2b6c714889b0e2e1fb42368e490aea0cfc38787ef0de20f8a110c7a706b21f8a0b6c6d1013e38a412c895504ee05b40f5812f0626188c50089c913be021c23b80ff02aa19f433f86b71bd2198c756828d02d205ac1a489ae82db2804140863d03d604bc18986230c361d0c4a78f3f010e11dc07f8155044219fc2b68de90c1a3ab4240816d12ad1d0e18988ac84ef027c3688e291136255412c83130e8609dc3d38adb025e0c4c1b286230c361fb407f8155044219f42b686b70c1a3b74240827315c61fc424b865c8e87027c3e346d180d207fc4d5809f0e2e027c12c87430da201a40ff809f12aa1c044404743813e38a2368c09f0e2e027c03481ff0e861b4412c89550e021f32368c06903fe027c4be87991036205c3ef86d10f5925564aa87d6912b0d441a988b48ddb22543764ae588f627e2571c7f102da1e9a54dca9b13bd2b7e31e8f3f15370cfc54d4a8f8fda0cfc5474adb83ca1e9a39cc7390dd922b614089eb115a2802569c5070a412b3e4af894706a6252a566c41f08592b2e79f89de957f0d4c4d7487583da21dc43a847113812ade080857708112ab670e89ae953b10944164a9b884220b254cc4250fdd2a3e21087ee951b09ac03440f581ea0fba545c7cd0fee0c643ca4a83938a0f444e1495592aa26723a5c74b0fed29ee0ff806894df045c7154a0191620a0444949eb93fa0a044af41bb84da06ea4dec7f70f2a0c4c3eb49558502252213bc7d70ff21fb413b87a68da3190436848ad84ee254a44dc63d0fe922064bd8281128d210641687ee8e2f1c5c3f9482d92aa0a044f447178e2e27d23ccc88110820a043cc425990c609643ca471785022562343c01115d516d608981ac895f18dc4fc43d9874e0eb463e428b80920a2a173c47305cd0f5e14c824e813f151c04f42c9915e26b41ac89f8833311744e2418d81de047a04fc5070d0e01a4311862907860f2438e84cb0a7e14844168307013e07fc13385a70d820d2c423828d0e9e226c156841f003e28042298553031a29440cc418d8a56063431e83d710c225e445789ad06a20b221ebc63d0c46186c2958a3f104612bc4f5870b0ada16d4370860d08aa26f41ec83d7115a0b1477543d78c7a1c5a0c6c9f710ca0f5c0c68a3f0c82070477349eb8c7a28fc257870f0e161cec3708ed913790f664b58977112e0d8c1ec41998332293c4fd419992f6218c4e488b113ea11c407e81988e2f1c5c42b43d792fa0f5c43242c9915a22bc4e3895913a627bc4f381e506ce126c05c82c8915b28fc43e870f0e161cec35f86e113d622b44de894712d625dc2cc836707b127ae51f887d0e161b844de8eeb047a03f415e88ac8e9325d44b589770e7a25ca0c6c865116626c44e589eb13e627540f2874906c61264098838b031929464bd89af06a222c2527c63f13e91c5e41f885d10b2214c42f83670e2d292e05e804e813f07fc06880d3013d292652c8862948f01344844a4581ba1932521ce4113c128fe0f481ed104128de2cc89968f93105c770409f8132027c318862f0c520ccc11f8a051b760c143e48e82943f07cc05080d4942319040cc47378e6e25ea360c1c70d81281605e8141009d280e07f89de936f0ae4697499f9aa2329415e8d2a915b22846ef88ac8e2f166438b488f90c207944574847866608fc182474982da05ac4db446788f6119c50a468780d209ac0fb80690c523a040eb80bd017602fc1e5820103fe132c0128687064639fc1508da502cd1a1e74080bd00d20f2c0fb8201017602fc265802503fe1c740eb85a70c462424120830702c606b421484250b1e2804343849108a21d2407b82a90e0f099c1a5468780d2188c30d860d08aa122c1338b4708a60aa41e7870712fa27dc4f5899f13f622cc4d881350c820d4434347078e0e18fc253870f0dee18fc423859b0dae223a265c4cb147d242631886230c5e186c4844a018a1e0e82383c9dd115e266c4d6870712f126f64aa89c313a2130c4f249b580de01b40f0493380de26d248ec47111ed24267168228822304dc0888024911f25d44e1875113b120b627482408dab1fac3a887ec8d5309041148011041d1a4608b83271c69183e0cf80ac80d328cc1e580688bb300d40568587803e047a164c38b02620b2229cc575197914c63ca8279107d12ee0458c4280d301a42a3838e895b11b443d43d9892a1aa41ec441588e2394a1f1c409079e1a5a19fc1310b320c6450f42778c6e079407f85710441067623884ac80d306742158068833b0f8c13b83cb00d209dc19f85390c46186c31488351246105425d8a030ba2243c2c1892f0f7a067448f44bb867e01a419284bb0a0704bc48a44bb867e01a4194890f02020c1c0f6887b08d2247a20ac2770a6e14d450043e380d2109c494433f84ee0b361e58282859305b40c64277946e24aa0dcc60b0a4d01a60dc842900d106e64968929037201a4519827712450446088816684ef18fc24a85370a7214d4311852b0c52242c3b5892106ce134c13b89150b360b3418382c9111a12ec08b82e912361ef4764850307121c2c3488eef0bb6) (ReplayFast.packedGroup 6 0x272c18d885686cb11942388a2e86830ff463842a19b3a0fec66b428d89b200cc2028e690b01027e1e583c90dbe027c3c082dd0c46186c30684550dbe1d5c04f81f702c6109418f832b07c6188c29585a701aa154c13380b1069619f4146827f09d207a4449428d93f626744f488b1135e293c0acc365026a1ad204fc2a10dbe0a3419083070b4e188c30d85890c1a11541f1809f0a56108c6fe855309be19f4254870f02b215141a041598d721a04118823b02b2213c176885c82b305640978131132d10264cd830f10c10d064ce8863082a23f2150c6df07c6169c311861b0a560d0422a860d05c2154c33e84df0542290c279882286831d5c1f186df0c62081436085a7081214ac265853d068219f229ec1f30a7a06ca1a0c4df09d20d0443144e984fe1514279895c8813027c295840909d118c636f83c30d82141c04f8629059e1e0a204c787081213cc3c2462f91ae3a7c47343e38c5e07dc3ab82050dbe027c2d386c10f0203541678dfd07c60cac18f855308aa132c2128ee301ee0f3c477874309521c3c46e86f711e623ac2cd86d689d318a4274462f813e1d5c3cc86df0d82188c13385a706960f0c314862f0c160b5c1708301036a1d0444188e508ee23a2274c839060613a470f462f8c46186c3ab860d08aa099c36f85a706960f0c36085070f32027c318862f0c52132c29f8e2d06061d6c3a0c82f11ba235c44188f111c223bc4738365025e19040b580b90e811e6636f809f059e37f41f185070b4e1b042a983c308aa0c1c3cc8321105e237444188ef11d203fc47e47998c521e0e19a86d506091e060fb86c101aa394405d80bd0232132c08845458c82151473b475b83e614f2256c1e901fe12b23abc09f02b51d4e0f6887a8e8b27dc188899a8e8707a444147379cba2b4238cc3ff07e6308a380c0490ead1bce136857a8ddb04dc72846df813e38fa36ac4e90a7d1b466538cb307f232b2112c4e9044915ee11a857a8d671acc20283fb1acd1ace6ad83fd1aad1a963528bdb17ba0fe45f046a58d4a10141fd8c228d4b306c1fe8c168d130054544467f84fe20fa33ec9f504fe2562331c06f01591846320881c8b2f1c8c01687188ad300cc202875281eb15a407a43918b2e22ba04fc391013d17de76885a68b7b2dcc41a44cb8786132a0cdc1e90335165e4d68355125114f60d681131471137e51f888e897b0d544d14433999a0fe4660441590c6280c45844098ebe1e14437877e87c7188c30d82dd0c190e4e0ff85248723186c314832905150d064fd8a590c7e26744588a4113bd0a864e4847111610a3630d8629051716242e842579c9e095c7114277917e390451a412b89ce0a2a023c12b0852011a0e0c30d1335011e2a385070256027c3148e291b4e1c5c31f839106820c8c25e813b1cfe105c10d853f051a0a8444082770866157c1c98047140205ac1a881c11e2e272213bc8810e2e07bc714827713d50a8604f812b0a0e0d0431484bd04360c8c6d3883309a50a362838341025618a425e821b0a7e0c8c20b8e7f02760e4404f8e290e2e369c3f18a7b051a1f343fc84330abe0a841c9c6310c4618bc30d81f11c56183408a8da5034237e21c8c09f0256369c283862906820c8c25e8e7f054621e21a0c09f079a04ac04f8da70e2e29ec4aa8e290682220418681ef0a0e14f42698a9d0c7e28b21a0c09f1c5225542cd871714f61f343a586d4867f30240678c6285d72a84244423d8c7e17dc11e422184421fe216cc50f07720e72165c9eb06be280213bc04706a6175c13b8aca837f0bac0df834085431e9c1a8816b0d121fb2146c09f02561f8c3e687171c520d4c2eb828d0e8a386c23587ec851b1f8c31f84950a563bbc2cc8a98838307bc0e042778ae211ac75f427588ea27720e0c087082905b63fc835f0f9904ae2a3812a825b1d3c34b412b951a027c03486310c5e05b47148259038209d4095871703ea121c0da8dad0dbe07fc13b412b83d608ac314863f10fa1c3c38586f10e761bf40ff888106320a343c187811392277c2ba81010ea211a42de8ee709ee18442cb840b081206fc095812d00a2135c1e784f909261c844f8864d072610f2146c31903d621f438786f10c7e0a0479f894f0aea040419f84691dce20b42048129079e107a13ac1c1013e0964714827514f6220414689eb0c6e07ac54d428d910207ac56f8e2884eb027c0348259038238a438b827513d629ec4408737051a2afc26f89de851b027c034816d04b2070453d88810e2e38a454682750e6e1c044aa862302f20d24150828d04ee06d2146c09f00d209640e08a7b11021c5c714827513d61cdc2b9863f03d6115473b870f0e1a1cec39486ec84eb07ac4f5887d0e1e1c3439d872903fe220418c8a251e7d0706034816d151a027c53d8ad303821c5c0fa8487036606d40ba82768383027c3f5809f0c3605b45468e2914f62a2c569828d0fc6096444d87cd0e02255411586230a5618a43e3875b038206d43068d6105b2211c18041c183da21f438586fd0d4a1c3c39d86f108aa121416587ed0fe215d4080840b0ea205c42ed85bd1dce0f8c26b843d038204b419c839104e90a3612c87cd0c4605e41a4828d059707b443e870f0d660b2c3f642778402048a0b6ca8d013e01a4714825902da07fc44082770242277c500867d01fa198c4e4467d90ee)) (q (ReplayFast.packedGroup 6 0xedc1da843d0ede17ec3bd8131082204d43af87710d3603e40cb83a9080d17ee1bb8697084a17fa2eac4d10eee1dfc1e2876d08b2130c370870b079621343c244d187920f161e28da689070dd41bb8874878b0ecc3c4851f14050ece3ba83b30f0a17f43b1876d078a282c3be84d10ba90f161e285f1090610bc24445d5878a24d43bf44d18e161b8426183c10eed120e1e2877f0eea11bc31d85fd0ec617541ba83770efa20e4550817b0ee6188430b8779090639dc709870d06ae0d4c394876b0ede17ec2b685710f0e09ac2fe876306ee13442a981ad03e207fc3b286a489a30b6c2e84483878a1dfc1d9878503de0f2c3ae43b38be215041d943c58be20ecc2fe87630ef21dd4241877d0be213441ba8377078a1ddc1c58421084e1dec3c3858b07a215c46ca45ff8ee204bc3af45d586ea0ddc2eb85d48bfb17fc51085ff0be20ecc1e287770dc61de41bb837510721dcc3b6853309361dd423d8a250bf917fe2f883b307821dfc0f4863b0eea11ec3b6837506ee1ddc73b870b0e1a1b8439484c30efa20e42ff87728dc71df43ba847b0eda0e2c3718708945b18fc2534a2986ea0ddc5804a27990e033c6124a2586ee166c2cc87710d2e1dea241c4831415288621387868bff0d642ff45d58ee6175441c877c941b09ac05447658eba1d7c0298764941705ec75e4a038eba1dac13c876c940307c408b81b093e305d408981b0935f18cc2238998934b1824302863284fb253c13e87ea933315841f748c588b211c423488c4932f11042f74957875a0ea45d3490388de11a4481490d8616237246cc5070a1218ca461c46b11f522fe4da88c28c0315dc235860090e71fac43988e4915b2674431830b12f5229e2ae83ee9147160c2694289851223a244dc35f136521fe4a9827f13bd1fd64a9827d0fd91cb639687f512b521ce14489c88feb09f43fa4871817e02ec1d047b789b2135c6b6409384c6024a39cc60b0a411c7e09888711dd91c0e18889648dcb16bc43946d185ba0b5c6e846b588861ad210ac26d04291b2e37583e08d7f35fc2028d6e8d6f04b46e846b3899a1642357c897112a2282353c4a11d45176e20c85b08983158c157443d88ee28f20dec38b0bb605c4260843d0e0606f437283b48d3f07cc0d84381808608bc27380550702085a21ece771d5610f234ac4d7010106fe1a981be8c731acc368456f8f6e1f1c48644f581ea1a5a267c775004910de472894f04fe272221ac313132a15c44d043b3899e14821cdcea7035908563538214871b084c4c94093805e063c049438586b2268a125cb6704963c1c587838504ba242a125cb670396074c133826b161e0e1454a824b16522a0456281ad0719092e54a800504961a7c34a800514d203345c5438d831e224a1c2c6af00090df645b8a0d08e62822126c0390415041e1c28b89012a00cc02284d706fe041c36386cb0e3e0df457d867d178a1afc1268b5d047e226c1d48e3f15510df65c4849f09460df402e839f17520ea40358aa901c22c6a1c2c095171221fc1fd88a31789041e0838a7686fb2e2404a80330d6e0db40fc864d00922e72083cb89008a135c04a803306fa1b1c35b836d0e72041c5d4807b0e2a2c6c554814f83f6017c32641078e722e2402284d7012a00cc1be86c90ca61b1c355800b020e19f411a82150ade1872083c7390d92194c365871f0d9e19ec36386eb0c9e2e2404a80330d6e011400584d7149a12742508bc50d7e0e343628107167205240a78a2b176a0f841ef8435086e10b42d98b9d09ea15e41c2863907650e3602280950e721b3c3358b8900660e6c07e838c87372f1435f86cb0e3e025435b80451712135c1cd48a397262ed2380c1f90e01226e5ad8ba890ff10141fc887f15ad1c8e75b87228e73010c5ce46b781be037435b46bf8a9e153435bcb3914562ed2300c63b0c0106fe186828f0b36175c39c86b70d7e06fa447c47303d23afa37fc4610e791bd637f86f4910304040f6815490ef07cc05081b2890312040934183830621da419c5e91066114243ec85f0626266243dc1850bda0d2243cc1c7035920ce1ba883290ef05fc01248758bc2114a41cc1851d09125e24d8497107117a62f285e909a521be28583a290bb01e41d148478936125c51045878026161a41cca270ae228a2419c50b09a520b62638524849b0b0c277416f8036047a033c69d00ce09340b7864c903b099c35d424b84c60ce4136824a82e700a402a40db8c8239da06cc0db01b203740b9481b86d6169431948178a36134a2d1c5a30ba11fc600a8a6c8fdf368c11447df8ac60aa23e3c57111b115862b285610c651ede50689810ae6282a3d6cc7f190e31dc79e8c828f33156c2ac86328f1718ec23585770bae384425343e78b42167c269405b8c92397c2cf85830ba101661f384528003016c00080588eaf1d5c478478395961fb23c0c30d12a91d6e44087cc8eaf235c14087b08e870d4c4d34741822e06d236fc13b02cd1b564918db312e50a861508d908b6b07240e880a10aa616d408d8ee28d6b144c1ce46b182760cda33ec063008919565578553092118c645389a506b2275a2c0c8830f6e23d229ec67d11dd144628886d4895f18fc25741eb83d62b6a274c63d149d132e2f088a287cb16bc3c5413f827e0f921d9c49b076510560fe86b087fb04bc32a43e391ca) (ReplayFast.packedGroup 6 0x38c15881cd03aa09940d68045012a002c05b867d08ba08ac01e8a53154600ac54b809389ae0fec03dc517096d00f60ef81cd04ca035404a804500f6089c5398a7100c2090c04986730d9e29ac26b803c84870ea45354227812a063c13180cf04ce1e7205bc2650486089c5588a7f031e00bc0308bbd01be0dcc18180e30e0a02dc11f8b0303f2098c33640b78e0a00bc0308bbd01be0dcc5c88e4509ae0ea425b86c70d9e02dc32686730dba1d8222ec2670411085e0718b7115860dcc06f845d04ca2a4c03d8b6f00c2038c561800f16fa299c015855f0562011433e800b0e0a08d40fc86590d32085c17282ab003e207222ec00f16fa157c18182b10c4a07541a582ef90760aa400a820d064a0b4a007c095058a0bbc5498265161a07ec0074265806e0ac4132820e801f127c25080e30c562dac04a82c505de2a4c5b880df0a9a0dcc02284d5001611743468a6700561c14007806b0e2a2dba177c49f0942038c3158b6b012a0b145b880df0a9a0dcc02284d5001600bc1778b0d03f6017c22e868b0cb21c14533445d893e128c282845c85df02541628b69093e1284071862b16d60254162807b16de01840178b71008a135401e8a67008a1c1436486530d9e19ac363849f09420c0c071862b16d602541628b7101be0dcc02284d500160ac432681f902960bbc11d87748c571f2459382c515750c0e3c2830316ca2d24162809486071e143e48b250abe0ac431581db0cfa084418182ab002a0aa4107862503aa1c1a3e4c7c9057202523e4c7850562025415e8b4916fa002479b81068f13096408087828f0f033c02084d70de618741d482268f0b025416182bf0f0a19f45be4785812a0b0c3c282bf16f91e1604a82b5057e0ac41088307164e18ac0ed83030abe0aac00a824104191dfe15e8e648efb1df4019802d14ad1df6563802b14d51dee185899a8ddf128424f80d701be0fac5de4473901211ac40a445d96ae2dba1d5c9cb10ae0c644b7400980120eac22e845713811176004849f140e002424f83f188ae27121d5c49d138d09a60988ee8840f0664460845b1175066622e8473142d02d60cc88bb08ae22da01fc4cd0a4900265ad8009093a128c01f83ab074e081c1e680c714d62e0402180b5162214341348524816b011411d83710942127c0fd806b012a09ac015852500aa1334330864d01ae037c1f88b86807f002424e84a3170a0eb454f83cd018e29c401f80e1162900fe022823b09ae1bcc01f806300862ec404a84030101002637784a3093e00241ce8b850dde128c24f8009073a0eb405a8a9e8e0b0104021803e816b11541e580b48ddf0f2c1d5820708aa02d60e681d501c609ac382400981c611540e681d50362131c26687570eda142c05a850d162a0024218c3cb0155002622a849d039a075424f8a9f0012097c07c8191035e3b5c44840b58756081c1d3850d162207ec26384cd0eda1d5c24e84a1093e0f2c3f883f1170e10c405a8b910cfa09b44b0846f12c502d61b880450016140426a854d0d161bbc05a80948ef316842cf876c87df0fbc2ae85dd0c191b5e2ce86d68eef161426943df81be0fec1ef46b18d620c12372c6e506651dd627d8efd00ad06160c285ed1dca0fb41a4477382f21a7a376c1f11c7a06b2061c0c30049186e04e85528213025c04e813680e301c408443e181be0f82307c89f104222bc4dc88b289ff01bc30744fd8c52186c2e844b589fe12d427e43c58dda0f1200bc01711451dc600b88328cd3005c33445e9802e17a20c1c01703050e6e00b839a8d5b005c356476f802e3a9a2dac0170b69016e00b805a87cf005c1f3476d802e205a3b5c0170f91044600b8110872b005c1ca42e9802e0ba23b2c0171dc51d8e00b8ee08ebf005c74845eb802e17aa3aec0171d051d5e00b8e5e8e7f005c726473d802e37fa396c0171bed06de00b81b6815f005c0574729802e3702384c0171b7504de00b81368c2b005c6de4025802e0092269c01709a5105606e854f0829155e002814b03c104d60e9813485cf07a4173417f83d2155a02cc17f00b10b9e31d82e687fb07f41fe449989321852380c63f0e7d0a962d482a486cb11dc1b246f58186013a242c48510ed040e1478103193d1bb637a873c890716742414515802e1bb2086c349068a145408644e78b861724319400d8086139c117800c8dff151c2a487988dc710041fd8d648d43168427640b7806602da34dc4e70e0111e6231847908da28ea32ec35912fd17fe0f481e70fe517f639687568bf7114c22685e109210a264ef82890fd9175626c837e878b16741e2455788da28f2145c6430515130e37084c28a8b169418144938b36124a296cd5518bd13466b783f91af5133e310860c8957363463a83ab1b09124e18984aa89070f1437a86fe887b31ac63283a718cd104628f8392880f0fe463443c587a21b5a0dec45903790ede6398c8107f2321a1dac4d50d250ece26b84dd09c237c21bbc315063625f21bac5a70aa5008e2ab8022852f14b42a241c5875235e209ac1d50c6503962d282fe8047039419c82970d423832010c1790689007622c88fe802f0f14011801d0042005c1e184cf09a21dfc24a83b30f121db41b3837506ee1ddc29980b90baa1df441c84931452120c3b9876308aa1de40b481c503d212a4387870b0e1a1bc4370865d1bd2))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c12d86850a92151c17b8211000a08a426384eb1eb215a42e881d51e1a28040408531137a0c4c337c2791291117611f825b00762bbc055868507820f1c01b80a900de0064070807308ba0e0e10d83828cdb2fbc5f883a717d9177e64a8c99074e325a1c1c5470a92132c054806f003202ac1088005070600242b487570afb142410b858a87070e0c17144cb8422001404a82f903c2134a1c1c211000a069408b82070afa0bec1c1445d84ba096c342854705ee08fc10880050452131c2758f590ad2003c0ea84cb0cce3c34500866d0b7221f4693845912d10bde3f58279129d00ee142823f00760f241e582f704b61494286850b0be611742ef8e9b1d1620ac1d2825f17a2054461545df8432169c11f82030cde035405d81110bbd19be0e481f700fa177e11985a50b5e10b222ec2f7007608fc12d83cb0a4a14342d385290bbe0d2c263803f0a2e0f241088005020a08a40f981f70022006c41582af04b6083c2f9811f05c60e9430587710b12097c635836508b917ce62b825f1a0900ee01d8284874b2fac0a88c9280770f2c11f80d301a200dc1e48211000a096c57785291466149401d82190afa0e94037876f01590e962638211000a00f41d282fb00c610b22bec5af028a070c3b140819a8e35241d38d4c8077096c01b80e10796149429485df0afa131c01f8a3315de08fc11580d305ee031c10880050452041401d801b1da2067c71e82af02f6068c41582e30c0e085c1f785f317f6353c6a38ca509ae1b8c04046598bf6122a329c02d06910bde17b83cb04b614a4292850d0b4e387431a855303e63a6c01c81130eca035231ac65304f618d217bc2f70509194e32988b08c6b252c1aa889285ef0f2c11f851701a6034401b83c90786096c01f852514662bbc0708de7098e14242be82f7012e18d40cf876f034605d471e8219055e0b8c415825d0422001410b866d0be729242f9827b0cb119b66858d07074e342231ac211000a00f4384810485ef096c07080370a4a14242be84c715de28cc294851704ba08440028ed1015a0e44114806f03860e9409482f705f620ac0f081d500c618d43038e2705c603e477486670b72347469183a71a4d199e68f8d25074e34a232cc3131291194e1b08355155a27f230bc6210c2e1742319c1a9034600f2315c41d09d60bec0a3842b0b61189605b8ddb0911183e3d383610ff10a1e27782870af515a629384a18c8a002430184a08ac7181c083456187f234c228bc9c904f6253a277c04109c608ec01684d709dd1416136879089df1a4c27c82790aa10a1612d828505050f4e02084e307a5139e2dc8c6e89bb17ac1a544c580f608a2260c1c30151128e03d8756894301ec269449f8c461cfc3378908893b1f3413c894688ff096c141428587960a1223ec07d0049112e2f4844a88bb0c1c30744518c4e114221dc095055510ce2f48450830306040bec17d00490fce2dc84ef04721cc432984b487c307fc29343df83923a221d2c36b027600f21cbcb4701e90e2e18f8a6e86ff0134025803c86e708ec2718516869310143628e070ba90c0e00f812285df037c0cf803c852b0a541778cd107fe32fa177c3f307ea331214ac43319a909962f1860c8487175c1ac888e84670c743b5411d807a1dbc08e42279b6a236a004c0090dfd085e00484e6842b00243ef411d80120472103c009117d078600488d883bf00244d741db801226620eac0091349073600484c0838700244da414b80121582083c0090f31041600487ee81c7002440d40df801211fa05bc009098902560048562811f002474e407b801238b2031c0090e79015e0048ddc809300243944045801218ca01ec00903c100be60f8c15075a2f4a007c28b0b42016a005ced7040d00260718009007a023a004c045007a0254071800b169a00f40718095001600bc5c98b8700c608d404a81510e0a00ac02b86670cee003c0048107093a127c06f8105030e11f2017c03d012a038c535800b839a076c0b3806300162e4c24e84a10066135c0248a6314e608cc1fd802f0859012601981cd03b6059c005849d09421c1411a842d0b66385c39284e50d9a015c25b815107f62d6201ec03d00120a54083403d816e08ac04a823f0296075402284d70066002c071803d0e0a01ec20286ef1c8a1e1c7178b97107a13340e18bb1042a2c8201ec22b060e29fc202803d14fe135c00780490a9e1dfc21d8568807b153406f84d70066002c03d800f06fe00f472385690d8e1b3c375867b07be37340f2871e83ab02dc022800b047e052c04a822b01c618940ea849f09461df4535870503be0b3c0ff8b2b069203745ab8b85042a3a4c588421586e207e4035821483bf2bbc53581df001e073424f84a301aa2a5c0678b570faa1f445c2838b0f9d02de0718e3f0012212c08340938086053a03dc23100f50126250849f14be2dac539403d809207e406f800b06de127c25184dd07661b1c28b85010dd619341f0805d072e0e94538402f8b663ad41bf400f8f92003c0178b9314562d12017c00f0f9200bc5a28b3714be011433e8b2b046a002c07187c9157600ac049402f8c4a075401e834b001e085c04a802f008a038c05b8bbd164229fc5c88e4506e6037c0fd805f0e0a38e425b42178c4a075401e834b001e0ac405b8aef156102de18182b10abe0bba01ec217001e) (q (ReplayFast.packedGroup 6 0xee007825b00d2066c1c78327059e0b7416d831d040600ac0c3805d00da02a43f88019007606c42a48061038609540a3403b801e00ac0c382db05ba0b3c0368083007609b40cd832905ee0c9c2988f0d071e0c1c0d481f50a92096c034800f03f225644af8683117100ee68b803b17d501b65f38cf119c632343298cf880bb003c12d806901060b3c086819b071e0c9c16d831d040600ac12e80a90fe20064036805d036203340ec81470a92095620e81fd83c20754293405d801e096c19480690106066c11582db05ba0b3c1c782f7040602a412e80731e1a0c1c01581e303520e0c33385df00ba19140fcc60d0c42036627680ae80bb0974336805d0a82096c29385091cf60f040fe81f901b107f624b884683f309e44a5835712bd066e1e5800f04b60ca4041802b059e0b6c18e82030a520e4c01f84c7033607ae0e78a4b0edd066e0f9809704b601a4007869f033607ac066803d0aae0974030c24b14ca01845bb41eb83ba1d940ea85db01ed066e0ec861501bb16c40ea40cd807a155c1258b1d00c2296a041c25b059e0952040c06f076a0156189808104be345c01dc0611a1d00ae01d802b0456096c0078aef041e004c013881d00de0c4c1da82f700aa09e4445808198da018463240558082015433086ab010209b425d87a681031e7c066808b18d901be12e8263186e312c5e68c4500c30a1c13d84ee8077003c12080c704b600ac1158aef1d36083c2d38013002a009c1e583c307922b4401f85290a4a140428685090a2e0d2c156803b06260ed402080550cc21aac030806f065a163c040808303fa31b2037c25b041e009c02080550cd61c9c33086ab0a12143457784df066616cc32185cd0c1a115403784b5074a097c636406f84f625644a880cd052d018617284bf070235d2015c00f048203742a082030456003c12d830706520b6c19382dd059e095401582731e1a14c40f583b300de0ed418981f9078e0f04052819b00c20fce03c8ad0814b393c6e183e080df01bc05242738cc6169a015c25b001e0374167825505ba0b6c2a0822b068a09cc1d980ab076a0f1c189825b015601040fc802b03360154330866b0d561c9c1f983a5874a345a0cdc2f704f2222c4498969129611c40cd406180c2125424d880680c300ac02080550cc21aac03083f384be09b42078c6c80c3310c689806101b10ed666d825f18750ece2a0825b04ba098c0558c4b186e2f342778c4484e70f2c06e41f99976324c65e826d076903660fc804100560154330866b0e4e03646918d0106e2291206cc6ab005601040fc84e3081e12fc27c836704e612e406c864c874b138c27784f909aa347a1c1ccdd17c632246708cd919be00b424f42558a1a207474980771c46149a06ec00f04820e3c06e82cf05ba0b6c11580c70b4e0e4c28b85010a1a142c01d825486272fac12f8bd084ab003c040808318da30ec5e881fd98861bcc63240dd871e096c1018e79059e0b7416d822b001e031c070866300761494056850100ba02060fe831303f202046058c1317b22fd460882551819020606e808119761bcc65a431399b633c467b8c8d19f2338c67981fb04ab10142a783b281bb010401580dd0df507f61b783711ae50376355802b008207e4040864d04da03740668d348103324c67f8d111a32345c01580dd0a9e135434d403b868a18d2007c03b04b60a0c21e823f010200ec108800504b61a141d281fd0a321914007825500d20f1c25083831cae0c4c0da82e30c0a025425143139e1a096c0348117022614c40ed8313085a1a5c33789bc874b10f411f80810076096c24e8e9b041e097c1318013103a0e0c1d284e683fb084400281fd07e6101c1f084cd0a0e15f2203c08104b608fc01d868504aa0e0c203825f1a32345c1d2847e880f020401d8bd1185611740a8843487e707f412d803b0d0a1504115824904aa0fcc12f8d1917d6345c26a80cf005220a468843f3810208fc12d843d00761a1416a82550706044c12481fd056215046368c6f18a211742a78f0d0a920fcc21185d10b3e3194710840683fb096c21e823f00761a14040825d04c607f412482550706309c5e6815109cf1bb429841fd84c6097412d823f00761a1404081fd04aa0e0c6138bcd189631340a8847f8b7210d6298842b1e1907f6131825d04b610f411f803b0d0a08ac040811705aa14c412a8383189630fc62681fd0a9e10d42dc8f0d0c9216942e8443584ba098c6258c4d09aa096c3428541188e10d41b784e105223c3439086490ba21a3c28083e6887b00ec21e847e893f064c1a4443d887a00ec17b849f093b00ec040825b1d36083c009881d047e0e0c24e8211000a2f4461581510a6210ac0348f0d08ba163c2b18592893b09741318c27057e127221ec03b05ee10f424fc08901161e9a21ec25b00761a1417b808109ce0f1c11f849f001e0f84248850b0879127e040821104b600ec342823f04aa0e0c0028f0d08ba00242b485190b15095640e850d04aa006403b8527093e183a273c25b0d0a08fc108800504ba098c2738519001e01a478684a10c1e0e0c2f98c4a8c1f146440e8255003201dc05b886d09d608a22f9c5b91899139e307827912be0d84449445d89ce31b21c1c5f304ba098c62040818076096c141823f04b600ec57780ab0d0a0f041e38037015201bc00c807308ba) (ReplayFast.packedGroup 6 0x75c2914107812a041c1714785911a021c3de439f9c3a2d1c1cf42eb88320baa3bfc2bb058a32721b0c361123d1df60728308863723a442d831b13c11b160a583e8862b1b143ca425184a2134a117cbfd045e33a2184c30906291dee3bd808b01121ea23bdc8b7010a1fea3bac1ab015511e61e3852888d73a6426942ff828e0bfa187c0f1055d0c261848843061e2592079c0f306950f4e23c846b07a50f5e45989b106b227fa0bec3d702fa0d121afc35f12e51dc60c98c328ed722a440f89e284272674478821312b50d961b288c68ec327544ae89f311fe26c23afc99b13de279c1e289ac883b10740d6473d8e7a31cc0c98c2c8e7b06540c78cc08e6b073c43c47318ce603fc36e43878a160e1a396c18308a50c5677b8315105d1cae76782ae8e5313d4216467f905e19fc43146778796056a078c0f10ced1c761e58528855b11fc294429787961bec2944295852e0a5420182ac8e0f180c03d872c8df318b430f85d08a5b1be446d439d9aaa14b438383a718b50c5618a890c821b04341ce4309862a0c2442746f992f609fc4a3462b8c861742209c6f9082618aa287c71d020d0436287810c87d710fc1f547278b9a1c8e79885208e3f01a40ea46b38d66148218bc317105e232c479471586d616940f047079aaa316225dc4bb11dd0dde1bb88f488271be420984011b3d1c1632180548e07190c306431386d60c4a23ec76f08f91bfe28e81470df519ce33988b08df7027c0ea46eb8dd62352377c8f10e6a27ea375c915061e20d236ec87f11d117262e185c90b97078429044ef8b9613ba339c88304fe224a315cd910806363223fc60708fd16ae026862a86b70d6c2d540838796020a1a4c03306910666238819887ef00e41fb466d8cda19ca14fc5e7053d0e2e13389ba827704ec1c540598bca016203dc21100f518f601687228c2718f4309406783f6019a006c00f00191b3e1a9878a8d2708d434946cd801e247a364c00f0a6d0e364a7838d11c9105619c84148d8f129457288c684fb09f447246c586361fda29bc53711a91ab64ca831113c11aae3fa88e882d705ac468427593f209d44e3469b8d3623ba2a7c75f01010ff62a783fc87ef0b5410642ad87ee0ab46c546a78d6e10b234dc861063627da1afc9e306be22a234ccc0f047635f2346c8e511d223bc48182968d171db439f84ec8d073894229401d90be214c430883f003a216233ec94712d625dc4bc801d12e119ee18689928257341c6a9812b19d1144e289803c8cef03cc01e4673800a08bc530429f853e0d1a337c9cb0ae62732336c22d000919ae602823b1ad1199e05e81108cc719242e8465d91660c4444f46539a9e08ec5fd46358b6a287a27cc4f910cd183e457897906a226b2300c65d12d517ce44a889a8897052c22545ef88d627320f6c1ed10ad0a5e6c782971caa0a52252c4a51daa17ba2f6c4690bd917be1be85ed88d611b4460434f8c760d3c73b45df88de11a44f145dd919224b22edc6450eae02bc35345c58482084400286450a32128402a412b84da04aa251c64504220014251427b84f601122d6c5ab121d127e1b58645093d16ae511892e85cf0d64173439f80f20e7a2bec097013a009220ec17b083910f60a1843c8aaf0d6448d4155923205522a5c1130236009220ec1d3026a05e420e45318a6220d229bc92d063620d229ac5350a6e1ddc27e42238422088c03dc00500f5015e26384cd0b62015a298c0ff111911460e984508a47073c03e87088a2f0d6c44b437788de0dda277c5c509dd144e0c1885c89ff007c56844f991ea0c3c4d044ef83c21dda231c4e7142a282423188bc89cf231405a44bb897622142348886897711b448e437788f6222218bc37709760c5c43244bb897625f225fc5ab09d912ee18d8842844f36d411344b99826302c5ec854b17e912d601a80de87a7115c4674357846a0f4a1aac35511420d5c45a4227844e1c0c4be411183ee0444728436193460d5c4e6435586c20d544d944a38436127a1aec36112fd0d6e1ad835d1169127e28c80af06250ebe1d78000893b051c1804497828e39fa0a8c151080a100c60c411982a230942008c1a82230464088447f83c21492239c38f08bb00d427f428586d2011402b828488b739842e885a5045110f604b86ac886b17b4395441d83c217ba207c0090b21101e0e180ac876b052c71043b38396077406a425384a6004c10740c5803e03121d2c07b02090e4e01c8dbf0cb10e3e06980d100790e0e43483e88627051c02242f78b4a0c8414540e38c86038a172c9db138211644ee42ad88020a5214bc295080a363a143c9790ef62182142c5e709a509ee35385ab09a507060e089f684f3278c4ed89d91382277442d8459109109ce0f6860084c7203c3e9880d0fb606fc3f3425f88e6115c22d880e84bb0fec2028c8284ab30b461a83f9185d07e60fc84010806356a0fccd59080a35aa0cdc3ff195d051e2d685a909a504362898044819b143426940a98b8e173c0224083813e148a040c1f1035901be532806d96161bcc5bb4061805a135c414405d8a4e1774269405587ce1742015c15d02c200f2007c285001e00ac120403b87ca10b2015c00f04b600ac01d820f00262074040403b95de00ae015818705b60b7416780830076003c037805500d900ee12d82030056066c01d81770151))) (q (q (ReplayFast.packedGroup 6 0xc1c0b28e810856109405e887106ca11543028609091617ec1e78513044a0c8c081860f14a21904426870f0e76011c0ea8595089e15ac4e5883112dd113e4b989a706a222a2081c51d1d0221c42d3848b0bf60f3c22a83b3008e07542ca844f094e22bc4bc899b020626b2253c4a70ad628b442689fa8ad71c3c38686f71bd215ac4b286d712e915ae3a888b3136207a451e44a79396268c4b787671149113e4f084e913ba269c4ca88a91dbe27621b2ceb91c3a0c1c26781570802183c1b282950a26113c23484a70d62077427684330cfa1d842cd8750894f08fc3a3820d09923822227ca51086e08fc276843309ce2134385870d0dfa37a44d1874902fe22921b2c6dd047e13b44e0843306ca1e92200c3d1047e13b421983ff0d7e1ab21ffc9dd09ce1e944e043d18dba10dc339853d08e21ab2169cf4b150a12442194185830a0b740c285cd05a615b42c98f010b1e147430186070ab215741838225047e077437284250eb61e0c38b8047108238a44aa81350b3a1c041e8844f0ea227120c2c30503090e5620083ff1b8906161ca81848687058c1a143958a261e0c3ad85fd040208fc1ca8295094e2abc30044a788aa1c5c2fe8783060e14743e78e29008e13a42ba86050c12129c189870f0d8625521cac163104d077619183250dc906161ca818503b90e6e1af85f301ea0a5211ec3ff196907762908a8515a614246e183bd03ba07242fe80a90be608fc2b54185860e0f343c1875b0bfa1c5c100823f0f9e1b94714815f02ca10942ba86f510820e6c2cc823d0ea206123e7c5fd060e173c2e3842b064a188c12c878912aa115447e456b8e2e1d6c3c183070dca38a42128575108232f47218700872b058c01c8f1502461b9407785cf0b8e0e52112c20d066200440a38313044a1ac21cac3cd072a14845428ad303c207741de43958c4618142b58669072a1a82372c6e508590c160ff85fc849f093c18243bd877a0f323cec03905b60484091887701de18063ce848885871804002824b058601ba0e4c1d1039206b23d3ccf5181e35bc68a86f31af91abe3b28e8080eb01d4568460186d217ce30085f30d5d180630086ae81871e9c02240c18182030a3e4c9e504d2217a267c619099d1ac635883308b37166c51b47378e6e2d5a27fc3e91c4213fc43447b580f619a23d9c491155e1ebe0b18080838b34fc1d48c54834f071463741a18baa1364766403d834e068401e430380260c0a3d4c5130d2d1e9e03d853e8acb18142b289968f4b276c4a989a711fe273a37fc36b0dfd1e7e03e86148f3b3d2c54283148f373d0c2118e248d2702bc30645678ace3b3a1f8c69308d20fc23ccc9f510c623f44ce43058e120c121b2c4e706c9188e30680d98c4603623caccd3031e32123c9c82111fa227a314c7f30c521e523c8c14b1c491dde6108bf7181e2fc40118c1e8e8734e468d8d870046360a38ccd9f1b1a0fe46cc44d189a235fa388c719182e0fd460d4459931611644c045ff8e86278a22bc5ff130a115c4c3446389ce0d9423146bf89ce18b207acb4701ea1afa363c6c708d211b444c46c7913a11dc4c346bf868e0d142b287928d5b1afc65c469390a2271a32ecd8d190a0ea46cb462d88c6117c23b88cc8bdf11a42f7462991fa1f5a309c8d308c22332279c4f30c250df6363837c82df00440b745ff88d2117c4c7451381ea2d1c3a744c3968e28621ddc6210c5218b413d4397872e2aca1bfc50b0776144a103c211000a06a40d1837f040d12f63948dd088a7251c4ae8319107d081e0d481a3040d0a861508d89199e0fe466143158bd2114a051c31505c50036006842b001a028c3498137048212f408a820c897b1a4c051800d0137026c376448391f2230c47b425584ba09521a0c973132a0c344f0425d84ba0d0463b446b8d5a23a21a5c4bd114906162ff88a481470904051851f0599028e00684290482003405184910309028e3498241001a1c44133851b0622089c051834b053e188434542438f82021c448418591ea10a421283c111de2394474893504861c2c0c288d711da130c47342c394ca033c54841c1838225e2053c0a71b410ad65fd80cf18ad094612882c3056e327a128ccbd056a34da047c08f04a211aa09bc483026d090e44188f511de238447985710485141660580cf18c908b6019802d17b1028e0518237045a2f9a241c11701350d2e1a5834705aa38f2188c1471cf904de08b86ec81470f5c188865d0f4a268204dc0a3013604dc715446b811e11aa006c3c700190d5e40287fb0fca1f643fe84830ffd0c561f686388613259c4b68983130a120c4c4412b862a1ec2080c41903bd03960678c188077003c41a400d801a192412086930a3e146c02a803b02020c24072855f0b21040600686930a360f2c324805500761c4428f82411c0220bc46d840f0d56040455e403b8a6a1a843bb400d801a090401d8732801b1504388878b0d26096c3c8800d06ae2ff40958c5886af135c1ab8be517fe14145f4435789ae0d5c0678c39045e31021abc02d09ae01841ab8cea801b301c6778c611abe3434067800c8f23099c349478b848238fa349c24105990b9e3d9879b0f6a0b9c3d7422f84da1a4a095c0cf025505b60b687a6825708bc09541f9879609f20cdc1f9194e066c659446f88de0d3a3c3c8f911f6221417388e28a47) (ReplayFast.packedGroup 6 0xc662c3818d024e21ba0bbc1c902ed0bbe0da8dad022611f2172c5c91e890b4e090839a85a311a422f847514750ae6213879b077a111443742a98a3a182402a41cf839e107a153c519094109a60168268833306641b242a585a20d0a144cdc7073d0a06284856484ff147420841518bd21a0a08cc1510231096601a82ee84a30fc4172410b82160f4c30941d7979608ec195877118d9073e0e781d70f3d07d60a3811e832705d40ca8193185103960728c7283a335ac6318c09019e08f20c8c5ad0322145a079c2ab01e60aa20c8c35d0b5905d66528d4d0322315a074c0e9083d03b60768174831336ac6ad41759b6e159c153416d8696247a08fc523060103ae00785bc81bf021c3df40c18a1a095c74940a788ae11644c6400b8d0a0c14005402b899216a42df400b803a00ac7a1800b04d614845428ad30a12029c04d8425021e38845508429091236b41de40a78eb600ac00582670a421424767828906e60e2c6a88abf06a62b3c14087e28057007401540a38c320eea015c00b04d600ac0fa8429090e06cc0da8175031100ae3ad800b0bfa0804135851d01461bb4087815d079a03041208211000a00f401581571b5e0ef2051c0a301f21c5c714828904b213a44dc8ee912aa04a409180ed0939028e14483dc801717f400e81ff01d6002c090811f07b9002e13384250146007405381ff01be38f402387830e2e00740e8816d05a6124400586ac83a30dac28e8e1d092e051c3a781d50529037e1b5801d02c21d3410080df1b7e04940e8801f01da0a9473f8497068a188428e850b0be61a0c2488783011e1342075c1ff0eb5029e0ff840103fe007405382670eb61e0c71489550aea0c346a88cb30c720ae41cb8d2e814f07fc051801d0e9a029c0ae8161040204946df80ed01d61d6c1e68241042208a448480051e9613ac0ea837f1c76023c1288d2d1ad60aec6a642518e9606f41a0421d8e223812027c21d009d04ae2f9835f01ea18e2051c5fd085207fc051827e81df09444cf40a381de10a4210801d06320c6c09581ff01450c6e28e81470852161c0b782050ec504ae17181ff04d60fb418d821302550c6600e842902420ffc08fca8b023e0a26714831904b1047e4bd828108a503be2148421003a100c0ff826b040a1ccc051811f01de161c075848110de12c41ce88728147028c14444038852100600e89ab02420ffe3ad83dd9c521e0c3c48a3086cb119c1b2417782ee01f2179c4c908a2112a14fcecf0d7905f614f817d043e134a139c211000a131212fc7830eb60dcc12c82730e2d08f612f82f283bb100c11e412d86660774096842c87a30da4153418383060c521dbc6a100c50e2e714875b0ae60dce4f587f886cb286c2328a3a86c70ccc39486e4865706440ca8cba85e70bcc405431f8d322f2c11d879485e72064230881285db19a42ae855915990b2e5f880cf18910af667d8cfd19ca323c61e834884ab04745138cb9057632820dfc8190fba06fc3f4411d944e0b1415e8d32818b1d3406f80c50249007600e8429023908965ef80cf1861084e35280cf04a9047608e82131e860b742c8411d84d600741e485fd044a08040ff801d05961b641b581f5096235846d681b5009e0472165c01d07920b2a0d3c1a71ae10b2e109838b03fe0b0c290850915a602a413fc1210eb605b43c487830a7238a2134c373096d05b63ad82cb02d9089611f8211000a084c00e8427066a12cc17985ca8427084c00e83c90bf9084e00e842703fe1b641b58213077e0592109c01d03fe1b6411f851d028e191c2588622803b099c00e41e98df618241dd41bd9c0a033c1db4185852a1ab407a8580803b09ac00e4171808e0c4a0b2c6070a1e163a07bc97301631b1c356408f89ce18b4231401d81ee06142d3801d05b60dd40ff82dd011e0ecc183816501620b4c247416586ea031c29e8673086e19fc36e847117961cf420984ad01fe00b411d81310192331a07bc08f030a007416d83750b4e07fc16e80f705a62a14247853d086e1294081cd7718d60ea46b740f786ea0ecc1e880b18dfe1bec2e38334811f00740c286c10b4e0c1c0b181ff063e0cac7408205059e16d435780f7079e109429e86730dba07a423684a90e1e1bdc35c808f0162084c4f482ed133902c613f84f312b9023e46e86d711d500760c285a7003a023c3ce83751e0a0ecc1e186b30a422a1456982d30a123a6405485f307fe100421684190529023e00e81850d82169c1d9816302ca1ebc1ee8f05085610943598f4b1e862b4c169864b011e0fa414a83fe803b06141d983c3003a03ec303850e803b06141e185a71c3a0ecc183810306ea121443b853b0f5e03e46fe8f150686115430280b10a5a077405484230a5600743af89dc803b1e6432087c906ca129c0de8171003a0d8c27889d0820706142d38e1d060e040c26f82250c1e294442a86410e1a37a41cc844f0a2608fc29685cf0b8e108c1928623094e09a422a817f0f2514b621686e50f520cca289ca510c820c1c19b852d0ce6108c1a884a684d3210c1348974894f26a4134885286cb215c13489c2844b040c75c8185018e089429e823f073208b66498cb519762f643798c8c844b0c1c1cc8c93197a32d465d8bd9196e1bcc26a822d047603244148c8d0c8208fc134867e82073ae40c283c30b4e387428e86c10766)) (q (ReplayFast.packedGroup 6 0x88c006402180b203d4010842b0275008602c8e0101ea003410880050a36150402c813b0c920f9c2c284230a6a085c21383c1014e174c0068211056215b412d826705ae38fc01081b50e6a107422a82810d6a0c040f18147004603a447740238ca6008c05480b300a62182053c4910ba615b413382d71c7e08140538159016203dc0a2415989be21ec0be809b028f13e4195834f11dd051626f8699063e0b241a788b4814f124407b866b014d04ee0068211000a00242c5413789ae09a2085c1ad058503d607a899100b103d616e805881d312a41a7870f120a1b6c46f40b389520d3c4d0870f0db627b2054c7f309520d3c38787e10db6204204dc1990215016602c809b0a3e002a051c211000a15242a381230399026e04d825f0a360f8471f826700b204ec1e380b3168e03d424480e90f62028c3a0808f0152051c6d840a985b602a2051c42d0e660cd4051841f1b62358404740e980b2097c28d809b07c204ec1e3826701662d1c24480f51c7e04dc0748741011e05143358147837a11aa0a2c2db052a1fd2074c25101d104de244823d0fda087411d871881d31ccc19a866a816704ec12f851b01360f8471f805901d2124409b8425016205141e080b2828b0df425282c90e8a194c16d81dd072a35c2059c6990ed6088416483d7144e12bc2b889d71366268445a89ed01660562058c491016104de2488733066a02c407b86991b620882074c09b04be04ec102851b07c238fc1338059026e10b439983350146003410885490a8e051400281b51ac2044c20f81df01d105160a28488826f03b409b4145885a0cd4051800d042215242a3800504f6110c22081ce8277026c102826704be146c0a3813b053205f4127413b8136097c28d83e11c7e099c02c813b028902c605883770f0d02c61738581016105161e38491028a03dc0b0831f0d3222a41108a27044a10140724161830a23a20a2c2db05aa374424b842c8277026c12f80590276146c0a3820507c238fc1338145059e0fdc14e829b001a1db410f83c7004a05dc2164145878e04ec28d814706d60f8471f842d0872051416d81b50912107c2a48547088209ea07bc4a504e903a61ce827c818b09d42f785df138102c60e48c0e814f30146ae8d591ad236c4030409b81d21094053825f085201642a485470136058c198836b04ce38fc10687b301da00541cd8278813703a421280a7085202c404d849104ce0a8406240b19bf6029e12f85470a9203a42148059014e0c8c0b180f704d6099c11f82c301620254345862101e502c6248839b01620d1c31085e70d1502c6248812b01621ab413b84a503ba3b0c0df412b892225cc1be825504c503de13580ed82c61ecc0da40a781d2109412f83c10a8e1524214851b0a82016412082670256029c04d8491073603141f684c3052a023c1a08d4c818b12441cd80ef01ed029e120812b042200141358267040208ac0b0815d018a08440028791029203b401081a7036636bc0bd80a703820e742b781d083831d2c1a08231043a033c3d640a7814e25ca0d3c0ed004203e4108800508aa2abc01e8105074a01d426d85d3042a069c0e0824504c617fc15a42458aea15dc4ff41c19812356c6b6833f0f6e0eba0d3c1c10e960d040f784a90e1e1bc4118834f034e19ec50e423185820adc2b08504834f102c0d382b3038908564b982150f9a0cfc3e3897e842b07043a581ef12fe1f1c1a7412b892e048e10d84ca81d303a402c833704be03a402c8267047e0f1c29640e984be0164074851b04ce38fc1068dfb001a091418b85490a8e0f1c21680a304f6048c095823081d30804133826b01d105de0da87351e3a05da074c25f0a3601640068211000a15242a383c7085a028c13d80e902463c141698215168e12f404789ab1a99085635b89ab042a05d415a80ef0f41048e0da87350c4a0a0420f40e982463bd4074425f80b2002a118c2b50ca61ec20e4c0cf18d5016602c81c9023b147c00e40a9852a23a202cc25f023a0164054851b0c9210ac21383e70846072418385b30a8e0f0414282b10642099c71f82cf036a08c4474837d063e22a2118c1b5052a104c07a82a5047608c45e584b9000a0b2402286c50bda174c2238631116a22ac44f8c1d183e0ec431d8498854b12ec0c242a187da0a543554285865e0dac1338e3f041a06d400a82d304f30ed414a868d06fa1a6212fc0a9084e047402c854704d6192428d83e70c4a124455781ad0396011414086ab0542084c352823b0f6104760e480591bf902a600e81c880b309ac13381c9003a08fc19480590c92109c3bc8423065a0c94183854709da1a2c14280a9036a0b0c0228095029617a414a808f04be25cc08e87ec8153122455784910bca06b40e580a880b3072400e84270ef2108c194832d064a09ac00e83c10a360c0c1d0812101f20c1c1008267047e0a9477a81230d16008402c825f84f2122412f835704a206f212fc2d1037a18a2053c4890612029c0de834283930c6c1a98305084e0ae421581c906a6099c13581b505a6097a15cc42b02420c0c27e861703920d4c1358dad057107260e483538a360d2e1f386628393109c1a58a85092213f41de826b03910d2e55784891e963d0c542842302a10d0e3e287d50f9623fc3e8402397e62fa4601802318010cae27c834f08110c6e30b82a90e05) (ReplayFast.packedGroup 6 0x38fa08ac12f06162202089c63f0c762512088c36b0e65043e3be8316821307b44e340e1826e019407f809881bb0f2c00440c183ce021c0cb407580ea05dc0608e9a807b07cc0d98113023600f2060c2db00e902f60078928814b00fc157407580422bbc167823f060e0c741948aef01c202941358aef0106038401b80bd03d6025c1e58529071e1a7c30a8074817b034c2038129018e04dc032809901fe08b41e48099095a0e4204cc00f111902062ab892e80cb003c000883480c70dbc02186508043169c2a9823f0796018c19481ff059e14a404183cb00ca12cc25880210a49019606085a700020f2c063842d097e149428580810866003c047891f057a04d4491806517be32643798cc08103075424584190bf50196007853080c70f2c1e483c302ee01942e385cf0a5220b40f0806280cb08fc00083cb007e20b4066852c80af154427d400180ae07640028211000202040878065149615f2040c0570002074c04080a10cee000402b81d3010207640b38e50807b1d9401e4057800207dc02b811700ca0424068825880cb000429d85a7017602f42a7405780ae000405080650ced01d601f882d01b90196032800105d200e408780750d5e04e42be40758002043c08a807508e61aba03ac00101421aba032c15f02c6000402b809d071e1dbc11f8a4a80af0dd40004021899e0782000c00104960764002821114960da41b5842b00ae031c0be8241004201fc04c86790cda044411388e914c22d3c4728b2306f6236c470828f070100861d98001800209ac02b400183ee05f400080d5004237ec1ef402183ee035436080bb0ccd000602b81f703fe05f410080010132034425a85148003015c0be820103fe0f0c115842904b605240638e8b1d02169c6df8065004201d413383930bf6023c049800117ee1ddc60782b31809000601680010b2e199426b8671190a3c84693409383223562010c05702fa080435780d703fe3a2c0328dbf0b4e08ac214825b0292031c0c283930bf60e7404782670322024c0108bd481270004330869d012631246298c7b108a31aa049c02d06da0ea46c980931a4106466b78d3905661d0a0c2ce81078601d20bec05702ef0f2c00e4147847204d632e83d9095501e603c81470269057630582a882b313d46e840578cee015c0bb803703ee09041088005080e05741e5882d02b105de02b8167864e2bba02bc42b0cee07dc06a805701761aea02bc429084a07dc06a80bd01761b0402b816702223a6a02bc1f701aa02fc05d85a707660f2c063816306460c9c11f8529007e20b402b8ad11c3a16c40578a3303aa13fc2268295011e1b543d341659a9635441fc8d4680c714fc03141619ab21b8c65741598422001436f8e3d0209051e22483a2828b1784434412d86b60642095c0c11375047626c865680af1c8c01f8056821714a4416869281f71d7436040ed8eba0352074c1d7063d0366007892c816f02ac0d484c0814f13fc39b4057905a16c423f40098012005c3424027924a245449383c51235002600b80590012009c2e385cd0a8e02dc3248329064a150411f865b041e0edc7498015049603b409b86cd01620de40a2840515820aec55c4027802e002402c86490a8e0b1c7ac85c70652149c066850903c204d40e5865b1c16042a004c059008e036402b86450782146400b83c7004e03a40538e9b1c16083c1898013002a0ccc56884250c1a03ec123800905e606d4125808f17662b541fd813681d308fc02c402780b2015c32283c701b214642a0822b002e0c1c30283131c16083c00a80270666052421280e901db0f4421d40e99e023a6c058825704a604dc36680e904960de40a284050aea2b2456c865f14a903a600781d5076a165410987c30ea21f0206cc059064e015c11582dd05b608fc1678541002e0f1c2a3842d081a12fc2ed80c1000a092c09b81470d99029e31080d880af152400b865b002e0b1c074858d0a8e11e47ac8059047e382c29380cd041e00540538323084a015c1558e210f6603b414a812a814f04b419980a706c503a600b847900b20c9c216831d001e0474074413b8a162bf41d0411d8a8e005c23c805905ba0f84284850b023a04dc14a841903c204d40e5824b08a204ea09bc00f124504761f0850b0a123d6416380cd05ba10342a384790a8208ac08e81e1026e0014125814786f205142028ac903762ad20a2c005178e2c7c1178a7c827706c44ab80ab01362a9a09bc2cf03fa00141258491030e04ec5e3813714f904ee002813b026e29741a48a5482772cec1a48ad8823b0bac78240f58e3e0a52074c837126e24ec48b8939092624c2058c00f121d02a600b8528814f10d41788dda80b3005c141402f86da0dbc6c04021875200ba00bc0170856016401080a9002e02c4053851f03fe163c2ae860b008e1d6c3c18e2912aa158c1868f33049502c630386030a3a125c188855f0f69005e01080a9014e016430386030a3a02c400b80b380f60902058c0a703fe0164010826704d6080405486070c06147428f8241042200140db858f02ca01142af80b1077207d2058c6030c0e090403d8a47077e0bb2054c11d0041029e01080538a3e17f2011c5a5023d0086011805900421aca011c3050043016401180f5004209041088005081d008e0ff802181ea016401085930b2219242ad855f0056)))) (q (q (ReplayFast.packedGroup 6 0x1405c836709e205a41208eb1018505ce1e1814e82bf050400781ff123d05060fc8436823b007410440df8ef6037c4464111803a0b8a083c0050c160b92041c5b9002500160418005003a2bba002c08304d600141088241032d020e04180050422090400683b30bf9020e1d9800880af020c00089aa8083010401684d709c6015a082c73f042d02b620284d9150d01b601984050235007600480dd0cee0b7406e800900520f2c00e8105059e0ac403a8525000a29f41258a7914ca296c52e850109c60db426c8414803b0b6c00e806d04d60dd4004406d801200a40638105059e0b740838e3f00ea092c03680ad080a04da036c06d0009041e00e82db06e9007608381110039046e08e85d482230b740a48008820f09ac08280e10155041600e82dd05b600240638075005200141258ab515b21bcc52a401d80120f2c00e8676820315fc73384b681af17cc0ff85808193135c1484071805201c2017c371005d00a61e58028816b1884175407382020ed2031c15f08f1017e0c9817518be063c657402984ce2b82010c51f003a005c010822b00020354063851f0a3a096c0ff824104ce09ac0bb85a70756387405a8bfb1a9e315c0038d468043147c21b401380e62b7402f801d002638fc03a86848027017c5f08add186a033c00980210011004e039805f003a0c1c007820b041214a400982cf1b8a20740148e4f19360ce433b87ba80bf2f846598237198a00b40078cd7020a09ac1338c351936033c0fd805f000e0ea41d68ccb19aa332402180c900c61a5420680d707aa0fac668410599ae2f846598237001e33140398105186a033c083800789ae001a082c03715de38fc12086cd198a01cc56e882d0a4a142c3428ccb074e335406982971266041417c811a820f0ea4292850b1995001e30e80070c7901ce03981a9059901ce1e58017022201a40a08c3507962b7401b8aef047e01cc665854901561fc43668cc5074e33541e0820703fa041c2d54111879604420a0c1a917c2033c00783cb0f7904460048240809b142c21f848d05b2007c0ed86090a922a12025c211000a1a1c025804d0c6500d66e884cb07c9006613580ab006a0064506406f82820bf200cc06f04d6092457782db0356069408b8685003200340b981c3078e04420b9c64908b50446216841b0d2e003c09b85bd022206246b54111822235941fc8d58822336ac1fa8d56815b1a8c0028029163e09b419c817280df01bc0d58035030200042c3826b015901be0ca806f04d61a12037c6a300fe19e40ca8555000a08440638001033201bc18386f904820442037c24b000a01bc59d8b050de62972037c24b0c4e187c306806f034e17e45b182db003a3a6a037c06f0009069e0d38b1f160e0aec16d897e834f00141b4826d067225320ccc24b000a1a8c58c826d018e2efc2bd8a74832b0f2c0c0ce3f00123acc002417386d2252a0b6c4c7002e0f2c290403d86ea169c360803c82a7000403a8336829b060470e412b9cb205fa015c29d005502d605a815f02d902d605a814d139502d645289a306a225bc09589cd02da162421389c7016a1c0c28e83e7002e1bfc37d800503fe0e3205ac12b139a178405a812b139a17844e288a513460d444b7842313820bdc4e183c51325053609589cd02da147c0a688a513460d444b781ff02d9053e4e48f170fd505364e489c70b662394439800110ae0f8c27986e882570e1445241258c1606e41638f590a0e2b9c046c21700bb142402e40839c521e043ad40778b4a18aa014c0291a6e01dc0cc8d2f001e243c15f8e9b194500a60148c5500ee2bba014cbf904b634dc03b81991a5e099c68180cf046e020c1008029008634f2014c05f005205cc33086650ce202340c3818f194634ec1b6814f01ae0492041c077033234bc6fd8ca3057e236a03bc19900ee315401b826b05c6020c1e580731a7e34ec0958d37168211743f8877500e20d146a183610c8a055c71d81db1e7a3502041c07718aa09ac041868482570e9c3ba8d4281070664171807718aa09ac5a08083001e034c292845d105a00fc082850b1ba234fc0a883c30da5020e03b8c5504d6339c0958d030f7234da03bc00f00ee069c0d6868480ef01dc0d381ad0106340c03f81991a5e2d045a18b3f1a6e0b8c032892b121609bc1388d4517f2169c3608543029a054c1a2803d1236223419d833d06b206543aa892f1a8616540ea41ad833234bc69b82e303fe01dc03f8b4117f2033c11b87b10002169c3608345007a220c2c081950a3a027c6a1849d03aa0f9c39941a78796005c1e587bd019e2fe203bc1990a1a069c1f0881d00ee099c7118e92834f099c12682e2833335140cc8d3705b6328c0d38e3f18aa063c69d84d701ba082c009881d1a06098402f888d035a031c00441ad836a34ec62a8bf9001218f42a98387038906a61e58016834f2d040d34199968206640d3c0750011066610480dd81ba00720cbc677050506462f580cd09960d320c2c0ef02fb1dfc4db8cb282ef190c383870481ab005c0508375002e028406a860902cd035600b86351e5e005c05081f30a3e007428e80d50d820ecc6d68605007237ec4138241093a13120b3cdad143d058e1e383c90d0a057e1e4801682930ecc03a4139887a358206fc0df126104be23b8471127d04a623d84711285046e171800900ea) (q (ReplayFast.packedGroup 6 0x2cc0c788a8816735441468d46815f00f4305800b000212c4216403d807a1cfc3ab80fd09d6003201ec51f00d21324008851f000a0f2c304849f02be0f1c06183c1001a04ec0078007111a196401e81691c7a03e406c89290c7e1e140ce40a18022011c13f80e0813b04841cc8046812f004400083cb001e065c487882d05ee05bc1148240812b190c085408d8b8204840234071824217042ee804680270b0415f801280c302840b3405b90b625cc185899480ab120c481890708ea2402027ca05027a03ea026c6590bee060a025c0110a5101260c683ed0221011e6538cb100962f5c0248c29008e001c067823b075232ac2858739009a1a540218ca8809b011c0268638809701246148bd70a82033c11d806119510126023803704d601c403481b71922003c08480490eb2322a024c62112660124069814b05f60522024c621009602dc34281ad04e5011e0238c29195e001c1d68ca6808f329c657804f008e0f04024404f836201266f381bb1955011e6538caf0a52004400380ab074e0f0c6f38caa804f06a41e08549001e004418380270092015402d80d9007624bc48d85d70c6e242c0238921009e24941f281231ba1013e29983670b32013c38986e91e99016e0bc8055009200442a48547060e090410d82c70321015607580278022009c26681a90a4d009e1e58017004e00447ac4027860e151c024876d011a1694354876d060e151c0468049004e16942e180cd04823ca432481c10221009e18381a90c92016c33185a30c2e13f42d085a50b3e062402a80cd1d9e142c550800f026e001c493845f004d01be2588aaa80b706a412440498796005c024864900b601bc38a8509044501be024830700de198c2d281a680df04ac02dc307001901260d486c8807b0f1c216400580b6146426480050e0900961e580bf0091006e41b80870f1d004601e80250022058c3058249036a2bbc00d800f0b12180c303856d00de16f403480d91252011431f803b0b2a16ec72586e680df1624368842c80a706cc33a404f83661c6a00dc6911c1500460128053007a006c0b1804f00221a1403486450b8a14643028bab02b210b2008c01b0d0a013c029803d0c8a0044088860500de0254059875680df00f402985c5008d0046027803d00a6171432286050a32083c008824102e209ca027c04f00de025c0da404f809e014c00d809c809f00f400d864504ca055c7498e9b007200641e084cf0c1a36b46b0810d015e013c17740d183e238f40d7409d899e18ac00540978a3e006c3f88645099e395c1f780f5026d01be00d868480a7006c004403f873a001a01ec03d00360a0a01ec01b00a5009600b801b81fe006c01280e30d3e05ec3b9803d03e627c42be80d1012e0274050800102c6003c0038137033200fc2c488a702c214dc2de821905ae01ba01fc3cb0222133c01f86770466065207fc01d0049038e01e80250142038c16f807481c700f4012819f029607cc00d80d1027200040b181a50859029630b8702804b2bbc01e401b807a2bbc01e8097013a03440bb87090356068c05083cb02c6038c01281110036396c014829f0149038e30a80011bc500f60008375007a035474d407f801e1ef41e581c501fe07940e48307001e04b405e846d09521c3449581c31bd2284403f85a701c504b61e581c9063a056a071c18700d2003c09680b102fe246c71185e30546038c2c7815283930c1c00781c5017a140c25641c5801e071400087bc838b003c032878e83870c1c494864110d612b2002c603000907062e886170b4a1caa092c017024906fe121893681530f0c1e080a883770e9c003411d828a0fa203ac075023906e606181891c6610642208044836f152430485288367003c0d9849b092a0f2c1e383c1002e24f20d9c49b092a06cc00b81b10792274a0d9c00f0936125434283c3079224f20d8c3c3002d06b617d82f50019069e00786ea834b1624267828a833311a422f8940818337a406040f189620e72012c1f30a96186c08880f10049043602285e1021905ae1a8816a820b22340f387bc800b00140824195800a0c3a026c0050099054e0028152807b001401e4125800a049209cc005027101d6002807481eb001407a40b7800a02da0c9c00505c906260028790830300140f44073800a01ca0bbc0050c6503c600280f082eb001437d410d800a04320b9c0050559057e00285da82b3001413d414f800a13ba0a5c005071d052600283a482830014153412b800a15a2084c00503f903f600281d4818b00140e640c3800a052a04ac005012901260028048808b0014022408186aa020444640b98a1a00a400b8526811b00140468662800f1b3400380211399001e06185f11e86053c00080b90d9a057c4b783ab0b1a19bc06288a501420f2406189c9129e14bc0a78001018e0504115800f138e04240a48c0918c6208c0038d5a818b17c405c896f0cde030c0a7800110ae061c07e8121002502e605c80c383521b3205cc14f0002057c4a7896f1392215c21389c70c8205cc4df89c10dce1c3c38586810de21b8408a8e9f13260e2405c89cd018a1b3c55b89a3079e1a5c41c8a828173057c4b78427138e27040a7800110ae272432081730dce1c3c3408115132616940a08325137e253c366864301aa229409589a30bc6038c05c89c307ca05642888b468173) (ReplayFast.packedGroup 5 0x8c01b404d9ad230146ae8a0f1ab1012e06e807501ba012c1e48011001e031c446807f026d012e1e5852907963d14025816d029d012e1e587268093000c2674041828603b2009c01301dd00de209819b0232020a00ec1170002005c74d4019878e2bbc05e8431079600dc2db80111eb201747678197003a001c1e587f1001e006449787bd123607bc2eb846f0ada1e2c0518110807f08d40204013802605f201ec22b032d00e621080b480670c1c08740238052008c2ec80318796012a011c0230796378401182d5003a0b8401c83cb001e1c7400184cf023e02542de803e80471a1400787bd006200cc01d801d0032001c01e800f05aa0b8401c82b101f215240248023009901260038019001e0124026c0f1125100f601e839c8047007401185a3073a246422a8752809300ec00780f9022613dc77480cf00a20cfc6208c4f18b600bc03583fc806701a400e82e10072142c34285270a16004401e8645099e01e418c4031849a0b5400e82e100621a142858069001e0d2c2de82ff0946149a018c019001e0b5400e82e100721a1401380310a3214246e18081000e009c00c800f00721ef40058c6518ce06341d3806f18d500c60fa834b0b79006e02785448017021c044888c800700041e58003002200a430486050c16115425884df053e002c00d84fd00ee168c0188287115a036c387870d0d0237a4007805b01320194058811502d6244a018c3cb105a122c00085250a1600c41018049009900c6126820b02220054062401b8002000c21680eb0b5e05d435b400b89620004005815d0859002e014860509620a7c28e80010006108c0c086b71355000e25880030a3a0574005800101aa10b40c0809c8017005c001c0110c16006c0368c6318c2135401e85f118b200cc62e80310a9a0fe40238085001616cc21385790342122c3978003085e1b2a042c4d5000204845e782b1020100ce036801b18b200f4304860b00660214005403398ae318c27e85a303720fb40238c4f030a00cc05640858c120004007819700d202340dc80a080db02ac000868914260212018cc6318ae316462e82c50a9a01b200dc0110c1600f4304801b0b46002c018808581c2011a018c6050842122c0008609024205bc2c3809f078606e456880390e59006e00880af003610ac007808c803702bc30584fd0c1217c415880b30372006c6a88d4b02ca351c2a680310235006e30580af016603e41588077007a115404b80df084e10ac042888d037e062c254870f0d02055400d4085810a001c04487ab0f4623f43c64085810a022c3fe88030f2e2004098861081670ac430585b30be2011c08883ed0c72))) (q (q (ReplayFast.packedGroup 4 0x41c1e483c30052000406381930c0e004430180130cd201ec1208021014e05141c1842d011e16cc2c48023003603ca011c033012633b46b4803f1809008603d83cb097e108c04f87688027000c1e581930a3a181c1e48001099215642c1855d004a10b4566813f038e0102001c3cb00063d0c7a5802300522a14010806304d6169c26e8013045600c401580608063124406b84330136040c0034013804600a41e580031e9609ac2d384dd0026008403185210a122a147a1804b005613fc43b803101ee001c0a3866a8063015447480d709a100ae24481510ca9008602584230842008c00183cb15a614842848a851e9600043258035008a09ac20c8aab000e0e7402b81ff0e65004e05480038786012c00180a50046004c02580010092000c0ab802103fe1ccc015866909da087c0258003079200040ff869b07961bbc39980d509be1474014820504d61d8c2d386c1017601f424e838905aa00c407486728063215438586e10c5d0086025800100920f2401489ab062e105c100814d0d4d004e011826b0046012c00183cb0002035428e8021073a0e8439b82890b0e017c023819b002620940ff873080271d3c00988968047012c1e580230a52000c05240238046012c0008031001e01c2011c3cb0a52003c02580030002012c491803b125a) (ReplayFast.packedGroup 3 0x504097800f026e16f43de8425037a030c08e4011800e003c0048003003200341e58455021204942758015094600443ab813702761ef4245888d12520414061800b062a12a412e816901821c3200ac003001a002408484eb0c420f2c09282c70a4e142c2488039155e1224555891102a20fb400a8111041d007628583f316ae2b442938127003e01ca00dc027003a034200bc39d0a1600240cb80690482149429385490782128c08684eb0275004e00080588013000400b40038012000602580010796031c00183c9020e004c29481731bc200442e1842d081a16bc20c80eb1602023c01e804c8027096c00183cb0096)) (q (ReplayFast.packedGroup 2 0x640078007078e004400b801d003604d444680050172149c0948501020a1ef4017800f01ca002c16584d7154a31e45ea8c7b03f601ac02184e10192032c01687210e4a1a74327868f0c9a019c2728e0d1df60a4c1ed813300a602440734005801e000c00c8017003622341e385490a8e00341e580050946) (ReplayFast.packedGroup 0 0x12000400785f5078200241e585410006151c2a480130456))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24423 : (runProg 6 (evenMask 217) (s24423,get4 s24423 0) p24423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h82 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s24423 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4872 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z902 82),(R (R Z5789 u102 102) u106 106),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2154,(R Z6821 u68 68),Z2154,Z2154⟩,(R Z3203 u54 54)⟩,⟨⟨Z256,Z5054,Z256,Z256⟩,⟨(R u24 Z1192 24),Z6030,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2377,Z7023,Z2377,Z2377⟩,Z3434⟩,⟨⟨Z475,(R Z5294 u106 106),Z475,Z475⟩,⟨Z1390,Z6290,Z1390,Z1390⟩,⟨Z2700,(R Z7420 u116 116),Z2700,Z2700⟩,Z3737⟩,⟨⟨(R u79 Z658 79),(R (R Z5552 u102 102) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1737,(R (R Z6536 u98 98) u99 99),Z1737,Z1737⟩,⟨Z2991,(R (R Z7733 u98 98) u99 99),Z2991,Z2991⟩,(R (R Z4541 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4910 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z964 u81 81) u87 87),(R Z5818 u106 106),(R (R Z964 u81 81) u87 87),(R (R Z964 u81 81) u87 87)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6870 u68 68),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u127 Z3253 127)⟩,⟨⟨Z287,(R (R Z5127 u32 32) u96 96),Z287,Z287⟩,⟨Z1273,Z6078,Z1273,Z1273⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7103,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3521⟩,⟨⟨(R Z508 u106 106),(R (R Z5365 u32 32) u96 96),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1424,Z6348,Z1424,Z1424⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z7464,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,Z3793⟩,⟨⟨Z704,(R (R Z5607 u32 32) u96 96),Z704,Z704⟩,⟨(R Z1920 u102 102),(R Z6598 u99 99),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3049 127),Z4754⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4964 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z5874 u68 68),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2327,Z6934,Z2327,Z2327⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z341 79),(R Z5164 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1301,(R Z6126 u94 94),Z1301,Z1301⟩,⟨(R u49 Z2517 49),(R Z7133 u98 98),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3596⟩,⟨⟨(R u79 Z555 79),Z5408,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,Z6446,Z1470,Z1470⟩,⟨Z2859,Z7622,Z2859,Z2859⟩,Z3866⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z5718 u32 32) u96 96) u102 102) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6692 u116 116),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R Z3097 u44 44),Z4795⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5008 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1084,(R Z5982 u68 68),Z1084,Z1084⟩,⟨Z2354,(R Z6979 u116 116),Z2354,Z2354⟩,Z3351⟩,⟨⟨(R u1 Z421 1),(R (R Z5247 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u82 Z1334 82),Z6234,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u49 Z2597 49),Z7306,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3680⟩,⟨⟨(R u108 Z604 108),(R Z5499 u87 87),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1520,(R Z6484 u116 116),Z1520,Z1520⟩,⟨(R u113 Z2952 113),Z7663,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4121⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5736 u32 32) u96 96) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2108,(R Z6747 u68 68),Z2108,Z2108⟩,(R u127 Z3153 127),Z4837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4884 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u114 114),(R (R Z5798 u102 102) u106 106),(R (R u82 (R Z912 u81 81) 82) u114 114),(R (R u82 (R Z912 u81 81) 82) u114 114)⟩,⟨(R Z2159 u44 44),(R Z6828 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u118 Z3217 118)⟩,⟨⟨Z263,Z5069,Z263,Z263⟩,⟨(R u24 Z1201 24),Z6050,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R Z2395 u102 102) u106 106),Z7053,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3458⟩,⟨⟨Z483,(R Z5314 u87 87),Z483,Z483⟩,⟨Z1396,Z6304,Z1396,Z1396⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7426,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3756⟩,⟨⟨Z678,(R Z5558 u102 102),Z678,Z678⟩,⟨Z1871,(R Z6556 u98 98),Z1871,Z1871⟩,⟨Z3004,(R (R Z7756 u98 98) u116 116),Z3004,Z3004⟩,(R (R Z4552 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4917,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z969 u81 81) u87 87),Z5831,(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6889,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5141 u32 32) u96 96) u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1283 u81 81),Z6088,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7109 u99 99),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3553⟩,⟨⟨Z512,(R (R Z5369 u32 32) u96 96),Z512,Z512⟩,⟨Z1435,(R Z6410 u98 98),Z1435,Z1435⟩,⟨(R u118 (R (R Z2805 u102 102) u114 114) 118),Z7485,(R u118 (R (R Z2805 u102 102) u114 114) 118),(R u118 (R (R Z2805 u102 102) u114 114) 118)⟩,Z3823⟩,⟨⟨Z712,(R (R Z5657 u32 32) u96 96),Z712,Z712⟩,⟨Z1931,Z6616,Z1931,Z1931⟩,(R u127 Z3057 127),(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4974,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1038,Z5922,Z1038,Z1038⟩,⟨Z2341,Z6942,Z2341,Z2341⟩,(R u127 Z3295 127)⟩,⟨⟨Z354,(R Z5176 u106 106),Z354,Z354⟩,⟨Z1311,(R Z6134 u99 99),Z1311,Z1311⟩,⟨(R u113 Z2531 113),(R Z7144 u99 99),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3633⟩,⟨⟨Z565,(R (R (R Z5432 u32 32) u87 87) u96 96),Z565,Z565⟩,⟨(R Z1496 u94 94),(R Z6452 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u118 (R u104 Z2899 104) 118),(R Z7635 u94 94),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,Z3875⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5722 u32 32) u96 96) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6708 u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u108 Z3109 108),Z4813⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5022 u102 102) u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u118 Z1112 118),(R (R Z5990 u68 68) u98 98),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2359,(R Z6986 u94 94),Z2359,Z2359⟩,Z3357⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5261 u32 32) u96 96) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,Z6248,Z1363,Z1363⟩,⟨(R u113 Z2633 113),(R Z7333 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3688⟩,⟨⟨Z618,(R Z5514 u106 106),Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6496 u94 94) u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2958 113),(R Z7682 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4256 u87 87)⟩,⟨⟨(R u15 Z762 15),(R (R Z5740 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2130 u106 106),(R Z6781 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3164 127),Z4845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4893,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5803 u102 102),Z917,Z917⟩,⟨Z2204,(R (R (R Z6836 u68 68) u94 94) u116 116),Z2204,Z2204⟩,(R u63 Z3237 63)⟩,⟨⟨Z270,Z5084,Z270,Z270⟩,⟨Z1247,(R Z6058 u94 94),Z1247,Z1247⟩,⟨(R (R Z2400 u102 102) u106 106),Z7070,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3467⟩,⟨⟨Z488,(R Z5333 u106 106),Z488,Z488⟩,⟨Z1403,(R Z6312 u98 98),Z1403,Z1403⟩,⟨(R u113 Z2739 113),(R (R Z7435 u94 94) u99 99),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3761⟩,⟨⟨Z689,(R (R Z5587 u32 32) u96 96),Z689,Z689⟩,⟨Z1879,(R Z6568 u98 98),Z1879,Z1879⟩,⟨(R (R Z3016 u106 106) u114 114),(R (R Z7767 u98 98) u116 116),(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩,Z4737⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4930 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z977 24),(R Z5845 u106 106),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2300,Z6897,Z2300,Z2300⟩,(R u127 Z3261 127)⟩,⟨⟨Z300,(R (R Z5145 u32 32) u96 96),Z300,Z300⟩,⟨Z1288,Z6100,Z1288,Z1288⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7115 u116 116),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3561⟩,⟨⟨(R u15 Z519 15),(R (R Z5383 u102 102) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1442 u96 96),Z6418,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u63 Z2820 63),(R Z7582 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3843⟩,⟨⟨(R Z720 u94 94),(R (R Z5661 u32 32) u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1989,Z6628,Z1989,Z1989⟩,Z3068,(R (R Z4773 u32 32) u96 96)⟩⟩,⟨⟨⟨Z152,(R Z4984 u106 106),Z152,Z152⟩,⟨Z1058,(R Z5954 u68 68),Z1058,Z1058⟩,⟨Z2345,(R Z6960 u94 94),Z2345,Z2345⟩,Z3319⟩,⟨⟨(R u104 Z383 104),Z5188,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1317,Z6146,Z1317,Z1317⟩,⟨(R u113 Z2537 113),Z7162,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3642⟩,⟨⟨Z579,(R (R (R Z5456 u32 32) u87 87) u96 96),Z579,Z579⟩,⟨Z1506,(R Z6460 u99 99),Z1506,Z1506⟩,⟨(R u49 Z2927 49),(R Z7642 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3882⟩,⟨⟨(R u79 Z748 79),(R (R Z5726 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2084,(R (R Z6720 u68 68) u94 94),Z2084,Z2084⟩,(R Z3119 u116 116),Z4818⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5035,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1133 24),(R Z6000 u68 68),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2363,(R Z6995 u98 98),Z2363,Z2363⟩,Z3375⟩,⟨⟨(R u65 Z446 65),(R (R Z5265 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R Z6256 u98 98),Z1371,Z1371⟩,⟨Z2656,(R (R Z7343 u94 94) u98 98),Z2656,Z2656⟩,Z3710⟩,⟨⟨(R u15 Z634 15),(R (R Z5534 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6512 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2977,(R (R Z7696 u94 94) u98 98),Z2977,Z2977⟩,(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u79 Z785 79),(R (R Z5744 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2135,(R Z6789 u68 68),Z2135,Z2135⟩,Z3177,(R (R Z4854 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4900,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z951,(R Z5812 u102 102),Z951,Z951⟩,⟨(R u108 Z2218 108),(R (R Z6844 u68 68) u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3249 127)⟩,⟨⟨Z276,(R Z5106 u102 102),Z276,Z276⟩,⟨Z1262,(R Z6066 u99 99),Z1262,Z1262⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7078,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3505⟩,⟨⟨Z499,Z5346,Z499,Z499⟩,⟨Z1410,Z6334,Z1410,Z1410⟩,⟨(R u118 Z2781 118),(R Z7443 u94 94),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3765⟩,⟨⟨Z694,(R (R Z5603 u32 32) u96 96),Z694,Z694⟩,⟨Z1894,(R Z6580 u99 99),Z1894,Z1894⟩,⟨(R u63 Z3024 63),(R Z7837 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4749⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4945 u106 106),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u24 Z988 24),Z5864,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2315,Z6920,Z2315,Z2315⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z320 15),(R Z5159 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1294,Z6118,Z1294,Z1294⟩,⟨(R u49 Z2512 49),(R Z7124 u94 94),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3575⟩,⟨⟨(R u79 Z543 79),(R Z5388 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1452,Z6436,Z1452,Z1452⟩,⟨(R u127 Z2840 127),(R Z7593 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3858⟩,⟨⟨(R u15 Z726 15),Z5701,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2006 104),(R Z6664 u116 116),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3086,Z4785⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z5004 u32 32) u96 96),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1075 u81 81) u87 87),(R Z5966 u68 68),(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨Z2350,(R Z6972 u98 98),Z2350,Z2350⟩,Z3325⟩,⟨⟨(R u1 Z408 1),Z5222,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1324,(R Z6158 u116 116),Z1324,Z1324⟩,⟨(R u49 Z2549 49),Z7294,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3651⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5460 u32 32) u87 87) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1510,Z6472,Z1510,Z1510⟩,⟨(R u113 Z2940 113),(R Z7648 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4005 u32 32) u96 96)⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5732 u32 32) u96 96) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2096,(R (R Z6737 u68 68) u94 94),Z2096,Z2096⟩,(R u63 Z3138 63),(R Z4829 u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5047,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1185 24),(R (R Z6018 u68 68) u116 116),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2367,(R Z7005 u99 99),Z2367,Z2367⟩,Z3418⟩,⟨⟨Z459,(R Z5281 u102 102),Z459,Z459⟩,⟨Z1382,Z6278,Z1382,Z1382⟩,⟨(R Z2670 u36 36),(R Z7352 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3722⟩,⟨⟨(R u79 Z647 79),(R (R Z5538 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1729,(R (R Z6524 u94 94) u116 116),Z1729,Z1729⟩,⟨Z2986,(R Z7711 u94 94),Z2986,Z2986⟩,(R (R (R Z4528 u32 32) u96 96) u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5749 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2144,(R Z6817 u68 68),Z2144,Z2144⟩,Z3196,(R (R Z4858 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4873 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z904 82),(R Z5791 u102 102),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z2155,(R Z6823 u68 68),Z2155,Z2155⟩,(R u118 Z3208 118)⟩,⟨⟨Z257,(R (R Z5062 u32 32) u96 96),Z257,Z257⟩,⟨(R u24 Z1194 24),Z6032,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2378,Z7026,Z2378,Z2378⟩,Z3437⟩,⟨⟨Z478,(R Z5297 u106 106),Z478,Z478⟩,⟨Z1392,Z6292,Z1392,Z1392⟩,⟨(R u49 Z2712 49),Z7422,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3738⟩,⟨⟨(R u79 Z659 79),(R Z5553 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,(R Z6538 u98 98),Z1783,Z1783⟩,⟨Z2992,(R Z7744 u98 98),Z2992,Z2992⟩,(R (R Z4543 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4912 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z965 u81 81) u87 87),Z5824,(R (R Z965 u81 81) u87 87),(R (R Z965 u81 81) u87 87)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6873 u68 68),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u127 Z3254 127)⟩,⟨⟨Z290,Z5137,Z290,Z290⟩,⟨Z1274,Z6080,Z1274,Z1274⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7106,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3525⟩,⟨⟨(R Z509 u106 106),(R (R (R Z5366 u32 32) u96 96) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1428,Z6402,Z1428,Z1428⟩,⟨(R u118 (R Z2801 u114 114) 118),(R Z7465 u116 116),(R u118 (R Z2801 u114 114) 118),(R u118 (R Z2801 u114 114) 118)⟩,Z3794⟩,⟨⟨Z706,(R (R (R Z5654 u32 32) u96 96) u102 102),Z706,Z706⟩,⟨(R Z1922 u102 102),(R Z6600 u99 99),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3050 127),Z4755⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4968 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,Z5882,Z1023,Z1023⟩,⟨Z2329,(R Z6935 u94 94),Z2329,Z2329⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z344 79),Z5166,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1304,(R Z6128 u94 94),Z1304,Z1304⟩,⟨(R u49 Z2518 49),(R (R Z7134 u98 98) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3613⟩,⟨⟨(R u79 Z556 79),Z5414,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,Z6447,Z1471,Z1471⟩,⟨(R u24 Z2877 24),Z7629,(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3868⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5719 u32 32) u96 96) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6698,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,(R u108 Z3100 108),Z4797⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5009 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1090 24),(R Z5984 u68 68),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2355,Z6981,Z2355,Z2355⟩,Z3352⟩,⟨⟨(R u1 Z424 1),(R Z5249 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1337 u94 94),Z6242,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2598 49),(R Z7321 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3682⟩,⟨⟨(R u108 Z607 108),(R Z5502 u87 87),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6490,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2953 113),Z7666,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4148 u32 32) u96 96)⟩,⟨⟨Z758,(R (R (R Z5737 u32 32) u96 96) u106 106),Z758,Z758⟩,⟨Z2121,(R Z6764 u68 68),Z2121,Z2121⟩,(R u127 Z3154 127),(R (R Z4838 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4885 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R Z5800 u102 102) u106 106),(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨(R Z2162 u44 44),(R (R (R Z6829 u68 68) u94 94) u98 98),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u118 Z3220 118)⟩,⟨⟨Z267,Z5074,Z267,Z267⟩,⟨(R u24 Z1205 24),Z6052,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R Z2396 u102 102) u106 106),Z7056,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3460⟩,⟨⟨Z484,(R (R (R Z5316 u32 32) u87 87) u96 96),Z484,Z484⟩,⟨Z1397,(R Z6306 u94 94),Z1397,Z1397⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7430,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3758⟩,⟨⟨Z685,(R Z5567 u106 106),Z685,Z685⟩,⟨Z1873,(R (R Z6558 u98 98) u116 116),Z1873,Z1873⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z7758 u98 98),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,(R (R Z4593 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4919,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,(R Z5838 u106 106),Z970,Z970⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6890 u94 94),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z297 u102 102),(R (R Z5142 u32 32) u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1285 u81 81),(R Z6090 u116 116),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2477 u44 44),Z7110,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3557⟩,⟨⟨(R u15 Z513 15),(R (R Z5370 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1436,(R Z6412 u98 98),Z1436,Z1436⟩,⟨Z2806,(R Z7567 u94 94),Z2806,Z2806⟩,Z3829⟩,⟨⟨Z715,(R (R Z5658 u32 32) u96 96),Z715,Z715⟩,⟨Z1933,(R Z6618 u116 116),Z1933,Z1933⟩,(R u127 Z3061 127),Z4764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4975,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1044,Z5930,Z1044,Z1044⟩,⟨Z2342,(R Z6943 u116 116),Z2342,Z2342⟩,(R Z3316 u96 96)⟩,⟨⟨(R u24 Z359 24),(R Z5177 u106 106),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1312 u18 18),(R Z6136 u99 99),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u113 Z2532 113),Z7151,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3637⟩,⟨⟨Z567,(R (R (R Z5443 u32 32) u87 87) u96 96),Z567,Z567⟩,⟨(R Z1497 u94 94),(R Z6454 u98 98),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2912,(R Z7637 u94 94),Z2912,Z2912⟩,Z3878⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5723 u32 32) u96 96) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6713 u68 68),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3110,Z4814⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5024 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u118 (R u82 Z1121 82) 118),(R (R Z5992 u68 68) u98 98),(R u118 (R u82 Z1121 82) 118),(R u118 (R u82 Z1121 82) 118)⟩,⟨Z2360,(R Z6988 u94 94),Z2360,Z2360⟩,Z3359⟩,⟨⟨(R u65 Z437 65),(R (R Z5262 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,(R Z6250 u94 94),Z1364,Z1364⟩,⟨(R u113 Z2635 113),(R Z7334 u99 99),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3697⟩,⟨⟨(R u15 Z621 15),(R (R Z5521 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6498 u94 94) u99 99),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2961,Z7684,Z2961,Z2961⟩,(R (R Z4272 u32 32) u96 96)⟩,⟨⟨(R u15 Z763 15),(R (R Z5741 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2131 u106 106),(R (R Z6782 u68 68) u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3165 127),(R (R (R Z4850 u32 32) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4894,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R Z5806 u102 102),Z922,Z922⟩,⟨(R Z2210 u44 44),(R (R Z6838 u68 68) u94 94),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 Z3241 63)⟩,⟨⟨Z272,(R (R (R Z5091 u32 32) u87 87) u96 96),Z272,Z272⟩,⟨Z1254,(R Z6060 u94 94),Z1254,Z1254⟩,⟨Z2401,(R Z7071 u94 94),Z2401,Z2401⟩,Z3498⟩,⟨⟨Z491,Z5340,Z491,Z491⟩,⟨Z1404,(R Z6314 u99 99),Z1404,Z1404⟩,⟨(R u113 Z2743 113),(R Z7436 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3762⟩,⟨⟨Z690,(R (R (R Z5599 u32 32) u96 96) u102 102),Z690,Z690⟩,⟨Z1880,(R Z6570 u99 99),Z1880,Z1880⟩,⟨(R (R Z3017 u106 106) u114 114),(R Z7772 u99 99),(R (R Z3017 u106 106) u114 114),(R (R Z3017 u106 106) u114 114)⟩,Z4738⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4938,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,(R Z5850 u106 106),Z979,Z979⟩,⟨Z2303,(R Z6898 u116 116),Z2303,Z2303⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5146 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1289,Z6106,Z1289,Z1289⟩,⟨(R u108 (R u104 Z2497 104) 108),Z7117,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3566⟩,⟨⟨(R u15 Z525 15),(R Z5384 u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1443 u96 96),Z6420,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u63 Z2826 63),(R Z7584 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3847⟩,⟨⟨(R Z721 u94 94),(R (R Z5662 u32 32) u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1990,Z6658,Z1990,Z1990⟩,Z3071,Z4780⟩⟩,⟨⟨⟨Z158,(R (R Z4991 u32 32) u96 96),Z158,Z158⟩,⟨(R (R Z1070 u81 81) u87 87),(R Z5956 u68 68),(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨Z2347,Z6967,Z2347,Z2347⟩,Z3320⟩,⟨⟨(R u104 Z394 104),Z5189,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1318,Z6148,Z1318,Z1318⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z7167 u116 116),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3644⟩,⟨⟨Z582,(R (R (R (R Z5457 u32 32) u87 87) u96 96) u106 106),Z582,Z582⟩,⟨Z1507,Z6462,Z1507,Z1507⟩,⟨(R u49 Z2929 49),(R (R Z7643 u98 98) u99 99),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3883⟩,⟨⟨(R u79 Z749 79),(R (R Z5728 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2086,(R Z6723 u68 68),Z2086,Z2086⟩,Z3124,(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5037 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1135 24),(R Z6008 u68 68),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2364,(R Z6997 u98 98),Z2364,Z2364⟩,Z3380⟩,⟨⟨(R u65 Z449 65),(R (R Z5266 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,(R Z6260 u99 99),Z1376,Z1376⟩,⟨Z2665,(R (R Z7344 u94 94) u99 99),Z2665,Z2665⟩,Z3716⟩,⟨⟨Z643,(R (R (R Z5535 u32 32) u96 96) u106 106),Z643,Z643⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6518 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2978,(R (R Z7697 u94 94) u99 99),Z2978,Z2978⟩,(R (R Z4472 u32 32) u96 96)⟩,⟨⟨(R u79 Z786 79),(R (R Z5745 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2141,(R Z6806 u68 68),Z2141,Z2141⟩,Z3183,(R (R Z4855 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4901,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R Z5813 u102 102),Z952,Z952⟩,⟨(R u108 Z2219 108),(R (R Z6847 u68 68) u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3250 127)⟩,⟨⟨Z281,(R Z5108 u106 106),Z281,Z281⟩,⟨Z1264,(R Z6068 u99 99),Z1264,Z1264⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7081,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3506⟩,⟨⟨Z502,(R (R Z5352 u32 32) u96 96),Z502,Z502⟩,⟨Z1414,Z6336,Z1414,Z1414⟩,⟨(R u118 Z2783 118),(R Z7449 u98 98),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3767⟩,⟨⟨Z695,(R (R Z5604 u32 32) u96 96),Z695,Z695⟩,⟨Z1896,(R Z6586 u99 99),Z1896,Z1896⟩,⟨(R u63 Z3025 63),Z7839,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4751⟩⟩,⟨⟨⟨Z88,Z4947,Z88,Z88⟩,⟨(R u24 Z989 24),Z5865,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2318,(R Z6921 u94 94),Z2318,Z2318⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z328 79),(R Z5160 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1295,Z6120,Z1295,Z1295⟩,⟨(R u49 Z2514 49),(R (R Z7125 u94 94) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3578⟩,⟨⟨(R u79 Z544 79),(R Z5389 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1455,(R Z6438 u116 116),Z1455,Z1455⟩,⟨(R u127 Z2846 127),(R Z7596 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3860⟩,⟨⟨(R u15 Z727 15),Z5704,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2007 104),Z6670,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R Z3094 u44 44),Z4787⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z5005 u32 32) u96 96) u106 106),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1076,(R Z5970 u68 68),Z1076,Z1076⟩,⟨Z2351,Z6974,Z2351,Z2351⟩,Z3326⟩,⟨⟨(R u1 Z411 1),(R (R Z5224 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u82 Z1328 82),(R Z6160 u116 116),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2594,(R Z7296 u94 94),Z2594,Z2594⟩,Z3661⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5461 u32 32) u87 87) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1517,Z6478,Z1517,Z1517⟩,⟨(R u113 Z2943 113),(R Z7651 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4007 u32 32) u96 96)⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5733 u32 32) u96 96) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2099,(R (R Z6738 u68 68) u98 98),Z2099,Z2099⟩,(R u63 Z3140 63),(R Z4831 u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5049,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1186 24),(R (R Z6020 u68 68) u116 116),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2368,Z7012,Z2368,Z2368⟩,Z3420⟩,⟨⟨Z462,(R Z5284 u102 102),Z462,Z462⟩,⟨Z1387,Z6280,Z1387,Z1387⟩,⟨(R Z2671 u36 36),(R Z7358 u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3724⟩,⟨⟨(R u79 Z648 79),(R (R Z5539 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1730,(R Z6530 u94 94),Z1730,Z1730⟩,⟨Z2987,(R Z7719 u94 94),Z2987,Z2987⟩,(R (R Z4532 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5750 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2145,(R (R Z6818 u68 68) u94 94),Z2145,Z2145⟩,(R Z3198 u54 54),(R (R Z4869 u102 102) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4875 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z907 82),(R (R Z5796 u102 102) u106 106),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z2156,(R Z6825 u68 68),Z2156,Z2156⟩,(R u118 Z3211 118)⟩,⟨⟨Z261,(R Z5064 u102 102),Z261,Z261⟩,⟨(R u24 Z1195 24),Z6038,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2384,(R Z7031 u116 116),Z2384,Z2384⟩,Z3443⟩,⟨⟨Z480,Z5302,Z480,Z480⟩,⟨Z1393,Z6298,Z1393,Z1393⟩,⟨(R u49 Z2719 49),(R Z7423 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3741⟩,⟨⟨(R u79 Z660 79),(R Z5554 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),(R Z6540 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2995,(R (R Z7745 u98 98) u116 116),Z2995,Z2995⟩,(R (R Z4544 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4914 u106 106),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z966 u81 81) u87 87),Z5828,(R (R Z966 u81 81) u87 87),(R (R Z966 u81 81) u87 87)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6880 u68 68),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u127 Z3255 127)⟩,⟨⟨Z294,(R (R (R Z5139 u32 32) u96 96) u102 102),Z294,Z294⟩,⟨Z1277,Z6085,Z1277,Z1277⟩,⟨Z2454,(R Z7107 u94 94),Z2454,Z2454⟩,Z3536⟩,⟨⟨(R Z510 u106 106),(R (R Z5367 u32 32) u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1429,Z6404,Z1429,Z1429⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z7467,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩,Z3799⟩,⟨⟨Z708,(R (R Z5655 u32 32) u96 96),Z708,Z708⟩,⟨Z1923,Z6608,Z1923,Z1923⟩,(R u127 Z3051 127),Z4756⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4970 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,(R Z5914 u98 98),Z1025,Z1025⟩,⟨Z2330,(R Z6936 u98 98),Z2330,Z2330⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z349 u87 87),(R Z5173 u106 106),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1307,(R Z6130 u98 98),Z1307,Z1307⟩,⟨(R u49 Z2524 49),(R Z7136 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨(R u79 Z557 79),Z5417,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1494 u94 94),Z6448,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z7631 u116 116),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3873⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5720 u32 32) u96 96) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2064 104),Z6700,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3101,(R Z4799 u87 87)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5010 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u82 Z1108 82),(R (R Z5986 u68 68) u94 94),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2357,(R (R Z6982 u94 94) u98 98),Z2357,Z2357⟩,Z3353⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5259 u32 32) u96 96) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z6244,Z1341,Z1341⟩,⟨(R u49 Z2609 49),Z7328,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3684⟩,⟨⟨(R u108 Z610 108),(R (R Z5510 u32 32) u96 96),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6492,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2955 113),Z7674,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4212 u32 32) u96 96)⟩,⟨⟨(R u15 Z759 15),(R (R Z5738 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2125,(R Z6767 u68 68),Z2125,Z2125⟩,(R u127 Z3162 127),(R Z4840 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4887 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u114 114),(R (R Z5801 u102 102) u106 106),(R (R u82 (R Z914 u81 81) 82) u114 114),(R (R u82 (R Z914 u81 81) 82) u114 114)⟩,⟨Z2189,(R (R (R Z6830 u68 68) u94 94) u99 99),Z2189,Z2189⟩,(R Z3226 u94 94)⟩,⟨⟨Z268,(R (R Z5077 u32 32) u96 96),Z268,Z268⟩,⟨Z1235,Z6054,Z1235,Z1235⟩,⟨(R Z2397 u106 106),(R Z7057 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3463⟩,⟨⟨Z485,(R (R Z5320 u87 87) u106 106),Z485,Z485⟩,⟨Z1398,(R Z6308 u94 94),Z1398,Z1398⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7431 u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3759⟩,⟨⟨Z686,(R Z5568 u106 106),Z686,Z686⟩,⟨Z1874,(R (R Z6560 u98 98) u116 116),Z1874,Z1874⟩,⟨(R Z3013 u114 114),(R (R Z7763 u98 98) u116 116),(R Z3013 u114 114),(R Z3013 u114 114)⟩,Z4733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4920,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z975 24),(R Z5841 u106 106),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6891 u98 98),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z298 u102 102),(R (R Z5143 u32 32) u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1286 u81 81),(R Z6092 u116 116),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z2478 u40 40),Z7112,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3559⟩,⟨⟨(R u15 Z517 15),(R (R Z5371 u32 32) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1440,(R Z6414 u99 99),Z1440,Z1440⟩,⟨(R u63 Z2814 63),Z7574,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩,⟨⟨(R Z718 u94 94),(R (R Z5659 u32 32) u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1942,(R Z6620 u116 116),Z1942,Z1942⟩,(R u127 Z3062 127),Z4766⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4978,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1048,Z5938,Z1048,Z1048⟩,⟨Z2343,Z6945,Z2343,Z2343⟩,Z3317⟩,⟨⟨Z364,Z5183,Z364,Z364⟩,⟨(R Z1314 u18 18),Z6138,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u113 Z2534 113),Z7159,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3639⟩,⟨⟨Z573,(R Z5453 u87 87),Z573,Z573⟩,⟨Z1499,(R Z6456 u98 98),Z1499,Z1499⟩,⟨(R u49 Z2920 49),(R Z7639 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3880⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5724 u32 32) u96 96) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6716 u68 68),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u108 Z3113 108),(R (R Z4815 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5028 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1130 24),(R (R Z5994 u68 68) u99 99),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2361,(R (R Z6989 u94 94) u116 116),Z2361,Z2361⟩,Z3372⟩,⟨⟨(R u65 Z440 65),(R (R Z5263 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R Z6252 u94 94),Z1366,Z1366⟩,⟨(R (R Z2645 u99 99) u116 116),Z7339,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3703⟩,⟨⟨(R u15 Z622 15),(R Z5523 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6500 u94 94) u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2965,(R Z7686 u116 116),Z2965,Z2965⟩,(R (R (R Z4328 u32 32) u87 87) u96 96)⟩,⟨⟨(R u15 Z765 15),(R (R Z5742 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2133 u106 106),(R (R Z6783 u68 68) u98 98),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3166 127),(R (R (R Z4852 u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4897,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R Z5807 u102 102),Z940,Z940⟩,⟨(R Z2212 u44 44),(R (R Z6840 u68 68) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3247 63)⟩,⟨⟨Z273,(R (R Z5093 u87 87) u102 102),Z273,Z273⟩,⟨Z1259,(R Z6062 u98 98),Z1259,Z1259⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7072 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3500⟩,⟨⟨Z496,(R (R Z5341 u32 32) u96 96),Z496,Z496⟩,⟨Z1408,Z6320,Z1408,Z1408⟩,⟨(R u113 Z2744 113),(R Z7440 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3763⟩,⟨⟨Z691,(R (R (R Z5601 u32 32) u96 96) u106 106),Z691,Z691⟩,⟨Z1885,(R Z6572 u99 99),Z1885,Z1885⟩,⟨Z3018,Z7807,Z3018,Z3018⟩,(R (R Z4740 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4941 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R Z5852 u106 106),Z980,Z980⟩,⟨Z2312,Z6900,Z2312,Z2312⟩,Z3264⟩,⟨⟨(R u15 Z315 15),(R (R Z5147 u32 32) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1291,Z6110,Z1291,Z1291⟩,⟨(R u49 Z2509 49),(R (R Z7118 u94 94) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3569⟩,⟨⟨(R u15 Z531 15),(R Z5385 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1445 u96 96),Z6426,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u127 Z2834 127),(R (R Z7585 u94 94) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3848⟩,⟨⟨(R Z722 u94 94),(R Z5678 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z2001 u40 40),Z6660,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3073,Z4783⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4995 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1071 u81 81) u87 87),(R Z5958 u68 68),(R (R Z1071 u81 81) u87 87),(R (R Z1071 u81 81) u87 87)⟩,⟨Z2348,Z6970,Z2348,Z2348⟩,Z3323⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z5197 u32 32) u96 96),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u82 Z1322 82),Z6154,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u49 Z2543 49),Z7169,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3647⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5458 u32 32) u87 87) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1508,Z6464,Z1508,Z1508⟩,⟨(R u49 Z2930 49),(R Z7644 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3885⟩,⟨⟨(R u79 Z750 79),(R (R Z5730 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2087,(R Z6727 u68 68),Z2087,Z2087⟩,(R u63 Z3127 63),Z4821⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5038 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1155,(R Z6014 u68 68),Z1155,Z1155⟩,⟨Z2365,(R (R Z6998 u98 98) u116 116),Z2365,Z2365⟩,Z3405⟩,⟨⟨(R u65 Z452 65),(R (R Z5267 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1377,Z6264,Z1377,Z1377⟩,⟨(R Z2668 u36 36),(R Z7349 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3718⟩,⟨⟨(R u79 Z645 79),(R (R Z5536 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6520 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2981,(R (R (R Z7702 u94 94) u99 99) u116 116),Z2981,Z2981⟩,(R (R (R Z4520 u32 32) u96 96) u102 102)⟩,⟨⟨(R u79 Z788 79),(R (R Z5747 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2142,(R (R Z6807 u68 68) u94 94),Z2142,Z2142⟩,Z3184,(R (R Z4856 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4905,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z953,(R Z5816 u102 102),Z953,Z953⟩,⟨(R u108 Z2225 108),(R (R Z6852 u68 68) u99 99),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3251 127)⟩,⟨⟨Z284,Z5111,Z284,Z284⟩,⟨Z1265,Z6070,Z1265,Z1265⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7095,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3517⟩,⟨⟨Z506,Z5358,Z506,Z506⟩,⟨Z1422,(R Z6338 u116 116),Z1422,Z1422⟩,⟨(R u118 Z2788 118),(R (R Z7450 u98 98) u116 116),(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3773⟩,⟨⟨Z697,(R (R Z5605 u32 32) u96 96),Z697,Z697⟩,⟨(R Z1918 u102 102),(R Z6588 u99 99),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z3037 63),(R Z7841 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4752⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4948,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z990,Z5868,Z990,Z990⟩,⟨Z2319,Z6928,Z2319,Z2319⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z331 79),(R Z5161 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1298,Z6122,Z1298,Z1298⟩,⟨(R u49 Z2515 49),(R Z7127 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3579⟩,⟨⟨(R u79 Z550 79),Z5393,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1456,(R Z6440 u116 116),Z1456,Z1456⟩,⟨(R u127 Z2849 127),(R Z7604 u99 99),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3861⟩,⟨⟨(R u15 Z728 15),Z5707,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2029 u99 99),Z6672,(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R Z3095 u44 44),(R (R Z4788 u32 32) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z5006 u32 32) u96 96),Z194,Z194⟩,⟨(R u24 Z1078 24),(R Z5978 u68 68),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2352,Z6976,Z2352,Z2352⟩,Z3327⟩,⟨⟨(R u1 Z414 1),(R (R Z5236 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u82 Z1329 82),Z6166,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u49 Z2595 49),(R Z7297 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3666⟩,⟨⟨(R u108 Z595 108),(R (R (R Z5462 u32 32) u87 87) u96 96),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1518,Z6480,Z1518,Z1518⟩,⟨(R u113 Z2946 113),(R Z7656 u99 99),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4008 u32 32) u96 96)⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5734 u32 32) u96 96) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2104,(R Z6742 u68 68),Z2104,Z2104⟩,(R u127 Z3151 127),Z4834⟩⟩,⟨⟨⟨Z244,Z5050,Z244,Z244⟩,⟨(R u24 Z1188 24),(R Z6026 u68 68),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2369,(R Z7013 u116 116),Z2369,Z2369⟩,Z3432⟩,⟨⟨Z471,(R Z5285 u106 106),Z471,Z471⟩,⟨Z1388,(R Z6282 u116 116),Z1388,Z1388⟩,⟨(R Z2672 u36 36),Z7394,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3733⟩,⟨⟨(R u79 Z656 79),(R (R Z5540 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1735 u36 36),(R Z6532 u94 94),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2989,(R (R Z7727 u94 94) u116 116),Z2989,Z2989⟩,(R (R Z4536 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5751 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2146,(R (R Z6819 u68 68) u98 98),Z2146,Z2146⟩,Z3200,(R Z4870 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 (R Z911 u81 81) 82),(R (R Z5797 u102 102) u106 106),(R u82 (R Z911 u81 81) 82),(R u82 (R Z911 u81 81) 82)⟩,⟨(R Z2158 u44 44),(R (R Z6826 u68 68) u116 116),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u118 Z3214 118)⟩,⟨⟨Z262,(R Z5066 u106 106),Z262,Z262⟩,⟨(R u24 Z1198 24),Z6042,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2390,Z7033,Z2390,Z2390⟩,Z3452⟩,⟨⟨Z481,Z5309,Z481,Z481⟩,⟨Z1394,Z6302,Z1394,Z1394⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7424 u98 98),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3746⟩,⟨⟨Z671,(R Z5555 u102 102),Z671,Z671⟩,⟨(R Z1789 u36 36),(R Z6548 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2998,(R Z7755 u98 98),Z2998,Z2998⟩,(R (R Z4548 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,Z4916,Z35,Z35⟩,⟨(R Z967 u81 81),Z5830,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6886,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z295 u102 102),(R (R Z5140 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1282 u81 81),Z6086,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7108 u98 98),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3547⟩,⟨⟨(R Z511 u106 106),(R (R Z5368 u32 32) u96 96),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1434,(R Z6408 u94 94),Z1434,Z1434⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),(R Z7483 u116 116),(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩,Z3800⟩,⟨⟨Z710,(R (R (R Z5656 u32 32) u96 96) u106 106),Z710,Z710⟩,⟨Z1929,Z6614,Z1929,Z1929⟩,(R u127 Z3056 127),(R (R Z4757 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4972 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1037,(R Z5918 u99 99),Z1037,Z1037⟩,⟨Z2338,(R Z6937 u99 99),Z2338,Z2338⟩,(R u127 Z3293 127)⟩,⟨⟨Z353,(R Z5174 u106 106),Z353,Z353⟩,⟨(R Z1309 u18 18),(R Z6132 u98 98),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u113 Z2530 113),(R Z7141 u99 99),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3632⟩,⟨⟨Z562,(R (R (R Z5420 u32 32) u87 87) u96 96),Z562,Z562⟩,⟨(R Z1495 u94 94),(R Z6450 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u118 (R u104 Z2888 104) 118),(R (R Z7633 u94 94) u98 98),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,Z3874⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5721 u32 32) u96 96) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6706 u116 116),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u108 Z3107 108),(R (R (R Z4802 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5011 u32 32) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u118 (R u82 Z1109 82) 118),(R (R Z5988 u68 68) u94 94),(R u118 (R u82 Z1109 82) 118),(R u118 (R u82 Z1109 82) 118)⟩,⟨Z2358,(R Z6984 u94 94),Z2358,Z2358⟩,Z3355⟩,⟨⟨Z429,(R (R Z5260 u32 32) u96 96),Z429,Z429⟩,⟨Z1356,Z6246,Z1356,Z1356⟩,⟨(R u49 Z2610 49),Z7331,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3686⟩,⟨⟨(R Z612 u68 68),(R Z5512 u102 102),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6494 u94 94) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2956 113),Z7677,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4225 u106 106)⟩,⟨⟨(R u15 Z760 15),(R (R Z5739 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2128,(R (R Z6768 u68 68) u94 94),Z2128,Z2128⟩,(R u127 Z3163 127),(R Z4842 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4888 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u114 114),(R Z5802 u102 102),(R (R u82 (R Z915 u81 81) 82) u114 114),(R (R u82 (R Z915 u81 81) 82) u114 114)⟩,⟨Z2203,(R (R Z6835 u68 68) u94 94),Z2203,Z2203⟩,(R u63 Z3233 63)⟩,⟨⟨Z269,(R Z5081 u106 106),Z269,Z269⟩,⟨Z1236,Z6056,Z1236,Z1236⟩,⟨(R Z2398 u102 102),Z7064,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3465⟩,⟨⟨Z486,(R (R Z5329 u32 32) u96 96),Z486,Z486⟩,⟨Z1402,(R Z6310 u98 98),Z1402,Z1402⟩,⟨(R u113 Z2738 113),(R (R Z7434 u94 94) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3760⟩,⟨⟨Z688,Z5577,Z688,Z688⟩,⟨Z1875,(R Z6566 u98 98),Z1875,Z1875⟩,⟨(R (R Z3015 u106 106) u114 114),(R Z7765 u98 98),(R (R Z3015 u106 106) u114 114),(R (R Z3015 u106 106) u114 114)⟩,Z4735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4926 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z976 24),(R Z5843 u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z299 u102 102),(R (R Z5144 u32 32) u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1287 u81 81),Z6098,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7114,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3560⟩,⟨⟨(R u15 Z518 15),(R (R Z5372 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1441 u96 96),(R Z6416 u99 99),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u63 Z2815 63),Z7577,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3842⟩,⟨⟨Z719,(R (R Z5660 u32 32) u96 96),Z719,Z719⟩,⟨Z1977,Z6626,Z1977,Z1977⟩,(R u127 Z3063 127),Z4772⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R (R Z4980 u32 32) u96 96),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1057,(R Z5942 u116 116),Z1057,Z1057⟩,⟨Z2344,Z6959,Z2344,Z2344⟩,Z3318⟩,⟨⟨(R u24 Z365 24),Z5186,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u82 Z1316 82),Z6140,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u113 Z2535 113),(R Z7160 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3641⟩,⟨⟨Z576,(R (R (R (R Z5455 u32 32) u87 87) u96 96) u102 102),Z576,Z576⟩,⟨Z1505,(R Z6458 u99 99),Z1505,Z1505⟩,⟨(R u49 Z2921 49),(R (R Z7640 u94 94) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3881⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5725 u32 32) u96 96) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2083,(R Z6719 u68 68),Z2083,Z2083⟩,(R u108 Z3116 108),(R Z4817 u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5029 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1132 24),(R (R Z5996 u68 68) u99 99),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2362,(R Z6991 u94 94),Z2362,Z2362⟩,Z3373⟩,⟨⟨(R u65 Z441 65),(R (R Z5264 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R Z6254 u98 98),Z1369,Z1369⟩,⟨Z2654,(R Z7340 u116 116),Z2654,Z2654⟩,Z3704⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5533 u32 32) u96 96) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6504 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2968,(R (R Z7693 u94 94) u98 98),Z2968,Z2968⟩,(R (R Z4380 u32 32) u96 96)⟩,⟨⟨(R u15 Z767 15),(R (R Z5743 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2134 u106 106),(R Z6785 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3175,(R (R Z4853 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4899,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R Z5810 u102 102),Z941,Z941⟩,⟨(R Z2214 u44 44),(R (R Z6842 u68 68) u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3248 127)⟩,⟨⟨Z275,(R (R Z5104 u32 32) u96 96),Z275,Z275⟩,⟨Z1260,(R Z6064 u98 98),Z1260,Z1260⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7074,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3501⟩,⟨⟨Z497,(R Z5343 u102 102),Z497,Z497⟩,⟨Z1409,Z6326,Z1409,Z1409⟩,⟨(R u113 Z2745 113),(R (R Z7441 u94 94) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3764⟩,⟨⟨Z693,(R (R Z5602 u32 32) u96 96),Z693,Z693⟩,⟨Z1891,(R Z6578 u99 99),Z1891,Z1891⟩,⟨(R u63 Z3023 63),(R Z7812 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4742 u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4943 u102 102),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z987 24),Z5853,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2313,Z6917,Z2313,Z2313⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z318 15),(R (R Z5158 u102 102) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1292,Z6112,Z1292,Z1292⟩,⟨(R u49 Z2510 49),(R (R Z7119 u94 94) u99 99),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3572⟩,⟨⟨(R u79 Z539 79),(R Z5386 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1446 u96 96),Z6428,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u127 Z2837 127),(R Z7587 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3854⟩,⟨⟨(R Z723 u94 94),Z5700,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z2002 u40 40),(R Z6662 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3082,(R Z4784 u87 87)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z5003 u32 32) u96 96) u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1072 u81 81) u87 87),(R Z5960 u68 68),(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,⟨Z2349,(R Z6971 u94 94),Z2349,Z2349⟩,Z3324⟩,⟨⟨Z406,(R (R (R Z5211 u32 32) u87 87) u96 96),Z406,Z406⟩,⟨(R u82 Z1323 82),Z6156,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u49 Z2544 49),(R Z7171 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3649⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5459 u32 32) u87 87) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1509,Z6470,Z1509,Z1509⟩,⟨(R u49 Z2932 49),(R Z7646 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3886⟩,⟨⟨(R u79 Z751 79),(R (R Z5731 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2095,(R Z6736 u68 68),Z2095,Z2095⟩,(R u63 Z3128 63),(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5041 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1183 24),(R Z6016 u68 68),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2366,(R Z7000 u98 98),Z2366,Z2366⟩,Z3417⟩,⟨⟨Z455,(R (R Z5278 u102 102) u106 106),Z455,Z455⟩,⟨Z1381,Z6272,Z1381,Z1381⟩,⟨Z2669,(R (R Z7350 u94 94) u116 116),Z2669,Z2669⟩,Z3719⟩,⟨⟨(R u79 Z646 79),(R (R Z5537 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6522 u94 94) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2984,(R Z7708 u94 94),Z2984,Z2984⟩,(R (R Z4524 u32 32) u96 96)⟩,⟨⟨(R u79 Z789 79),(R (R Z5748 u32 32) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2143,(R Z6814 u68 68),Z2143,Z2143⟩,Z3189,(R (R Z4857 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4909,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z963,(R Z5817 u106 106),Z963,Z963⟩,⟨(R Z2241 u99 99),(R Z6859 u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u127 Z3252 127)⟩,⟨⟨Z285,(R (R Z5116 u32 32) u96 96),Z285,Z285⟩,⟨Z1268,Z6072,Z1268,Z1268⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7096 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3519⟩,⟨⟨(R Z507 u106 106),(R (R (R Z5364 u32 32) u96 96) u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1423,Z6346,Z1423,Z1423⟩,⟨(R u118 Z2794 118),(R Z7452 u98 98),(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3774⟩,⟨⟨Z702,(R (R Z5606 u32 32) u96 96),Z702,Z702⟩,⟨(R Z1919 u102 102),(R (R Z6590 u99 99) u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3045 127),(R Z7850 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4753 u87 87)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4955 u32 32) u87 87) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u82 Z998 82),Z5871,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2326,Z6933,Z2326,Z2326⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z335 79),(R Z5163 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1300,Z6124,Z1300,Z1300⟩,⟨(R u49 Z2516 49),(R Z7131 u98 98),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3589⟩,⟨⟨(R u79 Z551 79),(R Z5399 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1466,Z6445,Z1466,Z1466⟩,⟨(R Z2855 u87 87),Z7611,(R Z2855 u87 87),(R Z2855 u87 87)⟩,Z3863⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5717 u32 32) u96 96) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6690 u116 116),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R Z3096 u44 44),(R Z4792 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5007 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1079 24),(R Z5980 u68 68),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2353,Z6978,Z2353,Z2353⟩,Z3328⟩,⟨⟨(R u1 Z415 1),Z5246,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1330,Z6168,Z1330,Z1330⟩,⟨(R u49 Z2596 49),Z7303,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3668⟩,⟨⟨(R u108 Z601 108),(R (R (R Z5463 u32 32) u87 87) u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1519,(R Z6482 u116 116),Z1519,Z1519⟩,⟨(R u113 Z2947 113),(R (R Z7657 u99 99) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4080 u32 32) u96 96)⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5735 u32 32) u96 96) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2107,(R Z6744 u68 68),Z2107,Z2107⟩,(R u127 Z3152 127),Z4836⟩⟩,⟨⟨⟨Z247,Z5053,Z247,Z247⟩,⟨(R u24 Z1189 24),(R Z6028 u68 68),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2373,Z7015,Z2373,Z2373⟩,Z3433⟩,⟨⟨Z472,(R Z5292 u106 106),Z472,Z472⟩,⟨Z1389,(R Z6284 u116 116),Z1389,Z1389⟩,⟨(R Z2673 u36 36),(R Z7412 u94 94),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3735⟩,⟨⟨(R u79 Z657 79),(R (R Z5541 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1736 u36 36),(R (R Z6534 u98 98) u99 99),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2990,(R Z7729 u94 94),Z2990,Z2990⟩,(R (R Z4540 u32 32) u96 96)⟩,⟨⟨(R u82 Z901 82),(R (R Z5752 u32 32) u96 96),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z2153,(R (R Z6820 u68 68) u99 99),Z2153,Z2153⟩,(R Z3201 u54 54),(R Z4871 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24423 ok24423)
