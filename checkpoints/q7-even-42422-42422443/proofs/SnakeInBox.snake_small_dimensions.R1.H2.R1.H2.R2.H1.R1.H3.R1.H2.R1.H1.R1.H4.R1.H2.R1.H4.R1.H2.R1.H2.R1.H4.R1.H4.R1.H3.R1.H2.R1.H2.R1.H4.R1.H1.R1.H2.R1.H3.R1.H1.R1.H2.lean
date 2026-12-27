import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s24817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987276527599660) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 131955757547606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102158438020455122562727954) (lf 129752305074196) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2072701)) (node (node (lf 11476787339) (lf 9150449830861283524624) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964941) (lf 1004418175557320724) (lf 59926403964941) (lf 59926403964941)) (node (lf 778331) (lf 990885382684540970) (lf 778331) (lf 778331)) (lf 3326211)) (node (node (lf 10403094675) (lf 94568469331996) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 129757338239032) (lf 100617327796375) (lf 100617327796375)) (lf 7181262891) (lf 3375425)) (node (node (lf 8043618171440365453450) (lf 105564793733166) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 1062924286098341896) (lf 581699) (lf 581699)) (lf 7718199347) (lf 3449251))) (node (node (node (lf 872488965) (lf 12885426211) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447522) (lf 14966390792) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7852499029) (lf 111061680865316) (lf 7852499029) (lf 7852499029)) (lf 16980549869)) (node (node (lf 9731940491) (lf 6715371531134182948888) (lf 9731940491) (lf 9731940491)) (node (lf 25841409253391) (lf 990882084351082532) (lf 25841409253391) (lf 25841409253391)) (node (lf 1892515) (lf 15838576696) (lf 1892515) (lf 1892515)) (lf 3178773)) (node (node (lf 10268876947) (lf 6863008542915004121128) (lf 10268876947) (lf 10268876947)) (node (lf 66524279021593) (lf 1004423676739420234) (lf 66524279021593) (lf 66524279021593)) (lf 139104396091627) (lf 3342667)) (node (node (lf 270351) (lf 117659958689846) (lf 270351) (lf 270351)) (node (lf 1630345) (lf 7453223273088327909388) (lf 1630345) (lf 1630345)) (lf 13724936101522781798484) (lf 119857706909763))) (node (node (node (lf 11208351879) (lf 6198790635077291409424) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378424328) (lf 1098983321566609416) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1108007568553951382) (lf 8560280132286187012132) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105535)) (node (node (lf 13892722831) (lf 7084369463003828371480) (lf 13892722831) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 1062954526829281322) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16040927463) (lf 127558113624156) (lf 16040927463) (lf 16040927463)) (lf 3227941)) (node (node (lf 12282159239) (lf 9298023796645367906344) (lf 12282159239) (lf 12282159239)) (node (lf 12953542813) (lf 1099000918718709842) (lf 12953542813) (lf 12953542813)) (lf 7449731119) (lf 3277149)) (node (node (lf 1564823) (lf 963875879145603136) (lf 1564823) (lf 1564823)) (node (lf 129206509461643) (lf 120955675049996) (lf 129206509461643) (lf 129206509461643)) (lf 16577781975) (lf 774708756306296856))) (node (node (node (lf 9731907719) (lf 7084306408210998558736) (lf 9731907719) (lf 9731907719)) (node (lf 90068884532267569981440010) (lf 945832893937762316) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8191345281055680184474) (lf 1044926379994841126) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658034753)) (node (node (lf 79724190736521) (lf 10201235480) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443138197) (lf 15570821224) (lf 16443138197) (lf 16443138197)) (node (lf 13282196226605860044840) (lf 990907372917112888) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506479)) (node (node (lf 87971199107208) (lf 7084369473998944649260) (lf 87971199107208) (lf 87971199107208)) (node (lf 1135012671697289372) (lf 8117306057544056471560) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 13577380161132323242064) (lf 3195245)) (node (node (lf 12953329817) (lf 119860592590926) (lf 12953329817) (lf 12953329817)) (node (lf 100949364644899552838074382) (lf 7305649324896429572116) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140754200461544) (lf 819747502097350696)))) (node (node (node (node (lf 548869) (lf 864791194952532022) (lf 548869) (lf 548869)) (node (lf 94569275629730) (lf 136354072559706) (lf 94569275629730) (lf 94569275629730)) (node (lf 133605361344659) (lf 1044916484390191124) (lf 133605361344659) (lf 133605361344659)) (lf 14020102025499227619420)) (node (node (lf 13624500363) (lf 1116971880478834704) (lf 13624500363) (lf 13624500363)) (node (lf 1351139264859291660) (lf 1062972117538930708) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1827031) (lf 108863597101106) (lf 1827031) (lf 1827031)) (lf 3260681)) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161174) (lf 108864469598278) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15906726059) (lf 3506497)) (node (node (lf 10478164982626875818004) (lf 117659421818926) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12027736550504854511682) (lf 9003001974662858768392) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16443662515) (lf 3391869))) (node (node (node (lf 2483134469) (lf 981897979403911246) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 909832137216704520) (lf 1384489) (lf 1384489)) (node (lf 1761367) (lf 127554355527716) (lf 1761367) (lf 1761367)) (lf 1056891)) (node (node (lf 11611021453) (lf 7895963151853741735960) (lf 11611021453) (lf 11611021453)) (node (lf 11142328850567594819598) (lf 14966636582) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133056612319394) (lf 129755660517446) (lf 133056612319394) (lf 133056612319394)) (lf 3375385)) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 1099000918181838922) (lf 32439015923739) (lf 32439015923739)) (lf 139104127639725) (lf 3244369)) (node (node (lf 516111) (lf 9150666024534118629430) (lf 516111) (lf 516111)) (node (lf 1663051) (lf 8707601870102859120652) (lf 1663051) (lf 1663051)) (lf 16980549875) (lf 756694357259911184))) (node (node (node (lf 1122313) (lf 7084234350616960499728) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 765688908842614796) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839167513) (lf 6567806593440074252326) (lf 5839167513) (lf 5839167513)) (lf 2056383)) (node (node (lf 13892706439) (lf 7084387477402337886232) (lf 13892706439) (lf 13892706439)) (node (lf 16308953267) (lf 1826872) (lf 16308953267) (lf 16308953267)) (node (lf 16040911047) (lf 134155988795496) (lf 16040911047) (lf 16040911047)) (lf 3162407)) (node (node (lf 31337759285257) (lf 9150512894450206359592) (lf 31337759285257) (lf 31337759285257)) (node (lf 2072763) (lf 1062977068226936936) (lf 2072763) (lf 2072763)) (lf 16175194287) (lf 3162467)) (node (node (lf 8191210140627507527822) (lf 9150548936441364922432) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1941707) (lf 891789696731381772) (lf 1941707) (lf 1941707)) (lf 2039929) (lf 756694358065217564))) (node (node (node (lf 10268844169) (lf 9150341744470226436112) (lf 10268844169) (lf 10268844169)) (node (lf 129204227498123) (lf 1044912086343999500) (lf 129204227498123) (lf 129204227498123)) (node (lf 1810525) (lf 108863060230186) (lf 1810525) (lf 1810525)) (lf 17249018097)) (node (node (lf 79724123619464) (lf 117657945423896) (lf 79724123619464) (lf 79724123619464)) (node (lf 16443023509) (lf 15839518828) (lf 16443023509) (lf 16443023509)) (node (lf 16712016103) (lf 1062970465587003448) (lf 16712016103) (lf 16712016103)) (lf 3277107)) (node (node (lf 6107144219) (lf 8855301941074556616748) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 93467615510536) (lf 516143) (lf 516143)) (lf 141303419347177) (lf 3375473)) (node (node (lf 303139) (lf 9150666037728258162766) (lf 303139) (lf 303139)) (node (lf 999912930287337614) (lf 8117306064141126238228) (lf 999912930287337614) (lf 999912930287337614)) (lf 8255332443) (lf 981877088682983464)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864793393975787578) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 138555109113976) (lf 100617059377319) (lf 100617059377319)) (node (lf 133055538421906) (lf 91270471270436) (lf 133055538421906) (lf 133055538421906)) (lf 139105067245805)) (node (node (lf 15944059559941) (lf 136349106503696) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125925) (lf 14966620196) (lf 130303739125925) (lf 130303739125925)) (node (lf 827459) (lf 129754318340146) (lf 827459) (lf 827459)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 1004423676470984774) (lf 35737953558553) (lf 35737953558553)) (lf 9224444023324234301610) (lf 3211591)) (node (node (lf 88521223348365) (lf 864791189650931766) (lf 88521223348365) (lf 88521223348365)) (node (lf 14430101703) (lf 7453151215494289850380) (lf 14430101703) (lf 14430101703)) (lf 16846315699) (lf 3359103))) (node (node (node (lf 1543577607) (lf 1335380) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174537) (lf 945860934235734024) (lf 31338833174537) (lf 31338833174537)) (node (lf 65426781003847) (lf 909817289648832548) (lf 65426781003847) (lf 65426781003847)) (lf 1007727)) (node (node (lf 3154255887) (lf 9297915701458217795608) (lf 3154255887) (lf 3154255887)) (node (lf 855780147877691534) (lf 1062972118746890278) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852630117) (lf 129755928952906) (lf 7852630117) (lf 7852630117)) (lf 3490077)) (node (node (lf 5838675991) (lf 7084387486198430908456) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751532957843482) (lf 122610311200848) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16175177901) (lf 3162451)) (node (node (lf 1319055) (lf 12482936890) (lf 1319055) (lf 1319055)) (node (lf 12175328519691862294538) (lf 6567806579146423091212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8121147479) (lf 864780748316999696))) (node (node (node (lf 79790579942186610048679940) (lf 9150269686876188377104) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127554691580040) (lf 891817738975625228) (lf 127554691580040) (lf 127554691580040)) (node (lf 189124053729304) (lf 108862791794726) (lf 189124053729304) (lf 189124053729304)) (lf 1958111)) (node (node (lf 9346855575561) (lf 7896071238244798824472) (lf 9346855575561) (lf 9346855575561)) (node (lf 133602945163411) (lf 14966931530) (lf 133602945163411) (lf 133602945163411)) (node (lf 15503777959) (lf 1062958370958917688) (lf 15503777959) (lf 15503777959)) (lf 3309867)) (node (node (lf 3825410057) (lf 8855401018067335692328) (lf 3825410057) (lf 3825410057)) (node (lf 1581213) (lf 6051162634893771505672) (lf 1581213) (lf 1581213)) (lf 16040911023) (lf 3342691)) (node (node (lf 4362346525) (lf 138551351017536) (lf 4362346525) (lf 4362346525)) (node (lf 1810573) (lf 1044912086343680012) (lf 1810573) (lf 1810573)) (lf 8121032761) (lf 864780749122306076))) (node (node (node (lf 1138699) (lf 94567664025616) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 12819005460) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 68725718556701) (lf 127554758180906) (lf 68725718556701) (lf 68725718556701)) (lf 3162371)) (node (node (lf 1204243) (lf 136349643374616) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 105015306485810) (lf 31339772796951) (lf 31339772796951)) (node (lf 136905372803241) (lf 9003002010946742485066) (lf 136905372803241) (lf 136905372803241)) (lf 3424567)) (node (node (lf 10537361555) (lf 117659287601196) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 111059801817096) (lf 1564847) (lf 1564847)) (lf 140753663541484) (lf 3506545)) (node (node (lf 1351843) (lf 1117010363385823316) (lf 1351843) (lf 1351843)) (node (lf 62127843434513) (lf 8117333085738890510356) (lf 62127843434513) (lf 62127843434513)) (lf 16980599019) (lf 819749701120606252)))) (node (node (node (node (lf 1204363) (lf 1116994973108994106) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 666607518017028104) (lf 127005875314855) (lf 127005875314855)) (node (lf 5704933397) (lf 765702100364902436) (lf 5704933397) (lf 5704933397)) (lf 141304224719085)) (node (node (lf 9887580933094851559428) (lf 7084252369413516525592) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15906218149) (lf 909817291058266148) (lf 15906218149) (lf 15906218149)) (node (lf 942187) (lf 655416) (lf 942187) (lf 942187)) (lf 3408145)) (node (node (lf 10182981046451145187346) (lf 138548935098396) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524279136281) (lf 111063492853834) (lf 66524279136281) (lf 66524279136281)) (lf 68727060930605) (lf 3162443)) (node (node (lf 14832345237) (lf 9298023804341949300790) (lf 14832345237) (lf 14832345237)) (node (lf 14430036103) (lf 6272631652368769122316) (lf 14430036103) (lf 14430036103)) (lf 68727597867093) (lf 3539327))) (node (node (node (lf 9597689991) (lf 16107462768) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 1004423672310235144) (lf 57728185999397) (lf 57728185999397)) (node (lf 118211661586583) (lf 1062939679261130788) (lf 118211661586583) (lf 118211661586583)) (lf 2105595)) (node (node (lf 5301985295) (lf 9150359763266782461976) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 801734198536060970) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7047274567) (lf 15570108496) (lf 7047274567) (lf 7047274567)) (lf 3473695)) (node (node (lf 12282175639) (lf 864783493069537320) (lf 12282175639) (lf 12282175639)) (node (lf 16845856939) (lf 1004423677276291154) (lf 16845856939) (lf 16845856939)) (lf 7584211023) (lf 3211609)) (node (node (lf 1269903) (lf 9150566947541339553850) (lf 1269903) (lf 1269903)) (node (lf 15772377291) (lf 9395699724) (lf 15772377291) (lf 15772377291)) (lf 16712130775) (lf 1116982327450206224))) (node (node (node (lf 9740061028098951421958) (lf 85771570872336) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 32438747488267) (lf 1004413776973873164) (lf 32438747488267) (lf 32438747488267)) (node (lf 104576584825608357357961242) (lf 127554489745446) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067577)) (node (node (lf 10035172900632860393480) (lf 9298023787849274884120) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1466517) (lf 1826896) (lf 1466517) (lf 1466517)) (node (lf 66528037642281) (lf 1062960569982206008) (lf 66528037642281) (lf 66528037642281)) (lf 3359023)) (node (node (lf 720660063086346376) (lf 138549740404776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1417373) (lf 81372987424776) (lf 1417373) (lf 1417373)) (lf 62129856946257) (lf 3228009)) (node (node (lf 10805813401) (lf 1117005965339295822) (lf 10805813401) (lf 10805813401)) (node (lf 1695823) (lf 8117513225325939146764) (lf 1695823) (lf 1695823)) (lf 1153058410315284712) (lf 1080953531236483100))) (node (node (node (lf 9597722763) (lf 7084369458605781860368) (lf 9597722763) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 891794096455729172) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832853149) (lf 801734197529428010) (lf 14832853149) (lf 14832853149)) (lf 3260675)) (node (node (lf 5570207763) (lf 6715371533333206204444) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 1099000916571226162) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925227) (lf 9003056064037875679324) (lf 1925227) (lf 1925227)) (lf 3359035)) (node (node (lf 14698111123) (lf 136350985551916) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 129751499767816) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7986913395) (lf 3277173)) (node (node (lf 1351717) (lf 16643981396) (lf 1351717) (lf 1351717)) (node (lf 50033618231379) (lf 111060607123476) (lf 50033618231379) (lf 50033618231379)) (lf 16846250203) (lf 963864889196724268))))) (node (node (node (node (node (lf 90117) (lf 1135001675037114412) (lf 90117) (lf 90117)) (node (lf 10773348921001831055364) (lf 136353804124246) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605361377491) (lf 134150351650836) (lf 133605361377491) (lf 133605361377491)) (lf 68727732084845)) (node (node (lf 13624270987) (lf 927820693713305616) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 1004423673115541524) (lf 59926403915789) (lf 59926403915789)) (node (lf 778327) (lf 8117513241818613563434) (lf 778327) (lf 778327)) (lf 3178761)) (node (node (lf 12013707411) (lf 95667980976156) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 909835989198389318) (lf 135801968418983) (lf 135801968418983)) (lf 16040960235) (lf 3408193)) (node (node (lf 1286173) (lf 113261375242286) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 1098953083654176776) (lf 614467) (lf 614467)) (lf 16577896691) (lf 3187075))) (node (node (node (lf 1409359877) (lf 12886237248) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 860285394489851912) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241820693) (lf 11006509092) (lf 6241820693) (lf 6241820693)) (lf 16980549853)) (node (node (lf 10537246859) (lf 6862945483724127797272) (lf 10537246859) (lf 10537246859)) (node (lf 11142112669538808283150) (lf 1099000915631702052) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1990891) (lf 16375513144) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 10537312403) (lf 7084369471799921393704) (lf 10537312403) (lf 10537312403)) (node (lf 11511308765289750265880) (lf 1044946171204460618) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 16175177963) (lf 3359055)) (node (node (lf 778273) (lf 131953610063926) (lf 778273) (lf 778273)) (node (lf 15637995657) (lf 738667310071709708) (lf 15637995657) (lf 15637995657)) (lf 13724936103172250566740) (lf 1335363))) (node (node (node (lf 11208417415) (lf 6346364587667236257808) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 666609717040283660) (lf 92919941079177) (lf 92919941079177)) (node (lf 1108007568553853078) (lf 9003001990056021557284) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056439)) (node (node (lf 11745222795) (lf 100065759117336) (lf 11745222795) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 1062972119015325738) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16577798375) (lf 129757136912476) (lf 16577798375) (lf 16577798375)) (lf 3260709)) (node (node (lf 14429642887) (lf 927833887852838952) (lf 14429642887) (lf 14429642887)) (node (lf 16980123835) (lf 1044956066809110620) (lf 16980123835) (lf 16980123835)) (lf 16175194347) (lf 3342685)) (node (node (lf 1826967) (lf 12885590080) (lf 1826967) (lf 1826967)) (node (lf 129207314768011) (lf 127552744914956) (lf 129207314768011) (lf 129207314768011)) (lf 16577781943) (lf 837759151089598488))) (node (node (node (lf 92919001325703) (lf 756683907872915472) (lf 92919001325703) (lf 92919001325703)) (node (lf 102816082665643) (lf 1004418175020449804) (lf 102816082665643) (lf 102816082665643)) (node (lf 9224371956933029675162) (lf 1062940778772758566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8657969217)) (node (node (lf 88520417976457) (lf 1080947480969510936) (lf 88520417976457) (lf 88520417976457)) (node (lf 1351829) (lf 15571083368) (lf 1351829) (lf 1351829)) (node (lf 13282196226605860028456) (lf 1062964968028782648) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3162419)) (node (node (lf 87971199090824) (lf 100067101294636) (lf 87971199090824) (lf 87971199090824)) (node (lf 532543) (lf 8707601867903835865096) (lf 532543) (lf 532543)) (lf 13577380161132323209296) (lf 3244397)) (node (node (lf 12953329809) (lf 131955220676686) (lf 12953329809) (lf 12953329809)) (node (lf 113813078204559) (lf 7453223277486374420500) (lf 113813078204559) (lf 113813078204559)) (lf 2056315) (lf 837761900606865448)))) (node (node (node (node (lf 90119) (lf 981884785264377910) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 138553095848026) (lf 1368103) (lf 1368103)) (node (lf 133055538446547) (lf 1062930883168108564) (lf 133055538446547) (lf 133055538446547)) (lf 14020102025499227553884)) (node (node (lf 7453250302387237781643) (lf 1134986279256752144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1351139264859242508) (lf 1099000914557960212) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1827023) (lf 111062620389426) (lf 1827023) (lf 1827023)) (lf 3293449)) (node (node (lf 12013756563) (lf 9150449837458353291292) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220062870) (lf 122608834707526) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16040943787) (lf 3522881)) (node (node (lf 10478164982626875817996) (lf 131953073193006) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027664488512300269574) (lf 6051198665889813790732) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16577880275) (lf 3416479))) (node (node (node (lf 2483200005) (lf 13825761358) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 909801897895477256) (lf 31338833174565) (lf 31338833174565)) (node (lf 5839151175) (lf 129753378816036) (lf 5839151175) (lf 5839151175)) (lf 1056879)) (node (node (lf 11611119757) (lf 92369177608216) (lf 11611119757) (lf 11611119757)) (node (lf 96218744414351) (lf 122606687027238) (lf 96218744414351) (lf 96218744414351)) (node (lf 7315726437) (lf 134153707094086) (lf 7315726437) (lf 7315726437)) (lf 3408153)) (node (node (lf 1677910035) (lf 8855256902879259574312) (lf 1677910035) (lf 1677910035)) (node (lf 67623924949035) (lf 115461539381328) (lf 67623924949035) (lf 67623924949035)) (lf 15906726061) (lf 3260753)) (node (node (lf 86441664369572614215221262) (lf 105565599039546) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519692063694914) (lf 6272640659568023879692) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16980582645) (lf 774708755769425936))) (node (node (node (lf 13745036271623) (lf 684626313834856464) (lf 13745036271623) (lf 13745036271623)) (node (lf 92919873962120) (lf 12818939916) (lf 92919873962120) (lf 92919873962120)) (node (lf 8120885273) (lf 765703199876530214) (lf 8120885273) (lf 8120885273)) (lf 2023663)) (node (node (lf 13892968591) (lf 102264782405656) (lf 13892968591) (lf 13892968591)) (node (lf 16308986035) (lf 13289119814) (lf 16308986035) (lf 16308986035)) (node (lf 16040911015) (lf 134156257230956) (lf 16040911015) (lf 16040911015)) (lf 3309863)) (node (node (lf 1677893641) (lf 11274977320) (lf 1677893641) (lf 1677893641)) (node (lf 16980074669) (lf 1062977062656868447) (lf 16980074669) (lf 16980074669)) (lf 16040943823) (lf 3195235)) (node (node (lf 1318945) (lf 119859653066816) (lf 1318945) (lf 1318945)) (node (lf 1663117) (lf 909804095509299212) (lf 1663117) (lf 1663117)) (lf 8121131113) (lf 774708756574732316))) (node (node (node (lf 11342585993) (lf 9297915697060171284496) (lf 11342585993) (lf 11342585993)) (node (lf 102816082649227) (lf 1062972117002059788) (lf 102816082649227) (lf 102816082649227)) (node (lf 68725718605909) (lf 111062083518506) (lf 68725718605909) (lf 68725718605909)) (lf 17249018049)) (node (node (lf 87970662170764) (lf 9150548914451132366872) (lf 87970662170764) (lf 87970662170764)) (node (lf 134152365310100) (lf 16376127604) (lf 134152365310100) (lf 134152365310100)) (node (lf 136904835915945) (lf 1098999263142838328) (lf 136904835915945) (lf 136904835915945)) (lf 3309875)) (node (node (lf 3959644179) (lf 9150449846254446313516) (lf 3959644179) (lf 3959644179)) (node (lf 1581247) (lf 97865662087176) (lf 1581247) (lf 1581247)) (lf 1153054011731837160) (lf 3408241)) (node (node (lf 319523) (lf 981902372551442516) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 8560027921910960783380) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8255332411) (lf 11275624488)))) (node (node (node (node (lf 1138823) (lf 963872585778118714) (lf 1138823) (lf 1138823)) (node (lf 96218610196615) (lf 122609103093823) (lf 96218610196615) (lf 96218610196615)) (node (lf 1089990970954113170) (lf 747687703466000420) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16980599029)) (node (node (lf 24740152582149) (lf 138548129792016) (lf 24740152582149) (lf 24740152582149)) (node (lf 11611234445) (lf 860285396368900132) (lf 11611234445) (lf 11611234445)) (node (lf 827427) (lf 134152364916786) (lf 827427) (lf 827427)) (lf 3293453)) (node (node (lf 1220629) (lf 119857237147676) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 1062958376529264710) (lf 66524816023607) (lf 66524816023607)) (lf 1941613) (lf 3227975)) (node (node (lf 10805813397) (lf 105565330604086) (lf 10805813397) (lf 10805813397)) (node (lf 15503843527) (lf 666609716033650700) (lf 15503843527) (lf 15503843527)) (lf 16309182643) (lf 3383707))) (node (node (node (lf 2617319431) (lf 688195) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 945830694914506760) (lf 57728185999399) (lf 57728185999399)) (node (lf 65426781003799) (lf 90165322645540) (lf 65426781003799) (lf 65426781003799)) (lf 1007711)) (node (node (lf 5301739535) (lf 6715389545532692463640) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260774) (lf 1099000915765919782) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7315693605) (lf 134153975529546) (lf 7315693605) (lf 7315693605)) (lf 3522845)) (node (node (lf 5838921751) (lf 102265856147496) (lf 5838921751) (lf 5838921751)) (node (lf 12550824107) (lf 129755190755408) (lf 12550824107) (lf 12550824107)) (lf 16980484269) (lf 3195219)) (node (node (lf 1564833) (lf 117660227125306) (lf 1564833) (lf 1564833)) (node (lf 14698537163) (lf 765688906225369100) (lf 14698537163) (lf 14698537163)) (lf 7986667575) (lf 963859940119330832))) (node (node (node (lf 9739988966106397196292) (lf 9297843639466133225488) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127554691563656) (lf 1004411577950584844) (lf 127554691563656) (lf 127554691563656)) (node (lf 1794139) (lf 111061815083046) (lf 1794139) (lf 1794139)) (lf 1958079)) (node (node (lf 44531361898509) (lf 105563317338136) (lf 44531361898509) (lf 44531361898509)) (node (lf 133603213598867) (lf 655423) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076870068535266164902) (lf 1098987168514752568) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375405)) (node (node (lf 84626873552489231146975240) (lf 119858042454056) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2072769) (lf 76974940848136) (lf 2072769) (lf 2072769)) (lf 16040714415) (lf 3424615)) (node (node (lf 2214797329) (lf 9150666030031676768320) (lf 2214797329) (lf 2214797329)) (node (lf 1941645) (lf 1062926485121597452) (lf 1941645) (lf 1941645)) (lf 136905775554793) (lf 927831143905607708))) (node (node (node (lf 2885787659) (lf 9150359758868735950864) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695816810658) (lf 14966489108) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1567320846287716436) (lf 129753781469226) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3187075)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 122607492530226) (lf 31339772698647) (lf 31339772698647)) (node (lf 16175145129) (lf 1062970465587003472) (lf 16175145129) (lf 16175145129)) (lf 3178809)) (node (node (lf 10537361547) (lf 8855401020266358947884) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 9127460872) (lf 1581121) (lf 1581121)) (lf 140753663541480) (lf 3539313)) (node (node (lf 1368227) (lf 14630469716) (lf 1368227) (lf 1368227)) (node (lf 184725470322766) (lf 97866467393556) (lf 184725470322766) (lf 184725470322766)) (lf 16980599003) (lf 837764099630121004)))) (node (node (node (node (lf 1335435) (lf 1135009371618508858) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 860277697908342792) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045651) (lf 97867541135396) (lf 64327672045651) (lf 64327672045651)) (lf 17249050869)) (node (node (lf 9887652990688889487364) (lf 85772107743256) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15906218125) (lf 105014366961700) (lf 15906218125) (lf 15906218125)) (node (lf 106994141370981130044981282) (lf 14093533240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457297)) (node (node (lf 10182981044251920580612) (lf 94569274638376) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953443865) (lf 122609103142986) (lf 35737953443865) (lf 35737953443865)) (lf 13429788193594314408036) (lf 3195211)) (node (node (lf 14832345229) (lf 113261912113206) (lf 14832345229) (lf 14832345229)) (node (lf 127008023109831) (lf 90169349013516) (lf 127008023109831) (lf 127008023109831)) (lf 13724936103172250681444) (lf 89619861889040))) (node (node (node (lf 10134560903) (lf 16644333688) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 1044909887320743944) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804116164759) (lf 1098968476816965668) (lf 135804116164759) (lf 135804116164759)) (lf 2105591)) (node (node (lf 9731956875) (lf 7600842268271616311320) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 93464864161834) (lf 1466419) (lf 1466419)) (node (lf 7047274535) (lf 15838576720) (lf 7047274535) (lf 7047274535)) (lf 3490079)) (node (node (lf 14429659287) (lf 105564391079976) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 1044950569250971730) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7584210991) (lf 3227993)) (node (node (lf 1564827) (lf 131953878499386) (lf 1564827) (lf 1564827)) (node (lf 14698504331) (lf 108861046964236) (lf 14698504331) (lf 14698504331)) (lf 16712130743) (lf 1134996725959720976))) (node (node (node (lf 9740061028098951421956) (lf 6346436645261274316816) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 58827831894059) (lf 105012756348940) (lf 58827831894059) (lf 58827831894059)) (node (lf 104576584825608357357895706) (lf 129753513033766) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658067569)) (node (node (lf 10035389081661512728588) (lf 927825091759816728) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 2007219) (lf 14094426194) (lf 2007219) (lf 2007219)) (node (lf 13282196226605860044900) (lf 1098989367538040888) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408175)) (node (node (lf 720660063086346376) (lf 9150666016837537234984) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2072749) (lf 666607517010395144) (lf 2072749) (lf 2072749)) (lf 62129722695761) (lf 3309929)) (node (node (lf 10805813393) (lf 1135020364117213262) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 9003001976861882023948) (lf 44535523139655) (lf 44535523139655)) (lf 140754200477940) (lf 1116982328255512604))) (node (node (node (lf 10403029131) (lf 9150404794865009737744) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 909808494965243924) (lf 1417261) (lf 1417261)) (node (lf 139103053766813) (lf 990885382684344362) (lf 139103053766813) (lf 139103053766813)) (lf 3285391)) (node (node (lf 3422740499) (lf 7084306414808068325404) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 122608834625592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8255283307) (lf 3391803)) (node (node (lf 12550627467) (lf 138550008840236) (lf 12550627467) (lf 12550627467)) (node (lf 1441222253865320480) (lf 134149546344456) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 7852679251) (lf 3309941)) (node (node (lf 24741763391493) (lf 16912449620) (lf 24741763391493) (lf 24741763391493)) (node (lf 63228026216531) (lf 9932767252) (lf 63228026216531) (lf 63228026216531)) (lf 16846250171) (lf 981879287706239020))))) (node (node (node (node (node (lf 155653) (lf 11678277678) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 138552827412566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410953375891) (lf 81369229623316) (lf 120410953375891) (lf 120410953375891)) (lf 68727329366109)) (node (node (lf 11476885643) (lf 8855364976076177129488) (lf 11476885643) (lf 11476885643)) (node (lf 1351104630041640972) (lf 1044916484390510612) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 778319) (lf 9003001993354556440618) (lf 778319) (lf 778319)) (lf 3211529)) (node (node (lf 14161191059) (lf 7084369465202851627036) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 909835982755938374) (lf 855784546461073558) (lf 855784546461073558)) (lf 16846266603) (lf 3440961)) (node (node (lf 51129237020685) (lf 11677630510) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 990866690986868744) (lf 680003) (lf 680003)) (lf 16846332147) (lf 3219847))) (node (node (node (lf 2483101701) (lf 12885450816) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 105012487716872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7852433429) (lf 115459727441956) (lf 7852433429) (lf 7852433429)) (lf 16980484317)) (node (node (lf 11610988683) (lf 7084306412609045069848) (lf 11610988683) (lf 11610988683)) (node (lf 11142328850567594852390) (lf 765703202493775910) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1925283) (lf 13288210502) (lf 1925283) (lf 1925283)) (lf 3293461)) (node (node (lf 10537345173) (lf 7600878305864728363048) (lf 10537345173) (lf 10537345173)) (node (lf 11511308769138242289688) (lf 1062960575552520266) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 132507057873069) (lf 3490127)) (node (node (lf 221199) (lf 136351656640566) (lf 221199) (lf 221199)) (node (lf 1908873) (lf 7748371178268217606156) (lf 1908873) (lf 1908873)) (lf 139104933028083) (lf 734170311808974864))) (node (node (node (lf 13356032135) (lf 6420151563962208682000) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402149) (lf 1004393985764278284) (lf 128104447402149) (lf 128104447402149)) (node (lf 9076798001593970114710) (lf 9003056033251550101540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056431)) (node (node (lf 13892706443) (lf 8855256894083166552088) (lf 13892706443) (lf 13892706443)) (node (lf 12550856883) (lf 12819251250) (lf 12550856883) (lf 12550856883)) (node (lf 15638257863) (lf 134155183489116) (lf 15638257863) (lf 15638257863)) (lf 3309861)) (node (node (lf 14429905047) (lf 7896134297435675148328) (lf 14429905047) (lf 14429905047)) (node (lf 1532077) (lf 1062972122370768988) (lf 1532077) (lf 1532077)) (lf 16175194343) (lf 3318163)) (node (node (lf 1564815) (lf 1116998268757901376) (lf 1564815) (lf 1564815)) (node (lf 1053962173398212746) (lf 129751768203276) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16577650871) (lf 10939990040))) (node (node (node (lf 10268778631) (lf 7895963147455695224848) (lf 10268778631) (lf 10268778631)) (node (lf 96218878664843) (lf 990868890211549196) (lf 96218878664843) (lf 96218878664843)) (node (lf 9224371956933029609626) (lf 97867943788586) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249050873)) (node (node (lf 720655664502898824) (lf 1116976278525345816) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 2007205) (lf 15839256684) (lf 2007205) (lf 2007205)) (node (lf 136905372803303) (lf 1098993765584617528) (lf 136905372803303) (lf 136905372803303)) (lf 3195187)) (node (node (lf 1269787) (lf 9150404810258172526636) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 91268592222216) (lf 516155) (lf 516155)) (lf 13577380161132188991568) (lf 3342701)) (node (node (lf 864779649611399312) (lf 136353267253326) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 131405532684431) (lf 738671708118220820) (lf 131405532684431) (lf 131405532684431)) (lf 8389615707) (lf 864783498371137576)))) (node (node (node (node (lf 155655) (lf 12215148598) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 136355548954736) (lf 30239724216359) (lf 30239724216359)) (node (lf 119861130453138) (lf 8117513229723985657876) (lf 119861130453138) (lf 119861130453138)) (lf 14020088513050675347548)) (node (node (lf 1155085) (lf 117657408552976) (lf 1155085) (lf 1155085)) (node (lf 11611234469) (lf 1004393987374891044) (lf 11611234469) (lf 11611234469)) (node (lf 843877) (lf 11946033202) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 14161240211) (lf 113260167282716) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1004418178912763974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16846250155) (lf 3547567)) (node (node (lf 86322065875085) (lf 136351119769646) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 81373255860236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16577880243) (lf 3506557))) (node (node (node (lf 1105927) (lf 1135020366734786638) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 1004413776705437704) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839151127) (lf 134151425392676) (lf 5839151127) (lf 5839151127)) (lf 1056863)) (node (node (lf 774704907479523466) (lf 8855193843688383250456) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131403384971431) (lf 1004418176765280294) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852597349) (lf 13556645962) (lf 7852597349) (lf 7852597349)) (lf 3375389)) (node (node (lf 1677910023) (lf 9150404808059149271080) (lf 1677910023) (lf 1677910023)) (node (lf 11585104751532957909034) (lf 122609640030288) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16980517101) (lf 3293521)) (node (node (lf 1319067) (lf 9150449853951027707962) (lf 1319067) (lf 1319067)) (node (lf 12175256455500754599946) (lf 91268860657676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 138555110105330) (lf 819744752043212816))) (node (node (node (lf 13745036271621) (lf 83572547584016) (lf 13745036271621) (lf 13745036271621)) (node (lf 127554691580068) (lf 9396019212) (lf 127554691580068) (lf 127554691580068)) (node (lf 8120868889) (lf 8707628905994274553894) (lf 8120868889) (lf 8120868889)) (lf 2023647)) (node (node (lf 7600842263877932630150) (lf 9150422813661565763608) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16308920467) (lf 14966898758) (lf 16308920467) (lf 16308920467)) (node (lf 16577781959) (lf 990900775847247928) (lf 16577781959) (lf 16577781959)) (lf 3424553)) (node (node (lf 3825410069) (lf 1116985074618368040) (lf 3825410069) (lf 3825410069)) (node (lf 16980074653) (lf 1099008066416705644) (lf 16980074653) (lf 16980074653)) (lf 16040943791) (lf 3260771)) (node (node (lf 2214830105) (lf 131954281152576) (lf 2214830105) (lf 2214830105)) (node (lf 14832722061) (lf 945832893065134092) (lf 14832722061) (lf 14832722061)) (lf 66528306077753) (lf 819744752848519196))) (node (node (node (lf 11342651529) (lf 6420241635954756255760) (lf 11342651529) (lf 11342651529)) (node (lf 129204361715851) (lf 1099000914021089292) (lf 129204361715851) (lf 129204361715851)) (node (lf 51133398294557) (lf 11409162282) (lf 51133398294557) (lf 51133398294557)) (lf 17248952513)) (node (node (lf 87970662170760) (lf 119856968712216) (lf 87970662170760) (lf 87970662170760)) (node (lf 1499191) (lf 16375513183) (lf 1499191) (lf 1499191)) (node (lf 15638257833) (lf 1099008059235991608) (lf 15638257833) (lf 15638257833)) (lf 3326259)) (node (node (lf 3959644171) (lf 113261241024556) (lf 3959644171) (lf 3959644171)) (node (lf 1564859) (lf 9127264264) (lf 1564859) (lf 1564859)) (lf 1153054011731837160) (lf 3457393)) (node (node (lf 352291) (lf 14362001492) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 8707601874500905631764) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8255135803) (lf 1080956280485314600)))) (node (node (node (node (lf 1204359) (lf 981886984287633466) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 860264503768612872) (lf 127005338443943) (lf 127005338443943)) (node (lf 6241820755) (lf 8707610890496253411364) (lf 6241820755) (lf 6241820755)) (lf 16980599021)) (node (node (lf 24740957921293) (lf 6198808653873847435288) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218155) (lf 105014366765092) (lf 15906218155) (lf 15906218155)) (node (lf 876647) (lf 13288128568) (lf 876647) (lf 876647)) (lf 3326221)) (node (node (lf 46731190542357) (lf 131951865233436) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772715033) (lf 1062972120894373958) (lf 31339772715033) (lf 31339772715033)) (lf 68727060930667) (lf 3293511)) (node (node (lf 10805813389) (lf 8855301946572114755638) (lf 10805813389) (lf 10805813389)) (node (lf 13893165191) (lf 8117234002149041668108) (lf 13893165191) (lf 13893165191)) (lf 9224480056519836713138) (lf 3473791))) (node (node (node (lf 4764803079) (lf 14362632278) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 1004418174752014344) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426780905495) (lf 990882084149461028) (lf 65426780905495) (lf 65426780905495)) (lf 974959)) (node (node (lf 3154239499) (lf 7084324427007554584600) (lf 3154239499) (lf 3154239499)) (node (lf 1071961176664260750) (lf 12819185706) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852564517) (lf 14093533264) (lf 7852564517) (lf 7852564517)) (lf 3359007)) (node (node (lf 10268893331) (lf 9150422822457658785832) (lf 10268893331) (lf 10268893331)) (node (lf 12550824091) (lf 129757338239056) (lf 12550824091) (lf 12550824091)) (lf 1135039063399415980) (lf 3277139)) (node (node (lf 1826977) (lf 8855401027962940342330) (lf 1826977) (lf 1826977)) (node (lf 15772278987) (lf 8707628891700623392780) (lf 15772278987) (lf 15772278987)) (lf 16712130803) (lf 981874338628845584))) (node (node (node (lf 9740061023700435124228) (lf 6198808649475800924176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 909832137485139980) (lf 1400875) (lf 1400875)) (node (lf 51133398278219) (lf 11140726822) (lf 51133398278219) (lf 51133398278219)) (lf 9445859000902036996286)) (node (node (lf 44531361898505) (lf 8855301930079440338968) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929061901273685835922) (lf 1564752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1908841) (lf 990902974870536248) (lf 1908841) (lf 1908841)) (lf 3391789)) (node (node (lf 84122774184073) (lf 131952670539816) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953428125) (lf 9002641686692668473352) (lf 12953428125) (lf 12953428125)) (lf 8855513644349823500462) (lf 3178857)) (node (node (lf 4362346521) (lf 13825114190) (lf 4362346521) (lf 4362346521)) (node (lf 15906611341) (lf 1098955282677432332) (lf 15906611341) (lf 15906611341)) (lf 141303956283625) (lf 981874339434151964))) (node (node (node (lf 5033271307) (lf 95667175669776) (lf 5033271307) (lf 5033271307)) (node (lf 8633859947400709554314) (lf 105013293023252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1567303803656110108) (lf 134151828045866) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3195139)) (node (node (lf 1812111379) (lf 9150666008041444212760) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 1004418177570586674) (lf 30239992635415) (lf 30239992635415)) (node (lf 16712016041) (lf 1098999263142838352) (lf 16712016041) (lf 16712016041)) (lf 3211577)) (node (node (lf 14698127515) (lf 8855419034664868462636) (lf 14698127515) (lf 14698127515)) (node (lf 1441187619047669792) (lf 120955406614536) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 140753663525096) (lf 3178869)) (node (node (lf 1400995) (lf 1117012562409111636) (lf 1400995) (lf 1400995)) (node (lf 184723389923344) (lf 9932570644) (lf 184723389923344) (lf 184723389923344)) (lf 16846315739) (lf 864785697394393132)))) (node (node (node (node (lf 1335443) (lf 927847087293972544) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 860280996443275272) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995624981) (lf 11006312484) (lf 51132995624981) (lf 51132995624981)) (lf 17249050861)) (node (node (lf 9887652997285959254020) (lf 9150287705672744402968) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1062944631225090188) (lf 945860936114782244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1925351) (lf 14764703800) (lf 1925351) (lf 1925351)) (lf 3490065)) (node (node (lf 10182981046450943836164) (lf 9297933724652820332584) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023593) (lf 1004418179181199434) (lf 66524816023593) (lf 66524816023593)) (lf 13429734148749317144620) (lf 3244363)) (node (node (lf 8117288054694580748428) (lf 12214501430) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575865442438) (lf 738667308461096972) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 13724936103172250681428) (lf 92369916026920))) (node (node (node (lf 11208302727) (lf 16912769148) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 1062954524547579912) (lf 57728185999369) (lf 57728185999369)) (node (lf 1108007568553951430) (lf 990882084149657636) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105583)) (node (node (lf 9731956871) (lf 95667712540696) (lf 9731956871) (lf 9731956871)) (node (lf 32439284424723) (lf 891817740988891178) (lf 32439284424723) (lf 32439284424723)) (node (lf 6912794663) (lf 16375513168) (lf 6912794663) (lf 6912794663)) (lf 3178789)) (node (node (lf 12282159251) (lf 8855301938875533361192) (lf 12282159251) (lf 12282159251)) (node (lf 1581243) (lf 1062972121699680338) (lf 1581243) (lf 1581243)) (lf 7449960495) (lf 3277145)) (node (node (lf 1826971) (lf 113262583201856) (lf 1826971) (lf 1826971)) (node (lf 15772246155) (lf 111060070252556) (lf 15772246155) (lf 15772246155)) (lf 16577880279) (lf 734172511369134104))) (node (node (node (lf 84122371432583) (lf 6715371526736136437776) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 76972189941772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 104576584825607806998102042) (lf 134151559610406) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 8658067521)) (node (node (lf 10035389081661512728584) (lf 113259898847256) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12013838485) (lf 14966997074) (lf 12013838485) (lf 12013838485)) (node (lf 13282160193960349040680) (lf 120952453726264) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440943)) (node (node (lf 87971199107220) (lf 9298275998224501112872) (lf 87971199107220) (lf 87971199107220)) (node (lf 2072733) (lf 8707529810309797806088) (lf 2072733) (lf 2072733)) (lf 13577380161132323242088) (lf 3342697)) (node (node (lf 12953329821) (lf 117661569302606) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929465358) (lf 90169885884436) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136905708437736) (lf 1134996726765027356))) (node (node (node (lf 11476770955) (lf 102264245534736) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 105013293219860) (lf 24741897609229) (lf 24741897609229)) (node (lf 138553297944732) (lf 1062942977796014122) (lf 138553297944732) (lf 138553297944732)) (lf 3293443)) (node (node (lf 5570453523) (lf 92369446043676) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 122609103093816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315742795) (lf 3506491)) (node (node (lf 14698111115) (lf 100067235512366) (lf 14698111115) (lf 14698111115)) (node (lf 17248559265) (lf 74772159856648) (lf 17248559265) (lf 17248559265)) (lf 7852679219) (lf 3342709)) (node (node (lf 10773096719422698307588) (lf 1117024657037197396) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 102158438020456222141603906) (lf 120956211920916) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846119099) (lf 11544059948))))) (node (node (node (node (node (lf 286725) (lf 837769597188259894) (lf 286725) (lf 286725)) (node (lf 11611218085) (lf 131956025983066) (lf 11611218085) (lf 11611218085)) (node (lf 133605092909203) (lf 990873288056438804) (lf 133605092909203) (lf 133605092909203)) (lf 14020102025499227619436)) (node (node (lf 13624369291) (lf 9664364560) (lf 13624369291) (lf 13624369291)) (node (lf 1351139264859291684) (lf 1062954525352886292) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1827035) (lf 11945836594) (lf 1827035) (lf 1827035)) (lf 3227913)) (node (node (lf 12013723795) (lf 9150404801462079504412) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161190) (lf 1004413780866187334) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15906726091) (lf 3473729)) (node (node (lf 10477894764999764770828) (lf 1116988373153251374) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630279) (lf 8560280116893024223240) (lf 1630279) (lf 1630279)) (lf 16443662547) (lf 3375485))) (node (node (node (lf 1409392645) (lf 1135012670153392192) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 891817738707189768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672045589) (lf 120957285662756) (lf 64327672045589) (lf 64327672045589)) (lf 9445872513900345131228)) (node (node (lf 10537279629) (lf 7600815246673852039192) (lf 10537279629) (lf 10537279629)) (node (lf 11142328850567594852366) (lf 12819152934) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1990819) (lf 127556637229126) (lf 1990819) (lf 1990819)) (lf 3326229)) (node (node (lf 85772108734610) (lf 819747496795750440) (lf 85772108734610) (lf 85772108734610)) (node (lf 1531963) (lf 1062972121162809418) (lf 1531963) (lf 1531963)) (lf 16980484331) (lf 3211601)) (node (node (lf 778267) (lf 138550679928886) (lf 778267) (lf 778267)) (node (lf 15570878600) (lf 8560027917512914272268) (lf 15570878600) (lf 15570878600)) (lf 16712114419) (lf 734172510832263184))) (node (node (node (lf 7305658333200028598407) (lf 6862873421732043227152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 860280996711710732) (lf 128104447402121) (lf 128104447402121)) (node (lf 8120885333) (lf 93469628776486) (lf 8120885333) (lf 8120885333)) (lf 2056415)) (node (node (lf 11745222791) (lf 9150404799263056248856) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 1564728) (lf 12282388627) (lf 12282388627)) (node (lf 15638257831) (lf 129757942218856) (lf 15638257831) (lf 15638257831)) (lf 3326245)) (node (node (lf 1253401) (lf 113260972589096) (lf 1253401) (lf 1253401)) (node (lf 1532061) (lf 1099000919389798492) (lf 1532061) (lf 1532061)) (lf 16175194319) (lf 3514795)) (node (node (lf 1826959) (lf 117660629778496) (lf 1826959) (lf 1826959)) (node (lf 1810635) (lf 134149814779916) (lf 1810635) (lf 1810635)) (lf 9150697582724241866934) (lf 1134996726496591896))) (node (node (node (lf 11342520455) (lf 92368640737296) (lf 11342520455) (lf 11342520455)) (node (lf 129204361732267) (lf 1004423672578670604) (lf 129204361732267) (lf 129204361732267)) (node (lf 9224371956382669815962) (lf 11408965674) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050865)) (node (node (lf 720655664502898824) (lf 1134990677303263256) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 2007189) (lf 15838576735) (lf 2007189) (lf 2007189)) (node (lf 16175145191) (lf 1044956066809086008) (lf 16175145191) (lf 16175145191)) (lf 3227955)) (node (node (lf 3959660571) (lf 105564659515436) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 8707610875103090622472) (lf 516151) (lf 516151)) (lf 132507192107241) (lf 3285391)) (node (node (lf 1335331) (lf 138552290541646) (lf 1335331) (lf 1335331)) (node (lf 1071978770998051014) (lf 7748371182666264117268) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8389615675) (lf 963862690173468712)))) (node (node (node (node (lf 155659) (lf 1135007172595253302) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 138554572243056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133055269986450) (lf 6272640672762163413028) (lf 133055269986450) (lf 133055269986450)) (lf 14020102025498824900700)) (node (node (lf 15944059559947) (lf 119856431841296) (lf 15944059559947) (lf 15944059559947)) (node (lf 95119232770189) (lf 12819136548) (lf 95119232770189) (lf 95119232770189)) (node (lf 942181) (lf 127555295051826) (lf 942181) (lf 942181)) (lf 3178765)) (node (node (lf 14161436819) (lf 10469670940) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 990900776048754758) (lf 35737953558569) (lf 35737953558569)) (lf 15772246187) (lf 3162439)) (node (node (lf 10537361549) (lf 138550143057966) (lf 10537361549) (lf 10537361549)) (node (lf 12027736550504384708614) (lf 7305577262904345001996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846315731) (lf 3539325))) (node (node (node (lf 1006706695) (lf 688163) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241189) (lf 105012487913480) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839052823) (lf 891802890870915108) (lf 5839052823) (lf 5839052823)) (lf 1007735)) (node (node (lf 1171471) (lf 9150341748868272947224) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 1004423674323501094) (lf 131403384971407) (lf 131403384971407)) (node (lf 7047258149) (lf 127556905664586) (lf 7047258149) (lf 7047258149)) (lf 3391773)) (node (node (lf 3691192343) (lf 9297978760649094119464) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957909018) (lf 120959097602128) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 139104396091565) (lf 3342673)) (node (node (lf 1319063) (lf 113262180548666) (lf 1319063) (lf 1319063)) (node (lf 12175328513094792527882) (lf 93467883945996) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2023543) (lf 837759150552727568))) (node (node (node (lf 22541666230281) (lf 8855121781696298680336) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044928033423917192) (lf 105012756152332) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 189124053745748) (lf 11140530214) (lf 189124053745748) (lf 189124053745748)) (lf 2023615)) (node (node (lf 1187857) (lf 7600923333064909127704) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 13557555274) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577781927) (lf 1044943972181000248) (lf 16577781927) (lf 16577781927)) (lf 3162411)) (node (node (lf 3825475609) (lf 117659019165736) (lf 3825475609) (lf 3825475609)) (node (lf 1581229) (lf 5460866824533992112136) (lf 1581229) (lf 1581229)) (lf 16040911055) (lf 3309923)) (node (node (lf 2214830097) (lf 136352327729216) (lf 2214830097) (lf 2214830097)) (node (lf 1941725) (lf 990868890009927692) (lf 1941725) (lf 1941725)) (lf 8121131065) (lf 837759151358033948))) (node (node (node (lf 756688309946753158) (lf 7084324422609508073488) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 129205167022219) (lf 860277698713649172) (lf 129205167022219) (lf 129205167022219)) (node (lf 68725718605853) (lf 120957688315946) (lf 68725718605853) (lf 68725718605853)) (lf 1157563659344281792)) (node (node (lf 87970662154376) (lf 131951596797976) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339772796967) (lf 16376389748) (lf 31339772796967) (lf 31339772796967)) (node (lf 16712081641) (lf 9003002008747719229510) (lf 16712081641) (lf 16712081641)) (lf 3359031)) (node (node (lf 6107389979) (lf 11543412780) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 108860778528776) (lf 1564855) (lf 1564855)) (lf 132507124990184) (lf 3482023)) (node (node (lf 417827) (lf 1080981565829988436) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 93468420816916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980599027) (lf 1134999476013858856)))) (node (node (node (node (lf 1335431) (lf 12483584058) (lf 1335431) (lf 1335431)) (node (lf 100616656707719) (lf 860268901815189512) (lf 100616656707719) (lf 100616656707719)) (node (lf 7852433491) (lf 93469494558756) (lf 7852433491) (lf 7852433491)) (lf 16980599005)) (node (node (lf 24740957888517) (lf 6715317487938654404632) (lf 24740957888517) (lf 24740957888517)) (node (lf 11611185293) (lf 1004411579561197604) (lf 11611185293) (lf 11611185293)) (node (lf 942183) (lf 13556596792) (lf 942183) (lf 942183)) (lf 3375377)) (node (node (lf 10182728842672787832836) (lf 136349911810076) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136297) (lf 1099000917913403462) (lf 66524279136297) (lf 66524279136297)) (lf 68727060930661) (lf 3342663)) (node (node (lf 10537312397) (lf 9150449851752004452406) (lf 10537312397) (lf 10537312397)) (node (lf 15503909063) (lf 8559955859918876213260) (lf 15503909063) (lf 15503909063)) (lf 2007157) (lf 3506559))) (node (node (node (lf 4765048839) (lf 14631067738) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 990866691188293640) (lf 31338833158153) (lf 31338833158153)) (node (lf 135804116164807) (lf 1044925280483213348) (lf 135804116164807) (lf 135804116164807)) (lf 115457138689183988937637950)) (node (node (lf 3154239495) (lf 94568200896536) (lf 3154239495) (lf 3154239495)) (node (lf 1071961176664227982) (lf 14966669354) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1892455) (lf 14764703824) (lf 1892455) (lf 1892455)) (lf 3408159)) (node (node (lf 10268893319) (lf 7600923341861002149928) (lf 10268893319) (lf 10268893319)) (node (lf 12550758555) (lf 134155384815696) (lf 12550758555) (lf 12550758555)) (lf 1957999) (lf 3178841)) (node (node (lf 1269911) (lf 119859250413626) (lf 1269911) (lf 1269911)) (node (lf 13893197963) (lf 97865930522636) (lf 13893197963) (lf 13893197963)) (lf 16712130791) (lf 10939924496))) (node (node (node (lf 9740061028098481635332) (lf 6420169578360718196752) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32438747504683) (lf 909804096918732812) (lf 32438747504683) (lf 32438747504683)) (node (lf 67626206978123) (lf 120957419880486) (lf 67626206978123) (lf 67626206978123)) (lf 2105473)) (node (node (lf 44531361882121) (lf 9150449835259330035736) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466533) (lf 778320) (lf 1466533) (lf 1466533)) (node (lf 66528037642343) (lf 1044946171204288568) (lf 66528037642343) (lf 66528037642343)) (lf 3457325)) (node (node (lf 88520954912905) (lf 136350717116456) (lf 88520954912905) (lf 88520954912905)) (node (lf 16980123805) (lf 6051198663690790535176) (lf 16980123805) (lf 16980123805)) (lf 1974385) (lf 3211625)) (node (node (lf 4362346513) (lf 1080977167783460942) (lf 4362346513) (lf 4362346513)) (node (lf 129757137682572) (lf 990868890010124300) (lf 129757137682572) (lf 129757137682572)) (lf 1153058410315284712) (lf 10940022812))) (node (node (node (lf 5033517067) (lf 9297942718657935556624) (lf 5033517067) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 81370236256276) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16980353243) (lf 801734195918815274) (lf 16980353243) (lf 16980353243)) (lf 3219847)) (node (node (lf 3422724115) (lf 9298275989428408090648) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 1062954527366152242) (lf 65424633258023) (lf 65424633258023)) (node (lf 1117024664621465768) (lf 9003002015344788996178) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3277113)) (node (node (lf 12550627475) (lf 131952938975276) (lf 12550627475) (lf 12550627475)) (node (lf 1441222253865320504) (lf 127552476479496) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 1990771) (lf 3195253)) (node (node (lf 1466531) (lf 16107044948) (lf 1466531) (lf 1466531)) (node (lf 1513271052884099088) (lf 108861583835156) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16846315707) (lf 927836092177694764)))) (node (node (node (node (lf 89070240874630) (lf 981890282822516800) (lf 89070240874630) (lf 89070240874630)) (node (lf 6715398561535624495238) (lf 12818907144) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327135158293) (lf 108862657576996) (lf 64327135158293) (lf 64327135158293)) (lf 17249050845)) (node (node (lf 86321394720907) (lf 6420223625954293252120) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 1004418176631062564) (lf 1433647) (lf 1433647)) (node (lf 1990887) (lf 15570108472) (lf 1990887) (lf 1990887)) (lf 3522833)) (node (node (lf 10182981046451145187332) (lf 95668786282536) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524816023577) (lf 990902975072010314) (lf 66524816023577) (lf 66524816023577)) (lf 13429788191944845590572) (lf 3293515)) (node (node (lf 270363) (lf 1116992771199762486) (lf 270363) (lf 270363)) (node (lf 1908935) (lf 7305649320498383061004) (lf 1908935) (lf 1908935)) (lf 13724918087124272316500) (lf 94568939282476))) (node (node (node (lf 13355786375) (lf 5756068777307456864272) (lf 13355786375) (lf 13355786375)) (node (lf 10920940896786378440740) (lf 1062972116733624328) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 999917328870719638) (lf 8117513238520078680100) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105567)) (node (node (lf 11745239183) (lf 8855220865286147522584) (lf 11745239183) (lf 11745239183)) (node (lf 11289668611578869858322) (lf 105014769614890) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 108203214782563847118569510) (lf 129756465823826) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3195173)) (node (node (lf 14429642899) (lf 9150449844055423057960) (lf 14429642899) (lf 14429642899)) (node (lf 12953542829) (lf 1098993770618060882) (lf 12953542829) (lf 12953542829)) (lf 7449927727) (lf 3490139)) (node (node (lf 1237135) (lf 9150512907644345892928) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 9395896332) (lf 129207314800843) (lf 129207314800843)) (lf 16577880247) (lf 756694357796782104))) (node (node (node (lf 92918464454791) (lf 6862945479326081286160) (lf 92918464454791) (lf 92918464454791)) (node (lf 90068884532266470469812234) (lf 122604942393356) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9224371956933029675210) (lf 990883183661088806) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658034801)) (node (node (lf 10035389081661512712200) (lf 9150512885654113337368) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 16443138213) (lf 14967079004) (lf 16443138213) (lf 16443138213)) (node (lf 13282196222757368004648) (lf 129749620490296) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3457327)) (node (node (lf 84122707067016) (lf 95669054717996) (lf 84122707067016) (lf 84122707067016)) (node (lf 16979959965) (lf 90169080578056) (lf 16979959965) (lf 16979959965)) (lf 13577312605488510992464) (lf 3178861)) (node (node (lf 10805780625) (lf 8855401038958056620110) (lf 10805780625) (lf 10805780625)) (node (lf 100949364644900102929432590) (lf 738671706507608084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140754200477928) (lf 774711505823563816))) (node (node (node (lf 13624254603) (lf 105562780467216) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 122605479264276) (lf 59926403964965) (lf 59926403964965)) (node (lf 1826911) (lf 1098971775351849002) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 10134659219) (lf 9150341751067296202780) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 127550328922168) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7315742763) (lf 3350935)) (node (node (lf 14698373275) (lf 102266258800686) (lf 14698373275) (lf 14698373275)) (node (lf 140750441922720) (lf 990866690986672136) (lf 140750441922720) (lf 140750441922720)) (lf 7986896947) (lf 3252619)) (node (node (lf 10773348923201055662114) (lf 119861129461846) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 102158438002440724053245970) (lf 127553281785876) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 9298289549712696230074) (lf 1080958479508570156))))))
set_option maxRecDepth 524288 in
private def p24817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12fe3c084be8ecf1e2c3c446fb8f161bea36ac78b0da91d363c9874c8d031e4c34047238f261c8a37cc7930df11bbe3c986ee8ea71d9c3bc47418ece1d0239ec7670e791bde3b386f68e531dfc394471d8efe1c72348c77f0d211ce63c287388e4f1e1439346f58f0a1bd23a4c7830e9119c63c186708e631e0c39846378f2a18da3a8c7990c6d1d3e3cb86368e9b1e4431b44bf8ea612fa24dc74d09351d2e3a5849a8e931d2424d46bb8ea2126a35cc74f093506ae35d81aa8d6b1ae40d546818d6a06aa008c681002119f633e80108cf319e400846758cea0042338c67100210cbe1b2832e86630d94198445d8902117222cc48108b10f8624283e087bf12141ef43ad87060eb21d8c38307610eae1c183aa88030e142004ded848608226f5c245041137a6121893e9b5307cc6d446d189121b424cbc1f5132d35f60f18d7c8827164c2094d31896634c26aac3651aa9353e1c08d4e9a430dc469042b386e20aca15cc371057109c60fa827084eb07d413a427383ea09ca22fc48708bd0fa624583e887cf122c1f343ed89160fb2183c36f060d0c2e1b7830a861b0dbc186433b86da0cea112c1f3044908860f98220844f07cc113427783ea09da10fc1f3043d1116244844488871224221444189121102182c36f06090c261b7830885ab07dc16a427983ea09e221ec489087910fe244843e9bcf151c6814467890e119a231c48708c51186243846088cb121c2324d9783ea365a695c4891a5534be1b78d2e9bcb15242b94de381da01041114de184ae305a15ac21f044a132c15a46b78d6e06aa366c7810d991bc63c086f09bbf34741604ddd8a9215b26edc1df01d93766352877a9baf133c26385d89bab0114268839c9ba7031c061801e9ba30dbc2dd81390611373e6df856a9b9b0dc405f8d209b9704ec6dd4dc983a2371e0b381888d671c343594dc5888e271a6e1c447129d3706226844711d136fe2a285430951248e1b78139060923064608923114a0c4c4504923863e0c6449148c186420c5c18e88c09b7b131c27b4db78c76190c313492d8b2636da457c92d115d36ee24485c1072e110a6dcc4891a0a36a42e084429b6f043c2074db5929a239402788889b67369425449978a1e12a249fc03d00dd24b649f831b062224b249fc93f062a265a457c8c7115e0c3c46b4db1820a10426d7cda51b5136b60938dab802a01ba6d4c03d0449369e24384890815369626784cb0ca90b060f782c09b4704142074d538cce354a6d0c4b9006a137c02b8d9f8eb61a2e3a2868a9b3b077c0b04d9b995632cc1ed8cbc9a2b07cc26382208db3345436c4d9981620aa26cbc50f011209da15bc371056d36561598d938aa215342544d9196da035c5dc4d8f97ea052c5b64d8d8c8618e42ef4d8b8cb61822368c13b0881097e1c185010da207b403b825e9b1306b40db81608d4b1d143524d878642167a353c6ff0d4d17fe24e849f0bfd34162688d049b0b1914323839107cd360e26385ee9b0314ec1b480b1054d35fe3c4878b0ed535f605f80ea9af714ec28c85609af319741bc4d4380e6350a6bbc57d084a03dc08d82c11aeb03bc3504d738bde199432a4d71891612241ce4d6f8296109408d46e380ee09720b1c57d084a03dc2d08d1d058503be3c186e281d303bc0d880e882bf057c0d781628827043c20942fb86ce0bea63cc1ed03de31e2168c01f1a160b441844d6d8e0235ae3c986d88d5f1e2c3574d6983c2359e09d81609acb345439145ef8be217bc2544d6383c6358605f80ec9abf308c62a822d16e508260f88208844707cc1114d0583e634121bfc36b0cd60dfa6aec36b06fd356e29d820d05510fae24580cb07d5356668f801e9aaf04e40f081609aab17b40b7832e9aa7150c32a4d3f893634fc28f4d51895e080a6a7c4bd006e0e3a6a6c20100aa352e35f86858f0a1a122f0c5490ae117762f0863b0bb9352633386269a8f1d8c3604d45847608026a1c02101ae026a6a0c49b1a7f1d7c3c187489a6307a40148d309a7b0a0c69dc55b1a7313f428e4d3789fe0a0428e4d3583b205720c6c0ad031a06440e447638efe1d8a699c19501c602b233dc67b0ef21682698c283040934be2e28145061134b60ab8155039134ae2e28145088134a636186a38ece1a8a38cc7190f061a3a693c5d30baa1952692c5470ae1348e0d881af056e192c1854d218a920ada2bac07d015915be2b7863d0ae9346e24a84dc800f001c0028d1a9a3f040407f81c89a3b1b8c3c1877487d7154c1f54d0f86e20ad21f7c48b0aa60fba004c0090006343a68dc57d0581346624583ea9a2f1b2c38ac7450e2934563c987688e1f1e0c38c46738ce61c3a367c7830d9d344e388871a8e6b19ec39a4d11801200043abc4b9071919de33b87568dd319ec37447118cee1c42687c4fd075d1b461d7867f0da11c7e1cf8ca485630dc4158467f8cfe1c7a364c7830d911a6e3b7869a9a1b04fc0a1801e9a17050409e801e9a1304dc09a801e9a0f02c406e4d05808a0892681c48707660faa0d4c1a9034a179c198860b1a031be43c9878686f70d8c1bd4cff812a0362639cbaf050631ca67ecb9b18560a0460b4cfb85062f1a100c1e904012e2e648855b191d2d5e020804303912d46504844713fd2d3e5a88b4f004200945c54b4f96a22d5c0148b4e96a3008c013802b16a1) (q (ReplayFast.packedGroup 6 0x1a443604f2380fa09c2790c11b1a521cfa78fc035071d3c76015811b1a52080a78dc06d02c13c662be859e9e2f161c6d84f1586de0dc4789c03d043d3c4629d85609e1f0d942f3874c9e1b198c702c1d71c093c2e0fa81f30565164620384448b1b16442c6460b8bce182a784c2cd0222161c1754e8d803e374c7464f07805607f2782cd0f056e099c10a84a89e0706c468c4e6b817239aa780c63b0c9615b277fc025046e12d477ec0571df7352c1014ef982fe17f42314ef7817602f400f4ef580ba007a779c1670bce0cba778c5b302660bf2777c1e306fd3b6e12b8e5a9ac7078c05f8d631db53bb611b8c289c7730ac11c8cc69afb2db464f823b1839358e0f180bf1afa01f471d82ad03ea358c0638d5d0c763bae685801f058e0c2271dc33d069e391a6b1ce3b1afa01f405f833d069e391c13b849d1b52358a6acc07d03ea3562605cb810296302a774c46f08da27ea773cbc3050630a2772cbb905063072771c44b089a27b2770c145088933ee6168cfb19953b7e086810903913b7671a813905b2057276dcd0f1db318f46ae4e758192151c73a4ed782ea3b561dc84648bef17dc769c5fb095139fe13a854b1cfd3b46506889107e22792767c55301960fb2766c27d151d389e12b8e269d970e841cf82529d930cc4762837a9d8f0cc4762c6fb0e053b0e03580ec8daf142413a46d38a76095c14486d30dae35ac38382a70342381a760cd6d054d3afe12b82890da61b5c6b58707054e18ac1bd4ebd812a2e6a063c0c704360ada75dc033041d3a962a98ea49d730ac475bc1bf06193ad628682769d6717943054e939d260622758c13103553abe0a284429d5b04ec2214eab8426391a0d4c25703513aa612a8dee9d4f374c15b4ea581960ada748c2571b023a441984ea387d6365c6f74ea1877605f42324e9b87663a6a74fc65b039e146404a8d7a9d3b04cc2d9874e9d3718e431e8e9988ca3a5e0dc8d189d2b1acc0c54e938d621bf2748c6fb0db53a3e35986089d1b09946874e8b827635423a5c1b908c919fe33b874a87bb0f7c1ee84b90cfe0ec2744c2631bdf032c6f74e8787220fb2742c39107cd3a0e6ca806e9d0306e40764e7f8a1e3462708c5f31c2139f62978570885b1bfc0b485e5035610b422c4e7b872a0fa273ccd151a0a0e9a73bc13902b939d61ca83ec9ce70dec0c581738d621c22096c4f30a8e3952095c12d02560b04374867882e305c40b9801e9ce31a543b24e6f8cba3812736c5bd0ca939ae2a083dc8b1b163432a4e698a820a9a733c4df1ccb19dc35f4e638d7a15f43a4467f8cfe1ae2730c0b10a7635ea72fc65d06f5397605880da9cb7059c2f383309cb314241394e578cba394a72ac66d0ae5394e1bd860b1ca31d9c3814e4f84ae0cc2726c5e508d6182a725c1751c2139262798d529c5f198c7174e4785620adc2a682769c8b02c412b80db1b02390e6b586969c83099c2884e3f9a160c2a71ec5fd08cd38ee0358d629c7314c42b74e3783be039271ac139061137ee29c8dfa9c0b0dec70280da85a717dc1694e33817a03b2169c17705a60cea718c53b1c5f38243b985609c5b14c4715c4f30add1ace359878e9c5301ac0744d2389e6348a713c16f0bda0cc2712c22d01b1388e12a829c9c4306c40df815a9c3f04e41854e1d80d2376a70dc03d0445386626382229c2f38141bd4e1582ea119222dc16908de179422d4e13816614e406e823b0ac538461d984649c1f12cc1418d311a8e147a6f9c3b307d51da62f387890a76095c3b48d6b0df237cc15341a98bce182c0d487871ad60a9a706c3b302fe17f42324e0b822a06222b2c39107da192c221455f8aca18ac2af4e0983a2381e331837a9c0b1a743844e038dae1c1a700c18517fd37fe0b4818a9bfb02fc6f84dfb81660f726fcc76d0ac537de314837a8ee71c2c3b946ab8d5e1aaa6fac31b06e937ce0d283309be315246874def8aa6343a6dcc5e508b135fe6bf860a9b5f06fc0b04d99846a30a20eec1dd1ab9365601c803b0391360e0f08d5c8e9f06ac3a74d7b81b6158434fc69f0ee535e62a383ec9aef004c0374d6f8ea6126a6a9c5470ad535461c884429a8702cc06e4d238a8e15ca683cb5316f20a045b44cff8a920aca457c7670c1d1e6630484b10c150b461b782d0856b07cc15a479786e236523cac1f31b5d058e0f781628f2707bc6bb479183e636e23c5c0231add1e2632d8d7a8f0b073c67f47838be2354a12fc07704bd1e061b48d988eff2304457477983e6360a3b7c3631af11b8e28086e28eaf0a046a147478366348a3a2c3810ead1cfe0f48d50857f07bc15f41fd83d207f2153c369054d09860f6826084bb07b412e470d83ae341a1c4c38107110e3e1c0838e85fb0d9c17e420f83d6083a154c36905510a8e1b482a2875f0e0c1d742ff86ce0bfa196c36506590a961b482a4840707a410141ff83d207fa102c1e904090b0e0f782c286f30d8c1bc437786c60dda1bac36306e90ffe1c283fe87170e041c5438d87020e321fec38507f9116e240845a87bb12141ee470b8e1a1c2a34fc70d0d3d06ae3a381aa8d631d1c35847258e8e1c9237fc7470e7d1a763a3869c80231bfc00846c78dfe1b1a34ac6ff0d291a3637f868c8ddb1bfc376467d8e8a19f2396c7450e591a4e3a286928edb1dbc3b646df8ede1b7a36bc76f0dad) (ReplayFast.packedGroup 6 0x9fc7be4a158a26295432483cb142a3d940018a1b095e2a9c7a682010d7e19dc56a8a51144e1afc33b86c50d26000c50d84af154e3d342ad8a51148e1d5c55e46498006286c2578aa71e9a19245848b030ab613f450b827b04fe3d2455e4a1783fe1d266a3851c8c93000c50d84af15aa29443ae86c703fe144c0018f69154d06ee01a8a1680e3000c50d84af03d22a9c7a681c10c9206ec3278a29149e01c41e583d108ca3dbc1c084b914aa080435e86bf0cee2a545288b1909fa1d242bb85811656110c2054a95953601c65538f4d14aa01c45654a559436000c553822904762a52038ca1b00e2293c5148003095e080435f867715aa294625c87158ab61372038cae5149607141e483cf149e28a40018a1b095e2a9c7a681f3037601c478a803d0452080435e86c50e1e1a4c38a808b003e2ad40398f27143a2c2458c8a7d0a0204141d88b2f075d28760398aa71e9a2b2c52a8ace8e2b2a9c14a8f4880e3293c5148003143612bc1b68371143e08ec7ad82010d8a1a4c7b6809b143a01c438a4a478006286c2578aa71e9a2a4c5284a1d949e28a40018a1b095e2a9c7a68a47157a287455f80350476035c6a64a759b3e1372527c003154e2a745278a74953b2a9c13d8f49000609f455a4a959e2a287a52ac50107b60eba514c003005228a452a8a75954e09ec7a48003148e09fc54e4a5580062a9c527c3d307963da454e4a29800600a450d84af145228c438b86c703fe08e41e98a4e94632a9c50d8003004a3dac01480011e9a0f4c1e48a5114b6285c52a4a29954e286c00180251ed600a42578a151e2a08a40ff86bf0cee292c54a8a9a942b000c012802914362a9c7a68a15144e28f41e58a2f092228a250bc3db07190a3e0a6811a80072a9c50b8a31051e286c1e58aa71e9a2b3c565800314622b54248c3db0012344c688400394622a3c0018aa71eee0a3e50f80211495000e0018491154e3d341e583d316662c945a48b1307b63444389871d075e1404560828f1e9128c653a8a3115370f4c5724a3194ea28c41148491154e3d345478f7715c22b2c50f83cb006a2a6c56a8acf0eaa0f6c7a74a759462124453a8a8f15c23d745724f7d948e3d9452a4f5d954e3ddc1148f5d0eb61a2c7b78a1f149600d47ad80549edf2a9c7a68aca9ebb2a9c1148f4d15962a6e25c8a95895613742ad8ad4952712e426e4a75946212445478ae107922a9c7bb822914ea292c5538f4d143e3d6c02a86830ce62b2c56a8acf07b61d1253acaa71eee3d3450f8035159528c65188a8e94df344c1d74a31954e3c5424881b3038219041b7864f06d60b9417181590bb228963bf8ac6943712445704a179eee2a3a248caa71e9a07040d9836f06e2345412284c7048e08a4113802d1efa05642488a1b152a29bc7ae81491526015c34486a30236070432981c50366193c27984f508860fb454d80ed1b823b42248cf7d154e0dbc1b884c7044e00b468a8229048e09145188a2509662a740fe86c509221a2c50b8f4314e92a76553827b1e922b9455a83d304fa292a248caa71efa0dbc1b88d15144a12d456384b3092209141238a3103d2131c1138015005a08a435e86c51ede2a7451e867107a60f2450a807514513dbe3458f6e9483352c7834a2586de2a9c1b88d15048a091c7be8a31045228941014a3180563d7450b4a259f023df4553836f06e2131c11380151a2a091c7a681c10c9e1b143528f7f144a285c520802b153a110c0a6811b083228c47c1c587081d2a7607b80f9153a288a7bfcaa71efa2b1c1b78371098e089c0168efd14e13df67bf8f7d1f0312d4553836f06e2131c113802d1a2a08a47c0802504061b14345805702a22b1a7c0c36f154e0dc468a8247144a173c320864f0b2e176c7a68653038a06cc1f680ed145e13cc7684eff82a23bfa7bfc2e715d53df61b78aa706e234541228a8e967f161c2544a9d86da0dbc79c82d50b122cfa549c0f701f22a4c79c8a9c8e2b142413c46b98e2a1ae233fc57d0cfd3dee18c831f12c13d261b6836f06e209cc7a482709ef31a2c7b94f7784863c52788c36d06de040c16a46d99e221b643c04f75861e267a7b9c03500ad3bf60158149046e3bf27b8c5871b453dbe0a480569edb01cc04d4f6b9e9a0dbc1b884b70972089c01e8a269ed319241b6865306de0dc413d8f67093a1444113801304e13d9e1b6837104f609fc1398ab49ecb0db41b88f638a1e022413c4f61804a1cfa733c4af0472399a7afc501075d3d76012802314dd2cbe1ed8b2f08aa2caa53ecb2f030a29f27adc0d715a91e2e07b8f511bb21e2a7a8c4ad1ea13d662578e679cce1cfa7abc4b504053d56225888c9ea7121405c81aa9e4303dc7904f518afa3cf27a7c6730e893d361b783711e97134402282269e93127400982269e8f1af436286c10e1e1a4c3b183af01360fc428e4f4582e606227a1c15100ad3d0625c83889e7f156c28e4f3d8b9610942cf4f3b8b0e16b279cc36d06de3cde087859305a9388e0468e229e6b07f4799cf25013526564e9831913291ad636f86b49e630db41b88f229e5f05246d04f2d92d60c444b24e5986da0dc472c4f2b8afa03dc79582c10dd603bc352877502360c7c2cf4f2b86260c447944d878afa03dc79582c10dd603bc35287751b0e046a795c315062e3ca608d8dd90b3d3c9e039809c9e4b))) (q (ReplayFast.packedGroup 6 0x156c1ed89e2947303dc2be8ddf1ea11b065118a39079e0f441e38a451506109420c86c115aa2ca45368b4d05062a5a360c4af14c62c745968b3d07b61b0469e4a4585ca291451c83cf078e0f442128b29156629b45a68a97048609ec1044a8388322a7c2128ad5154528e651c8ad5084610945a34a4594460e1c51fc4d5074d28e62118419167128b624484871ae1288e566848b091237545544975832e02b2147c0f908320a3a4b9c41f0b3d1896015811a87f312e425d84d5144602643438a2d12ea0fe420a8a3887f312ec25c897309aa288c1fc862504721744326863f0bbe28fa51cc3d1147128fe0e181b51cd2239478d894c945b288c5728a729447070c0da811302ba12e425d8973029a193426a863f0bbe174447849758912122c5568dd5161925ce244848b15f6375455546ed84763d82343c48909162912312c48909161a1a28fc07d04e913763aa84da87f719cc6a743f985c629ca1c4cb2708aa2cf20f4c0fd0b021bb204ccaaf01322b8c28f8ab703d22a241fc838915ca2cf21fcc489091612ec25c8a22871335d43128029071228fc516823b15061b14345805501ae2cd21c4c487091612bc6ba862512e619cc01483fb04021b1435f86930cee3db426e83a1166a2c541f8838913c20fe44ea49739aea189401484af0d7a08041fdc239160107a65398ab7013235d428f862515c607e404686510c7e15b414e81e915ca2b720f4c1e9095e13fc244848b12e62b346ea8aa909760fea4b9c4ff09720fee56c83850912121c2ad8a9512e60fec4ba4ab7813235d455b4625850609f4561451f8792026604c8a73155e18940148ae3095e2b4457482831a6213f403a851e8c4b121c3124ab187b61cd2557ca7305c62a4254bc4ab166e2abc69d83db0d831d7c3878a548a3f121c36286c10d261d8c04e851f151b060c300847c950712bc6a24a2d8912122c01a803314472c546ea8ab0833306642438d4093eb142413b4687897612e45468dd5152d026604c868715062a2c571863f0c9a175c2e58b068d0f02643438a23145a2b9431f864d090e175c5888455082a27d2588cb41160f10844fc4a35946a0e845864a2d8d0e02645118ae5090e28b45a08415160d28b62e58ae294472b9451646798706288c07e8678960f11544f94aaf8912122c5598dd5162d1a1e04c8b4715ca2ce420b86869473122424584bb09722abc6ea8b108d23142429a409995aa0234244848b07ae28b404c8b3916621a1c34883a1162210ac1ed89dc8d232cc404681c7091206d424380e71472035c44783f911191a1e598808d038e12240da89ed08562c441d080e71bf228e204ccad5011a2b8c0e381b509162c1c596809913aa0f6c58683a101ce37e451a4099965a01d404681c7091206d42458ee107b62c346ea83a1155a039c51a8033046a008406b80551d821a1c236869101313b86243848b13c211ac31089e6960f105422a848713e528b604681c7091206d458e8b21163610544f6842b160e0e840738df914593b06243888e9ce712bc0148204944711545114e6f8cee136a729c42b07b6394a734c9f909123b8a729c489091627726fcc0d7110d1cd601b84bd071919e639a86789ae310346d38015093e35c26ecc71d14a935d6243848b1a8f022428783c49a83188c23e4b49802602b2599ce510c0d104e24484870825168608d8dd90b412cbe184830b05922cae10c84a8964b226c476846f11e502e605c8e68963302e42a08ec09627194431f856c9613198c29c81d707e22bdc1bc4b038cc60dda57bcdf90e0d2bc6728860895cb12242438ace95ab161c6d34acf820a1032312c625033211f2522ca531baa2912565c65d0bca394a560c6690bbd2afe07b857d023635d41614abd8ba208cc26f4aa79eaa224254ec4ad1e79100624c8400953701d427e8f4691070f6c4414a959a823cfa543c5cb089d29f614e834504f1296e03a809a94ab01d427e83ae837712e40dd4a4f8972137a523c5c51dc128f607786bc9463397c517c6810e01289e0e88e72944703f42c08400943b052c02b46ed85861aee37686ba9437128c2d64a1783ae39ba50ac49705811b8e16b8a8e8db313fc28e46498b9a167a1b6c2830401000e52a800280e301d422a83b08007293c32480710006286c2578aa706de0dc41b68a1516662bc40ff86bd0d8a19cc3498a310db228bc01e8227093e3c441e983cf14b629f479346d98c9228545998003143612bc55381ff0d7a19cc51886bf0cee1b1434586cf1e9a2c2425c836d03d200d426e84df071a015432f853907921b643718b18942b000c50d84af1ede285c01282010d7a1b1435f86730d1619dc50a4a178c92000c50d84af142e00ac50e8a31144e1c5a50ec071154e0dbc1b88af7147a2a1c01e8f11093e089a50bca1b0c920db400184af04021af43878ae507a60f2450e8a4a86db000c50d84af154e3d341b6802504021af436286bf0ce61a2c33b8ad51596285625c803509ba01541f8838c86db28540388aa706da0dbc1b8849d0946089c00a803d05aa288a50ac071158a2a9c50f836d06de0dc401e8ab5044e09e424f801905a919260018a1b095e2a9c7a6836f06e229543248f65142a00f4113849d1ece2b5450b84ff157a2944514c75d144f1b1c0ff4a179436156c00184af142d285652a86490752000c1e58a150506) (q (ReplayFast.packedGroup 6 0x26e6796824a912f0d6c31e8e310142029c046864b08d211dc7cc8349049607c41718fc31b3a3eac7d78a0d0e121c0435886f91fbe363c18f89b9112d3f9631e864b1fc93cbe25980251e5d3ffe68481609ffb00d40198c509ff7164c7e64f3580e609f479a4ff98966080a7fbc62305d53fd66118283177d3f6e79682529f7b30a4638827f198d31a660f827f18d13ebe7ed8fbc9e5b191431e8fae916b3cb445a4ff38df2389a57bc66315ee38220c4c18902e6381a7ecc167144d3f060f8801e91673cb445988b8912f225c7ec4fab939e3eac4694e479dbe103244bc31f112d28367ed8a0d0cc20dea4f5c9eb1f820c7c46142cb9b2616a41a48e4704260914322864b1b26007c16585951fe304147844acd80d62b327f7c66306f13b8e77188e09fdb198c2b04feb93460c444774fe98206049a7f3c6630ab93f962d585da9fc7198c2ae8fe18ee6381a7efc8bd116e23b471388ca9fbb02846854b2f9f262cba595cf93028a3c947c48b2a9d6709f47594a0d9fb6381c5064fdb83aa074444d44598bca05a423784589fb3241c188889c937326e40c54fd7820a16527e0c9eb1349194e0db81bf0116342213cc6530ca2142c13c8fc1010207227eac5311f753f4e01b820e9c1711c47054fd19b7612a27e7c06d1f713e6e22183a307323e6a7e6c10f08213f2e02283a6912f226418988969f8302147e04fc9820a049a7e3ca0d11de112c5004fc581820fa26a6c661139926a605e804691ab00946a648c5918a0c4c46a4995935226527e1caab1dd53f06285827881cb06bc0724fbf802e004c10b8d0b008d3e660d78f989f7b234c0e689089f7707d40f8829c9f73081c1294fb7815203a24dcc16902ce26e27d8c6530c8a194431e8fb09f6b01ec03c81c89f67142c13a4fb19b4a089a7d7c2e50c4d3eb600c81269d0306b47404fab889a270a7d4c1f503ee207c76088109f3b06bc7ce4eab8a1609ca165c4a7059a0b2c755801e9d7307d40f981f71d713e9e1648f9e9f4b0f4c2b74fa3824205627d0c1f303e2092a7cfc309060e05041114f9d837e03aa359c4710d653dfe4bc8f7f12dd3e6e113824a9f3306fc07641e983de07a202ac0551f2f1a2c3754f958a0614d27c9c1f303ee0c1a260c4c109ed3e462388ef302ce3a4a7c7c06b04a52a562a78a949ef7084416483069e5b3dec7964f8d83ee164c254474784221d1a3e0c7c109513e2e3fe84a89f130b241844f87859238d27c2c63d0c96169c2ed4df983ea07cc6fc4f819a1a110a7bfc44d116d3df60ba819c9eef16643044f6f80da094a7b6c47708c93dae03480e89e9f110c7a7843c9ed3020413a4f678bca05a4359c6090d660622457c65903aa22bc7b346b79db6059c37d86b6865b179c1964f67863e1dba6f1ce1b1bc53d960ba847908c911ee23d8e148d571aac0a94f61866609ca186c14506193d764bc831912c53d6e0e988669eab0cf416a82ea9ea700fc1f44f518c7a192c2ec49a9863e0c444d44f4f827e10427a6c92d08cd19d602a86850ce93d1e232845f02f2103a77dc1b708c9014677d80509c9712e47ac4a93806a392c5494f3f82160722457c8af0e053c960a2830a9cbf397c4bc4eb380523db479282009d2b05a474a8eb29e7b00940198f2f9df60152793c33305d53c86233847c9e3702847754f1186422352782c043044924ae456893d062224aa776c33d04ed3b8603d8e5292a322b44ad844b12a13b5e7468a0c9d8305fc19d4eaf808a088a746c8ef089a27da734c68300a9397e22589709ca7063c05648b3862622ca072c1bf01c9392e6cf80549c63078c6ae4e11803202b26fcc0bf056137d6156855488ab03dc22a41e9870a07a233cc1ef0cf1377e7858e8c9b83364c7824b018b7a2c02324c4ad0c911c5625587149b0f12ac79f4d7580563c826b8cee7198d356e3318e308f2b3c543ca4a979b822a5a1b6c02906d93516015820294a312ac5284d3b895634ea69ec3691ea52d1e0e98df4968b0da46ad4b398cda3572555c141155516462de8590966311e476b4b2783a2397a590c4771c212c4623c8e4a961b03046bc4b07835a06e40754b01894e343400f839908852bee1db80c507d12ba62e28eae95bb1304261865495b301f403c8d0e95a315bc566c3d301d12b0e1248208956f05d42314aaf8bea2aba559c1b7035e0672557c175080611e42314aab842e0c2a554c23d1dd92a8e001822d143d20fe0e881d703aa20fa501c48314052a5e478844914052a562a584a887bf02cc1f8853907bd2a0e03e827694cf18f43228626948b19942eb49ef8cd6360a4f5c313062223c24ebc4ad0b9a361c79744558afa0b021c4c38915aa288c328863f0916135422a89eb14c62ce404c83c7079e1b0458e8b3d0ad62cb41ed855b13ad27ae22a8a23071213544f581130132299c1e38a591ca6297a4f5ca230856122453986c113d911565118455082a10ac24489ec88ab11a41c48ad5036a06f426a8a630132061408986c1033a243a1c4cad514460f441e586510c7e122424584d507a615ac1c48b3116722c845a284018ab60f6c21589de8713194431f84d50ad6122c200838908aa2c745228b2c88ab1224215841508aa27bc2ad8b1a88031004328863f09aa15ac2438b3d165a156c50344018912121c215841513d50ffe39883fe80e311542008070948b) (ReplayFast.packedGroup 6 0x10fc21e81bf0c960fb252bc17306f129361c9854f07d928ae240848513c241b424189ff106e2bec686875ba0ae354432585bd07ce1d2e1da84a88e830f9c1f4864b037e111239dc3e707d219143a5473788be11843228e968e5b2a6c698472b82fe38f2394c5f50bf212a2388c0c107d9147600e812688e7130c2de84a887eb2bb41fa855b090a147482f84730e521cac7a087110e251cae1e38b0488e7156c24283f30e561d0421084728e5312b48318b0e8e231ca41f9451d95da0fd42ad84ad090a172c1f9872b0e4e1cb439e87610eb62a1c26d84e308421254114851d04f60e841048711146e41ac550471195da12b41fa855b090a0fcc39387610b961cb43ad84db092a147413d84e30452417c10483d1078e2a648308a5687eb2b9c1e983cf07922bb424287370842299458f83ad0e361c443938f4107ea2c3c06b83a1146d1cde5768485150e1cdc39d86730e1e1ca47a083f5149a0eb406b8b05074228aa50cc425143141be3948712a0db1214240848313fe0e444f0506b8ab612141f9872f0d8e1bb282fc48520be0fcc834c7270e35419e334856aa0cb00540934a8789062a1a831c4b91e82172c26ec67309b94186242855b07e61cbc3638d30875b121424083ac88e7120423943fd8902120c2bd83fc88e71814239407f80f201fc68c505f890a120427e83aa9e8312142418f40a0bb08e46a243ad80ea0eb282dc105003d16062c082c080bb01746ce501b873e406a755ceab1ec6346282cc36f0b7619525abcb57044d415e2e084429d6b0ce475a4e9382ce3a4c72d50558026030c1128d208b1f163c2c58654a0a7131c1124d019a020cc2828c6590bce396c6808608a09f16142c18654a09b073c04a818aa09713bc2b550498a8208343c0452f8a5e15ba823c5b70b6a12a272ac4f31ca93ee627a8fb8a08b19ac0ee45618a720fc42b050438b7241061c8903f9aa206fc1f64a5b89de2b0238cca5b0e32295281ec6650c4d3bee1c88ece80b716e4221405980b6000402c44cb89963bec11c8233182140ee2668654a073035c5e35037993a40d66508605194540ce785801f1ba600f415b503183e60ae2817c1d71fd940b620b8ce09a53075c1bd41178056080c69481169c2f075c70b80d89e13129c784801ea057286c29a50298b0e102a06fce1701bd409e24e8534a04b0fc478644cb993e132c60e4e95839e025474a50238a0a14d22b6c6450c7215b2810c4e70bdd407e31c86430bad3b2632286390ae1068612b86630a76407c15381a1034a3b2280fc6db1ad61bec3808331033e381a735c0b91cd61c94370438987122b8a08fc4f1023319a42b94005823e001408c4e019c022f0a80ec31b061e230a7f2ca07141e11bc48a4fc7978609f46384c198a1630626a6c65f1a993e262df8f889ef716fc7bd436d89660db27c3c5bf1f0d11ee2f9847a9e4b17147924eaf89a23aba2c8c13f0b212cc62fc8b30885b1204216412b825e04aa77dcc59045630a24dcc62105d5132e1178c4e8597192c4dc8fe505960d4c03484cb0efe3e4c77d80611f3a0c2c7c4901c89973bec4dc8fe507420e9426580690c963f1a72fce5f116d3f1e7ce856f1932328464f84430ab63f1a77dc2cb13723f941d284cb00c201a41a9864b0ade3bec78dcc991942327c2ad8ed69df71dfc7c98f1a952f3bec7a744cb8a6614b416589b91fca0d4c26585a90982407c10480690c960e841e98f9d0616110c3bf8c9f183a313c1178a96a03f26e403082cb03e640766c9900089970b2c26083d3059626e4104806906a6192c2658f9d06161dfc6518c9f183a313c2e5822f12ad132e1e9850313720b2c32286510c7a192c0f9879509963e747c484a899fb173c2e88cc8907720ec3e2844b106931ce67e901118e609f45e2501b878e3f126fac1d51be940661c88ae8a02f112c4f24fcd9a560b247e65015807a4002809cbc3045e2eb25b3cb6717a5402e18e88f0924f0c4c49349a5a0160c3c18e89a4a01b132c1104df5a01a3fba63ec993062a234a631c449129d2a5e54b894a9833132c6fa4c1596da327c11a8c4e96cf30641408b9c96c72d9c61c8c1516c52d9e6318c1504562d9a631cb81045a318a60ac237046230525e9cc3917a609f463e501199fa09fc639500f998e2de411d8c2aa01b1dcc7f34fed9fda381a805c9cf062e264a804c93b12520c4c4ab4fed8ee63fb27afc0771ebd33de20c842319ed30362128421082e30324dcc9b901d1258618e831712c1401611b8b64937302a44dc4053804a014c6a5820493730f4c1658209019e192c1a990090b5216ac16d82e7200a26e2804c3d30c8a18f41e88626a00f12d466549b9860e057c3bf89b8a00b192c0f984cb1b263e7c110500384623042800c4cb04453f7e1178f58887310e42334fdb8d1a014a79ec22d1e793cbe13f8bee9b3336645bb8f2f16bd36667ed8d9918213f6e11d822d18b13e6e5bb823916bd3cbe11d822f16c926e66508c4f16da307411689b89e5b313c5b6822d18393b8e5b28b5f04562db2566ccbb04fe31b2522c5a91b7d28362d58a44859701ac16580e8937300cc79742cb80d618f40508acd1fca191432582cb03e6132c1e886271e5a3f6c2d482e702be3e647e18d931f36225e54b8ee313f10b2e050835b1fca094444b8df9017e3a047cc82ca912f2b344dc8e2b112d)))) (q (q (ReplayFast.packedGroup 6 0xcd619a82d495370f2c7e24a99932a23d2543c4230842300a542c9f713aa0fc44434a7b8cba05a42378a2694f302cc8124a779c12059c763462f8daa1b6a197c62f065d29a681384f694c319b47184a47841a02c429d87811c860372521c22b045a2db251ed005189d28ee2d585dc946f16ec2ef4a038966280a519cffb148d16065ec8c8304fa30fa07ec0fd0b0122d607e8a3d0b011d6e3ad88b4945714645654a19863a3c424e9c8f50636274a501c02905061cb24ffc49d09ed279625084f693c707d4818499b95d23abc79248b386de04f479f88358b760c223c7c2c706091e36036815e8f0f12cc3a4836c8eb70dcc459474183aa075c426473b8b56278a39bc30f0c670834627462d89760bbc11984df0eaa1b24077820f001a0b022c5c291041110161d28ae2878706bc6ae43bf8b7210f20d3cdbf0ae5068e173815c8313078c761417d85b634ba02ec05d073e05f40c485a7090a0efc0be8737031218cc0d381a30c5a0f0c46e89d5121a165c2d5840313cd0f0e2418485077e277424089e102fa16e43688405105601741cb84a90e520e6439b890d0312165c319862d02f2007c1e1846508d216ac4f385df0cd626f45788b2682fb01742418485077e27741cc882b090227840bc8485077e27544f2848113c220ac24189dd00ba0e5c394818902fa118c23b85ad0b061b442c5417d890a0efc24089e11056120c4ee805d072e1ca40c4858709523b540c485870b5a12141df848108ee27820bcc17d02f101761df8485090627740c4805d0b0e160c21e405d877e121439b882b0906277424089e103121cec09d8ead087e016c2d68dcb0c86101425484770772149c750846507ae007c1ad805d1ca51cee24289d511ba2a6c242848313ba2ba44cd88dd0e76243402d813f13aa04540938a768e770c64188873b13ca26f42dc866b0bbd1cee18c831515411ce646e89e5089a275239bc3bf090a12044f0847903120efc242848113c2120c4ee882b0e6e1ce459884a90b820e5c22182e715651cde5988739014634347e8473387c6181a2c5c44d11b90efe1df83f50b151cae33486670b590ff67e68d2e87c739441bd43bf8312162c1df858707c60e443a043e387fa12041d989f2877f162c39583fd08fe20c454a83ad150e1ca425483bf1a3207141f186548e570ff424089f28b17120c4f683fd8b1617241fe81890e661cac39b47398b0a161c55b4737890612044ff83b31e761cda395c4690b1617240c4873307fa120c502848113fe165c31985ad0b0a161c1d98df308f2119c3958989122206e44d98de7140241446c582570f1e25c43858b27069e271a399c48109060ff44ff818908ee120424189ff0be60ecc7a385870e6d162e24183fd0b16244450181890b5628142388483031216ac50285970c66069c31686090f1a1e1c3c786b10df21c2c59389c7069e0cf44b889b3209a3b6c4468d631311162e1fe8483140620d424089ff0312169c54a883507662c441f383930e51113e2dc8d5087fb113c1fe81bf090220dc1c8875a87c7190c21b83e2889f113c1d98e84889f0ff40df864b07ca110a21cc4a70b59100e2388e8f1c150ff60c483fd1d0e100c2c3840987222992201c64b07223d3a1fecd030c8a0ff40db83b308720fa21fec64b1aa10fd631e863b20810eb624f84a107362a1a1d5c63d0c96176a0c4c1891456120c1d583ad07fa120c4f6840310622a1a1d6c48303120fd41d58aed075a10241cf8a6513d9102624183a707fb0e444f643ad89060e9459d83fd0e661ce422785cf15fd0eae1fa8aed07560eb41d28b0487572bb4515818907660eac1fa858b0e760e7c1f383e90c9606fc06280c91aa206245158483106a2a54204801e8e771094542458b8766120c082858b0e760e441ca8835003e1ca4750458b820a120c23b84791f921c642078a050b16166450185dd0bb60e7c31e83e68e330e44745864b07cd0eb65768a2b03120ecc1fa84830e6e0f441d68417167628cc1cf901b01ae299444643ad882e29821d5c18914560e2e1c9854f07660f9a0c4c48513aa1c6471e84851056120c4ee8a2b15da0fd45738a9913aa1ca474b871908420e2c50c8189146d0e2e24283f51456120c4ee882b15ce2754576842508421ca474b8403095213e438c839f09020eb458f8b0f006a0e2c389871d07550eb6242882b090627745158aed07ea2b9c54c89d50e523a5c38c839f07a206245218a7914f60eb401a8d1307150626241848513ba101423b818913cd1c6624283f514562a6457389d515da28ec591842116860f441e78a6908ee2d2c06b802113ce417c28c87189d2f119c0db843f073e2c1620b8b3a95cf121457389d482f305e400f4ae795321214415848313ba28ac1fa8aed160a0e9c20b8399072e2b9c59d4b05890a20ac24189dd14562c142018e3d077212a271ec483090a27746e584e915362372582ca2b073e1214415848313ba10f41dc847295cf101420184a90786007a4f1c6650bb506262348113090a275424189dd034e068c2cc89e509de278c5738125121a35a40c489bc95cf11e40934aa1928e13d44f24a9994560fd454c8aec953711344f24a99890a120c4ee83a1074a27542108425082e2d0c5428b3b08ee11e47e489e70276016c2cc89e4950f2a541f383ed077e06fc82b84a887c706e41f1846694cb) (q (ReplayFast.packedGroup 6 0xd3c411834d068702bc058853b205e20147864235868a1ff41a68235068602bc05880951e1a0d2419e88268687060c05781f1003607d43dd834b068602b43d587b11efa356a11ad07f069a08d41a2847a846b180419380af069a14ec0588e9f068a1504237907f0306155c3fb833d090a1fd411a87ec88f7196c05787b50f56179423785191afe1e221a6c47b069a0d1440b434d8f6e11ec1a680af0ffa205c3eb809520fe073c72e88370d3205a43578831031515063f9907f0ff511ee3db847b0a8216be1ad883c8a8320e423d834f0a8111ee3db834d015e20ac3fe87d704ae073c04a80b91c8639721a6c35110721edc0578541107a20ac1a6835f102e1ff412b8e6b01720ea436d847b0df6389c41b4541815e07c40f988230cba34a4384869d0e1a01246af81f3009207c43f584f3049d12161b0907f015e02c41b484a50ff61f2c40187f70fea12042f28169039e2c9c2a0865d14621c04094874d0b5e121459787f08edb1db43db47698ed2205a3b8c0af1cba391434e881b0ee21e22858cd0902b542be4b788b7089225c2856c4e909513a562378e949c0b025470250ab82e20672854c0890a1e09d2853c0c9003d42961f88866a1470004006811a8d731ae41c640e78142039a271c4c703e61754693904f0a1a12a2270c4e3091a138250ec023143940ee264903a85f71c1438086f10df20bea850cb07011535466a880eaa13f07c40f984caa13b0d4c40147c78f820d6c407909b0f8d354e3348d528f83129c25284a10fe21f0484dc1f703e6248a84cc0af04ae201c84d834720fe0cf43e6880b2132202284dc8070692203a84cc1d108de29ec1408aca96cf07c40fa8b66a12f13bc2dc8ac09edb19142b945638a76158a168c4a705a12a8e5518a8e866b042c19a45f38be63db284ac66d0bc14176257905c8f1f04f43c743c18a960f0256bc05d15ad297602e8a5c9ba70a7c0578dd29ecf11bc7b3412b83de04aa79ac0291e69382e0e68e0a85a316fc1684cf7884a33da849c257068e205a848ca43182230741188b5e959b2b34611508f83e207d4846d08d18d942261a887f49fcf07c40fa8c169f53030468c4f7983ee07cc09781310fc20c343f34f0b83ee07cc09483049db316e45064eb99ada0aa2709c81102ce1f420cfc5e70cba182c0cf8e5699ff1f5c23788368e47178c2f285e71f5112163808d6b0e120da405881d70f020be617c81aa886b19746948b270f4d0f8624287231e1e1a0421a83e0982707dc0f9901094571f3c04a87ae900b0234844474f8276016a195c27b03e2006c0fa8f7885ef06c476c40cb83ee07cc09482f5060a1fc2057c805019620ac60988390a7212140fb81f303ea37e478582b10f6e28ac325863d0c8a02bc0dc81b11d720cec406881705ee357441142f786ce07dc0f981f50cc6075c6468c6d18aa0ca419582f505ee1d3a609c1f303ea33fa581c65d1a5128ae3db880501961db61f8882a846b198c69487070eda1c2434e81d703e207cc1f885391a86384c57b823518251dce7f38773160520c641b87d708da20c23f6c7c90fda1f943ef87ef0fd207445154ab7812a29ea4f1c1d7156d032e065855313c542365df827d1845422e0a58d74a113144c7dd4d5389de354a843c46f20490f0e18383050c760f0a197c65b0a32181a17dc32f05f51aae0e686ab1b8d41fe0bf907e8c1f153415c460d8c1e18a43065085898e091c6d4462f9b0218bc1444dcf8cd213bc6e750839b86252a5fec41918492bc65438bfc8b6f16dc26943778cba2bc41bb4a0b88da11c4505508183a2073c43f507f83ee07d42fe833aa0fb07440e787b0a0f706fc06280c920f3416c0ae507787ea354a83ac70706e941ce046829ca0e313d4128506d812a41ae12b8bae9487290c51e50638e1e3d7a830c70d1c861e0237ac6f50d7d417e103824a94630d8c0b48a309a0316ec185419f833e340273ec6671cf941366338c1d04fe3282825cc67183a09f45dc41dd8cda077255bc539156d41060db815ca06304cc3404f4584ea31ca2b1c6630ac5291e0278a4698ff3d14694442d86c610b43848b26987730ec63f827d17a940962f2865d0c113b167628ef2a037025451350118b760c1a802c6c91f993fb612282249fa7190c31c85da9f9b12f47e94f7d8a2640427bcc0ad18e53aae0f081391d560c227a1c1e116713d0634180569e7f19a48254f29827610fa788c54707cd0fbe06583ee9dbb0b1441a4edb9a0a3a9276ac1d91ef93b1e2c7841099070d3c1044b3f872e2cfc64145038a06141432a4ec38a5612a2681cd0303c23aae31d8d5c9d2f364c25485091a1d3a3e31c8594813f05c40ed81c901d6027c685413f827e320a745c64b0c7a177a1e0c0c5078116962d284a89d0f04840ae4a378cd628da742c2e90bb9394e1cb813f1ca539b62be82c29ca7110420384a89ca330dc2e58c3a9c7b2184189885c9bcf18ec325857287830f0468c4d5195b240ca689ceaf1a0a37bc6978dd49a07078476e4c838b7211025ecc66909de37925a5c1391e0918b62be862c861b17141864b4399962f1c1408c748bf717ec19d4abd89762af259dc1511ee52c8e01982311e852c7e1128d150082343a587cf790d892c162dd8e1e81bf075c04a80de95ff0b146e84aed84e203147554ae7891239b255bc3f11fd92a862bd80f91e51) (ReplayFast.packedGroup 6 0x25c37e8709016b37dc7274097809600743dd83490f5e07dc0f986b1016a025c15e87ad061a426c60987b30f4a112c3dc40b5809600743dd835b0f5602bc1a487af04ae07dc0fa8c64812f079c025801d0f760d6c3d5835d0f4e07d40f881f70f36006c05683530f62074405783490f5e095c0b38129016e02d409680970cfa1bac36586710d7a07cc0ba820f1eae080c24782c1050e2f4c1778c4c850f012c00e87bb06b61eac05783490f5e095c0fa862118e9083e025801d0f760d6c3d580af06921ebc12b8fe682eb07c40f981f50a260a0c6078b6705de2854107412d97322ec40c38113005603dc4dc8671176a1af47fc4129809600743dd835d0f4e0d243d7816706a60d6c3d581a9015e095c3d881d106d207dc0f981f502521eb40968c49157205d2096c0af06d207cc0fa812d050e06aa096c1f303ea2a941778aba8253012c00e87bb06ba1e9c1a487af02ce0d4c1ad87ab03521ec40e880af06d207dc0f9830d060a1ecc09484830355012e096801d015e02c402580db00360bcc1a9834906ba02b417a832b0f961f3c12b832d1a521c046b586f9054e389c31887d51c9e0594590432d86ba198c33087d90fb613c451d42f184ae02c4370870905e10cae09687fd05e60d2440b8095025a0bcc1ae801b015a02bc0fa906a85eb0be405780b106d207dc0f981f50196384c3e88811012a095c0d48a4917622eac0d582f502520c1440442f983ae073c3e842f3803a20f2178c2a70c5634a2143c2f105ea312a0d4c0af04ae1b8437e82a70c62393a0bac1ab05e631da096c01d0b5d032e84e87f4809b0d64844401d8f6e012c00e8e2d107200741a28817003a01341ac832d01961c24703882281970d6419680af0a7602c44118e071d720d6419685e70cb602bc29d80b106d2381c38587d702ce0d0402e81ab05f20d52026c34f003b012c00e8351025a032c19e804d0cb620e2026c04d107202bc29d85190352205a0b5c53b0a3206a2065c01b015a180406d84a508d233fc1d98e9b07ae348c29a401d8096180406d816b003a032c1b0907f19fd032e1a38469015e1e8c3fe8823102e0a1c0eb865d06f63a6c3808ff3106d0076025816b01b60cac0658479076605d45888461094e00746c2840e8197208c06587fb0f420d1c40a828707ea19a441d806d068704940af40cb83ae19741bd87030ece1c0437c87090a8e02bc058836903e6120456590250a260d1c2798f3f102e389c0b78d55100206ac06585cf0b963182195c0db0fae18041b0907f03ee07d419586290bc61c8c2f2833b0ff6059480d432b8c020d841958823065a07dc0fa865d1cae406c2898165067618e4724432b8c020d8483f832d015e02c43fa87fb1cae144c21683430ff105ae30081f1094a07d429a804d18e60cac0468839015e1464849862e809b129c25284a11f15012e0b5804d00961fba0b5c3570fbe02bc0fb81f303ea426c3f0816b0f920d1c3f18257188e31941778c6682d7426c3f0804d0fde0d5c3ef87a9015e07dc00d81f303ea060c04a80ad078a0cf43f1825717622eac1778bb2809b0d5c3ef87a9015e006c0fa834906ba1f8c056906d0f91012e3d487bf03a63de400b806f06ae1f7c05780b10f3a0da40f881e703ea12143e48351068e1f943f18ad71606095c384870316d231b460b81ab0daa035c025804d02da05ac144867d0d8a3fe2242c7a903a63de41ab87df015e02c41b4801b030602540568a5d078a0cf435b87e2878b060c30087e506c229ec83f87e886af02bc3d480b101b60da41ac835b069e0d143e487ef0fca1f8c83e8b2702ce1c2438086ff06ae0f143df8f7908f72b5c34043c5815e0da484d87190fc21f9c241903086af0ea41d9845b0fd10d3605787a9041a1eb2096c12d01b50be617c8750868713cc83b434190721edc1a18822865b073c3eb423587660f5a06dc0db046a20e206dc34d01b60d241ad835d10561ff440b88230f6e075c057834104ae18a405c86db0df6393c0b387d681b70d3406d834706b220f41ab882a850f02bc12b80b116061c046b582a70a7a14fc29b86f9065a1c0c3b386d50bce19740eb81e7045213cc2b585131d7e0a1c3038093096a398c7ab43578f6e208c3fe881703ae19741a040db8fae20f43db834d01b60d5c83f8345078a1c2421a834d10450f160e786b1078a1fd440f809508de37fa1e2c485012a29ec41b43579c5a0d8206dc82b0fae20f43db81cf01b60d1441180af086a1c243808d6b102e1fac0b390491a7a0d56785880c81b71edc06d801b015a1ff41aa836120fe1f5c00d84a5078a02bc058805d03ee005c0f984a103ea073c04a8baf176e2eb45de83db17760e741869099041a0bd43f287ef14621fa21aac36120fe1fdc3e9882d103a2adc414434d869e006c1a880ad067a1edc05781f50ffa205c83687d6868302bc12b8b1906f508d63b680db815e0d3429d87b7016208d406d8823107a40bc78685130a3202347dd87fc81b708d406d834d015e20f43eb835506821da43fe423581b608d41ab87d6846b1edc1a680db015e02c429d81f103ea208c3eb902f1e1a0d7c289808d18e61ff206dc7b7046a0d340e780db08f602543b8447b88f61ff206dc34d046a11ec34c81cf015e02c435780db0d2e35ac6c083530fea095c40846af812a1ff234cc0af0162198c70287fc88f7))) (q (q (ReplayFast.packedGroup 6 0x12243268487112e1cec23e83d1073e0f3c1ac90af05722c8c59d868705062c5215ccac904be08dc01286890d0a1a8c35f8ff915120a3c59e419981b2066456f425f84be2a4212dcae30712096c376425f959228840a8825f0c9a18fc17285db0572173c47842b985ca2bba143c57d05de115468e864884bf070c0da816084b7352c12cc025006608b402b420fa106255a038c70f0e6201c20f3c4c71fd9071e2158d4e8353070c24481b502c2225a08dc31d1ee903660e181b50352071c0ad80d9023612242d58896838f0e940d481c30c7e12240da864d02ba177c44b41a985ce036608d84690c8e18fc31383c901b1046e08d81c7035227ea0e3c4871416071c2358918838f121c0deca0b1225036608d80d9037a071c10781e684af11ac23689190a5a24520f3c1e708da095a0e3cb290836071a12bc48709162782107c3db082a083a0e3cb1d15ca071a107c421168228b458b41e7891624320dec1bd165a2b9459b81c7884e29ca0dec41b166d036608d81bd121e06a44fd852d0a66144c24389f313ee25bc22b848b13aa14e432881c706a60d244e189b1034238bc53b898507b6095406c41bd823606a44fd852d0a6619440e3848908fe121c2458a1312de0d4c1a4890f13aa27cc4f689f7138626c40b485391c12198c2f68a770e121c040d082550dfe1d344c2845d086203620d4c11b121e121c23789f2825302cc29c85191af5046e08d812915aa06a42118415150106a624381bd035227ca0dec35d13f506a609481c3036a068c32682db06120d1c1a88469037a046c0ce80a7091211fc2458887138626c44ea89ed133a23840e983630cba34a40b780b3026628ba0cfc02b1fbd05d6244848701e203e42068b40825b019400f412b8aee15ec2be8da715e904a60da811b038618fc244864d02ba03ea08dc63f0912193409282e701f7176c44b40db87e2275206cc2b90416288a065c64b0c7a153c2a5808f0bb502de1088f7b0f1e364c75340b58a4612a204bc527208d023e2d384a880bb22ac026c957089a252a025c9dd11ba13bc80b401d803a02bc0f9804d00960d3c1a28811011e07dc0f9830d2136304c40987c308962062025c04d003a1edc0f8801b03e607d4025809700ba0cf41a887cf015a28ac05b8ebc812f00740f881f303ea02d202ec04b003a02bc3db8229002e07c40f9805d011a09f4608820d2132423c84d80d70259017602e804b009a00740f8801b03e607d404b8347015a2e6c05bcbad0456412a04bc0af03e620443e1909b011f1cdc403405d803a1edc114801703e207cc0a3804f012d012e02680af0f6e02c402580db07b207dc0fa879f10061fcc2a08347067a12043e582f90fea29ec23781690cba10d4518808f012231fc38487030dfe1d9c22d8db9210e097c20f857b18ca04ac55f404d803a02bc3db81f1003607cc0fa805d009a060c056906d0196012402787c1041a02da065c1f5015e00743db804d003601740c180ad20da012c19383610452005c0f980cb041a2d9403789ef189e0c5c40040cb83ea02bc00e87b7009a006c02e8183015a41b4114801703e207cc3e08147012f01bc771404d80ba007405781f103e607d404b804d04ae02d66238c170456319a026c04d0f95025e00e87b700ba032c05780b103ae02d404680d90d361a7438382f11606025a065c0af03e207d4024804f019608341168de10f81032e0f881f3016f28f460840b580ba00740578229002e07cc0fa80b5188e2d9412b806f028e1cdc3e040b580ba00740578229002e07c40fa820d016a305c5af825700de051c3e040b5803a02bc10687b703ae0174025822903ee005c0fa822b06ea1c2438086f9016a01bc5b48b6b04ae0ca406540b5864e0dcc1b080af03e207d40a3909b024a1f0440782571efa389c0cf880b08d23b5202ec01d015e1edc058804b069e0d6417c805d0fba1f4421a87090d3a02d406c808d1f76144c29887d90a763f8c26a909e816b02bc0f9804f0f7a426c39b87cc80bb01741a7882280bb1edc1a7835905f20074057805d1f76144c84f84d50a6220e429d8fe280bb1edc1a7835905f2012c41e808d02ce007405787b701620da40f3865d086a285c51387090e02017423886b10d3a1be4340818701b2396c77980fb004600c4027825902361a843d1867080970d6c025801d045202bc00b81f103e607d41a4835d0f961f3c12b8c47182e083411680b70f99012e00e81f1003607cc0c1835b06a60d24056907d0096059c70987af0fe628ac05a8ebd175a1a6c11590748097007411480af002e07c40f981f506b60d2402587ab0f5e095c6238c17069a08b405bd09b00de2da2025c60106b60d4c1a4804b0d3a006c0c180ad003a08a4057801703e207cc0fa80b1016a41b405b8129182208343e08147009e04b60378b5e82530d6c30080970e0235ac05780b103e6032c151878104b614ec70787ff0a5a316a065c0af01621a741b481f703e6083411687c10fe20374186805d1d621fe205bcb9b1c4a2eb205ac0af0162006c0c180ad003a07c40f987f314563af43c2822d1759012e00d8183015a007405781f103e61c2402580b1012e3af404a81a9175a20441158374812f032c5a38375061e1f1a025c7090dfa02bc3d587b1016a1eba00ec0af003a012c3dd835306920d741ad87b10f5e1e9c3d581d102ce) (ReplayFast.packedGroup 6 0x3e647c087ed0f5b1eb444b453d846e32621a0c7e90fba1f4c1cf853d068209ec1048c1709fe0f2c3f347e98fa60e7c29e87e90683373413d87d30412155c06790a91842308c6088341183d14f613f87d3073e09ec3ee82090aae033c3f78acd188e14f41a083cb18d51fbe1d2839f1f3226a41ff84430fba07d403e801f0fdb225c0ef8fa28b8f343468585c686832ac41ed83408fcf304429e87e718411fa613d82091599140628087e780ee0f6c5378ab08fcb342400f82f102b91f8e1b784a90d360d347cf47e187b6295483483f68fbf402c46947dd874a03a23edc92f12820c4c4ae47d985ae0c222e3c4c30b8d12ee2798252833f12ec0cf45ef84f639643ec45218a4217bc39b47d9956a3b3452547d794ea01623eacc6719420a045dc47d39c520f4c71547d18966401a3e7c1d310b11f367d689748f970cf44fa47c98d360c223e3c69b1c691f0e0df81b102b91efe6bb8d3309491ef656187bb85c6057a3dcc01904e11ede28884a88f6b1eac12541c5838a29a23d9cb011ca616420e2c1c509ed1ec60308e328f5f24cc2f389588f5b3bd43d646598cb2283a2fbc5f706751eb677b8dda8f57131c1bd47a9858a0d823d3c2ad04951e962e28fc2898b131482b47a38a2211ca3cec6430f391e8620685348f3f375c2ec85bb044d09ce28682728f3b144434d479b8bfa3b02252cee1002105de16b833b02f605dc7e04339894a14d2139c33904e51e561c4840e8f130cec1b04785876e34623c1c6391ed91de633583748ee337541d347699e9206c43b4476d9e8e102a3b4cf69093a0dea08bc4af022d1cde34d82bc86e30dc41598d0f00821c1a398c041044918a600986288e470d841998e348e332104188885c8e1b0c444974707861a089237dcc33185e0f6c61846eb95ce170425446db9386234c22489c68d9711ac4e5464d932619344e742d385a63b4c19d46c182a205345ae46b784da12a2357c02313ad1a9e2e58bd08d47365c1eb46a1980e33ac20f8ce08d37170c2df84a88d332a9c42646978e521a1e0bc84648d03128c16a467d811e0baa338c29f015e0dc428482ad0c5d0cde19b808513e919561c484a88ca3185430e82bc8c9b0c6446946498a9a0d1c13b46478102033231fd0470bb1115e2e684568c633a143c6462f8c4e14d2316c20b00060d34181840d095118ae0508fc28c530054819419180fa06440564341a0de0fda0c8c07d031a064402183408c4f411c17a460789ea3e3a2f6d0471581175e0b881c88b5f040c00f403980723d4a2c7c6650bde189a2c6c53915ed0b3e6848d3484df0b3c137801e8aef3fd465d454182f2118a0e2c61506a903ae0d981c501d5122e394845e87ff18ec3258570851f053424540f981f20a3c21583ff0d4114fe4ca88c5153114f66348ca88a6f309c637827f1985140e25a8d4489e33b9465044e39a1a10fa250c0a1003d125632786410bb5021e0438a7d1e89021e53e875a8107021c041835689170bbc3c9411d8e521192038c0f9030a009c03886a1023907a627e81e889132e7461a818517bd121e0bd8177003d121633b84e088ff04846e9446d83be02fc0e4445d88e63e0212fc47104bd116e02180410391115e256862c886b02140e444318ef2408a216c5b90bbd00460088e82883700442714413802240ea206c0110a0510160088ec6813f004404f4401802222ca1fcc0111c8d0f160088fb4871300442c743858022413a1bdc01116ad0dd6008905886af0044696435580222b721a6c0110b190d060088d58865b004476f432b802236520c6c01103190ca60088782861b00446d242f980221e5217ac0111ae50bce0088d2685e3004468f42bd802219520e4c01103910ae65548f9a84bf19647bb425b83a2295c6e441eb83b22acc0ae41b59156318c4a541a9a08e176a0ccc01103e6184430c85271b6505d6014802717bd04ae1a485ac81b312541d74099824a0572008c0d915be0f3c0cc83a5002204ac20b80990c7e193457185d70b9627e2095c0110256036456f83c703320e8404c86510c7e12242458b17169a2ca421583db074a2b8c2b5855b13bd004609580d915be0f1c1e88199074202640da8b17169a29b45948b4107020f6c03a8ae5082629540d48a8b15f20e940ba8721004e07bc5718011006e1b020dac099033218fc32681b515ca0e945718a730bae172c21289f8836b04ac06c8adf078e0f440cc8049167a2c7451a8a6307b613f45018a55153e06d43878aad0ebe090c104827b1b0e1012095c0d915be0f1c04c8b37166a2c6c25884fd03d604ac59641eb81322cdc0cc83a1161610ac20b840501322cdc31f84890c9a13542e585d713e104ae0cc83a116160e04572841314fe04ac57983a503de2b8c1fc8d6f1539071e7998e728387418c35e41a98916275204cc0d915be2b540cc83a107a20f3c1e383a515c60e2458981a9013206d60cc8049146a2c745968b3d15620f6c6ec87128133066406c8adf074a2b541d083d1079e0f1c5718b130352026420c81b516162c542ad89f6836b066406c8adf074a2b541d083d1079e0f1c5718b130352026407c8385004e0e240f581c7006e1c5c00886a700ea0a3c57e41a98912122c5358a5914be298c2008a5283332884326863f0332176c0d441998332097c564815104b6070c0da816101b22b7c56a8237004a)) (q (ReplayFast.packedGroup 6 0x8723f8c5bb1161170e2e18e1a813f0e943f88d8d013e19ac1a78a37085a082417c8836813f0e841d287f10bba027c4138f9d00b60b942e488a7126e0b6c41a48a799422ee464c8c9f192a307425588a71a61209e1d287f10bba0b94037803d07420e9400e8827106d1fc63f883a500ba20a44988c83099524d66bb8f80926300f4498806e915b274c45689351279274e50c89d28fe31fc404f89af874a20a43bf8f1a93530b942ee4999994232644cac55b193d24de36d901d03691ea63d482ea924b23bc2248a00914f156c25c8e6f0d7d209e2dc805b1f023e746bb48038c9619142ca8a948b171a6c1854291893e13da0e3c8a7124a0c4449b409f8b16027c1a7827b07420e9474585dd1b1a0f3c2d585a70a560f2440180cf00c22c1c7ce835908ca016c81481c703e20a4417482df0222209a0e3c1c7036a1b6c18d8b25198208e461341c79772327c60e81c7192d200e00e806f100612a2482c5a71d8520de26581b4838f01d40e347cb97fa2f7236bca8715e2109466245ef8bde194219ccc57198208bc613409f874a027a075ca0d204d027e2c58a3b0b161fc419c90270dae03ac7ce8061013e082426583a100b606d204fceef1b52088c76e80bf013e0d8236bc7f1204e0ce42c58d771b5624fc3e585090dae023c7a890328f970e8410483c900de241441b803b00b642bc4cc81b48b171f2c2c583530fe20d3c53482091ac6409c4ca4999a02608bc13e8c468f97162c1a787ca92e30fc44d7496599fa327c2e58ca28f97162c3e583530fe240ac8138a69041225923e5cd770f9525963f8896512e23b446f789959c36249a4b8d08d1efd259667e8961a0963dfa4aecb011b763b0a4adcf81112d25064aa90a5128d24e654a83ec8f970d3c3e54935863e256a40cc0c71bbd17fe2ff830c8b170e9440c83a110520f2449a81f10b1608242958f9d00c2225c41385911fa124d649389319f3a1e4444b492f9e2a00f478980bf0569087610e84a8903335dc1d0806f007a24bc2c5820910321dfc64a8c4f1932319c28083c9192d206600e852b103124be037803d124f132c02e492199362ee464b8c9d00e22fd240cc69b1031242e18e8ed0920b329c62c8cb918e21404657482987421f4a3f8c3a51bce20a42728d77003a0e843f88ac1112d06467a4819084df07d413748fb836241ea240c1d1090123e64628e96901f18ec407476985561da2073c0bb01cd23c62e28b2a8f2f23146e0472f918a1e5a334c72f158d19663348ac6816b197c32c404b809602d246cc3f11bf50cde14a83368097012c00e48c59bf20072186c20b0619120e2418e9c91672cfc02d4403839a100a240c4811461107e20f8aa08f0f0a0c3c348b19f263baa42ec531105120f61908880907734bc10e8f8c8d6f3bac7c386b690732f746008283171920de60f8c211822308c2808c168f63139400e87b08237046c4c88317138920c6842882d9a4220ae23f87c290530e942b74335866a0baa40bc589102d20761848f931a151f7e3ef881c8f931f240f98304904f007c77b90a090470c7c47d47e38ace15a426387e2903f0c7418d88de8fbf1f7c18d8321139d207649d8957063e22aa40dcda308cd20667c98e3e8c9b27ac326481186222672406c94d124e24e2313c6270b4a1252405c2690539042e08581c88e5f000c1188a1e89cb13943974669800608ac54744e5874a13922ecc6690bb12026485831712091fe64988921062624d23e0c7f911b11c3638688b08edf1974599876e8883343422047b7901a1b423d8cdbf0f6d08b65ba8c57045a309a025c04b01523f52397cfb70095139671c804b89ca012c48d84f310111bae37582bc8a430dbc33385210ae11396114880b1022202427284c7103111b65a5846c89cb2044114880b04122a8c53084e5028e012c796872f05da1f040ef8f6b1c3a1f0c7cc87b1078a16bc18248178b0e0442404c81115a11396408880b0452202440b84e510332d2c6ce4817902208a440ac2090571204e8018b5e901313bc404481180d2202a407c1f30c861a6c17c480d8c861baa405c04b100e3dfa404c2290412132a403c4ef0fed2016091801e900700f42db47a38c861e8a400c96f12f2111c4b847ff8242007a397c96112d60c3c4b241c78052071a0b8c1710e5d0c36001830c8ffb0e5c1cc8696883b05e42304071883a01c23fdc1b70116342a3fcc941062a26623eecb7f19ce08ec61a404b80961f743fbc6691d1615ca3fac8ab12760c4449442f185e2049a12bc361058a38d20dec7f504ae06f23fac9fb0fea27ca15cc2b91af91fd62378257121d03967ee80e48fe70e142d6404b80961f7456847f19a1a3e0482b85bd016905ee045817102f60d823f7c5492029012e02583d31ed63e743ee8de70742110c44b47ed978e30b413e8c748fd3404c5cd47dd8fba0f4c025c04b0add014601280508fcf23fc47c831311f50cee1b082c506751e2616c87888fa72ba444b472f890e0d821fbc49f0b59012e277839f00950d061ed83f720d23d7a025c341195209ec3e987dd041230ac1ff8cbb161a155c06783a516f23e64012803508860f2c65883db07ee012c39781471fb50d061cf83408f5b0c8418d890a86830d043e987e71bfa345470c8013002a2ba40f987ac8fcf1f9c1a0446d83be11b46f147e78fba01f41d281f307fe) (ReplayFast.packedGroup 6 0x3ad47938f3706020c0c7c682bd031e0ca433687a88803152468781b116721f7a139c31500c2307465184b504e6017444b8f2d125e152456c8ca309ca25d46c78bf5084a23821b8c5490ad21414284840d0b8a0dc2139cc1d16da2b1c18a806109ca0074278904b0ace15a42848c991b221a6479e86eb189e09cc75a84c70f7e20ec82a437581ae1f8218ac31505ca01841ba84ef00c10eb6613823716e90dd656085b9057206d218ac06109de17720c0c0130302116a17dc69b060d0b560a8814d16b10b4e5218812858b2de45af828316a5096e2e985d50b561e82120c51911ed0756856850b0a1a0bca0a7cae91051041e08382d48203188481540618412018415c81d481cf1ff46d840618412053c030810113ca0a444ff81d5073e13dc6de84c316c6357c44b8ed71e9e3e047e88519075a06bc0738462829f075408083531b7a1f7c796406183aa19a40308101820220540ea41018202053c12d824111e60754477851904122de411b8c2a8203053c470824103aa040481186691f2a0bcc1e786d682033e5429a8507204e1a4447988ef11c2196c28c84d5073e0f9c46e85390aba1dac3b3810116623934476410191c21f1444d8fe9024e11c4305810105a6232a12dc241029e23cc477851903aa19a465088f311de146426a90230a8a14d43488f9505e6096c2dc9043081a237433585390ee6234a12dc8e111d2096c10483d3079e0bac61d892d1819096e6d1839f079e168c2b0414f8482075433484e904b60c6c0a78151029a0c5416282fb06ea2d6417482e11a5e20a44d388d113450dd62dc8fd30756176c2af866b139a264c28c8d2f05b21b0217dc31506360bec36082e71fa60eac1ba42c5a046151429a8f9505e6157c1ba85b90bb619ac4e189931a5e0b1c1628d2b057626ac7c88411166224221bac6db0cd60dd4200425b9b1e0b9c12d8d8e85f7229c28c89fb0892281212dc3ab0ef213a412084d503aa08241cf825b15d2217212dc8a704b61124502851919da108420b8ce919c62b3c23c8fc884b727ec4f6851917023344027842b110e338c3888fc9208a1a7a120c2410e7616ec0ea825b203a0d4c469425b8e7616e412088e90b76230c09988ef0c8616ac3d7903d08d20d741a4835311363ebc46588d302ce198c7f7825b05f6044c15d820905d51ebe12087c50e7616d429390ac8ef30904348820907a6412a34fc9d5138614e46fa45a3884240b2120c1d50e7616e42dd8241062a10064ce84491341090639d85b9114e190c2d584d503aa168c81e846906ba0d241a98faf0db6198c7f787050d9a1004089814b18162e0c12084250506243c7ec89b088031004487825b13611006224840104b626ca2d1c73b0b6a363c293835d0a3a42b22cec5a3091e16722b0ccd3085633922afc9d10ef2269a1efc5611aca0f7a0eac05d03aa157c2ee81b50b72177c335817d0fe9157e26a81d5115605440a787eb127a219c0da85b90e7625642af80cb2085157e4aa8941128e350c34f855e8c1b146432d8e9483ab25442ee85970b5606d42dc85df0cd62554455894b12b224ec28c81d51fde1c0c3b787670f5e1834238834711f925464a880cf12aa1fac1cf81b50b72016c39d8f81036e06fc4ac8afb0a32250466f83c907a61a44045495190ce24f63f5839f036a16e402d8f81035e039a49bc3cb07cd24be4cd8d148d4f1a9c5ea49278b12364a488ca951f51234628c8b6290bb3cb4414cd051e0a016a3dfcd2b1a0a10f421f84cf1e09157e28c855e8f3b266c10f8eaf0442050c82b474b817e3da2317c3e707d2192c75b460f952a0f9a2a2c4a30a691276507846391260fc44f3444b88c61274223844b11c1127646b84491389118e4e488d1089a2702200c9110892226a1fdc49d1b52183a196c4e90c5d07a632d89fa838b0e4c3a540e3927a327a04fc17908cd00ee1d2803a80c327fc0e2861d0a6900ee01d81e900c2027c071837e80c307a401d8061013e0e842ee83d11b1a13942d383d3079602843f884010b722a5c02d41c98e52118a09fc55b198500fe2ad8c0080770cb41a7813f013e01bc01d81e91a0200fc02d832d10ba0f4c200418f832a063c0e4432d813e07a449887be827f07a404f803d00de038c1bf809f007a01bc05481e9013e00f403780e101c6139478a8e8b1b1a1c1c33283fb1e2624bc6a88691065a04fc200c9371332229a1fdc1e9007a027c03780e101c607cc20084a083d3027c49381e901521e720f4c1e9124e0e843e98d631e2507a604f8927074207a405484e50412132c3e9877f193e326464a8c4f07f60f4c65043fb8ab629444a8875508520fea0f4c09f124e02a40f98545013e249c07080e300c20824414877f125e36a464f8c1d00fa127425b84af003e0f4c13b83cb065a041c6508327192e326c0f48c86924f249c04f806f007635dc00e83a1135e0f2c1e9829312b6225c321864b0b7a14447e849af86d61efc04f4927813e0f4c493885d135d249e037803d0f3b0824493410b8c961e72083c107021524f62ad8ca08a8b0dbc51244d38096151426949318c9e19042ef4925881a184429a48a7924a27da41bce0119810d2e299829d06963d8a17bc3e905ee0f9a383c3750e0d09e61f483e71d9e06c40df8278904f2594768463f8cca18fa39bc36f0e6d1f0676d8ece8e1b1c343e0421d84ce))))) (q (q (q (ReplayFast.packedGroup 6 0x213446e83f111dd15562aa82bc8db7031485346cb83a6291a2aac30d0aa91ade0458d0c8d3f1adc34f45ff8bfe088a338c63b0ce11ade235888f13c2278c503469f8d96274233cc91908d6244a338c6430c961baa32acd171f99194648a885907e22432316c6430c96193c3754627863a22721c4c81f137e0c841c445ef846e08f462045c5921e025444345a38e52119a2c6c58d0fcd046e08d880c8b1b202418e830f120d0c4e4e1899d062627e22b4cb31155e12a22b1cd09008d158634d8e1e886b092c0164081810210d21ccc0a31a1109ce1cc82728abf267c18889c486330c6418f89908abb1974399453d8e322182290c29905d5143e5c680d717f514366008bef05022e32282c1bf0ff513164378873063e210a0bbc17706c111b60e7884c840b12cc3a4820487330e6418d883c8733212418e88508713207c4674375910e2234223889086e3152440c435585ce057a196c3591f910c9600c8dde85ab10544f64181802a0602169cb7d0296301203fc3250dea080a030c2d51b1d00b6030815f00fe0884016425792ca255a110c2e70bb900b6030815f00fe00b44ab82e712c9063609d8ae920ae089203fc06103f6376c030822106e201fc0c682f303f6057c00e82e707563464283832c831b01fc1b8822100c2057c17981fb1b12095c4f78e37003a063416981d902c20f2432942d3803a06341738fd307560cb42938788831b142434890470cca176c49283550b4901fe104802d031a01fc16942f59fc2158a03fc06103f6376c030822106ea007417a801d015a032c03f4375831a082401682d304af01840fd8ddb00c2007412b82f583b2028c7ff4257805a0dc44a08061044227bc26a8374831b01840fd81f504ae07647ff8089073201840af81fb05ea06341b88209005a25042bb891a84af018417a822113de0dc40fa802d071211b4854850f1d4a154c82384c70c4e095c3e0446d80c200b4110837105ea07ec1c48399873e0fa21c4c9ef09aa25041bac95511fa24ec2c6894686e313bc11042f3836607040b04221805a0bcc11084f709861304534820907a617bc48d42f3805a083c03082210ace15a409d8d67098a06cc272801d0096148c179422180c2057c0168221041e0b6469742d398e6246a110c2d304420824016891b2012413217ac1f503f638dc6ce807d1a110b4e16982f4869b0d3410742f580c20bd41a6cdcb09ed0b4e16982f4831b07d403e8f311a12063217ac02d041d0b4e0308d6703660b4c27381f50a1215a42b384a905e70e243db42d382760ffc1cf8442844301840168d69041d07ee0d88dae837b38f443440538732011a016c81500c2057c28286690a7a131c5a5816103b206f4277802d03f616ec029865104ad07ee26381f31a2a08843388302805b141403086690a7a131c0de8b4b02c207640f9815f005a16ec02982f504ad014e6e882e1075500b628280611b1219a429e84c708da06f45a5816103b215745a4802d03e608240a38d1503f60884181841b08b6259c4b1830f194230745b68ca31b2212c402942218756169c6c941fb8a7a34540308d890cd2131c23681bd09de15740228b4b00b605840ec8b49002a004c0f9820909e231cc75a82ad05e633ec3e0845b03f60884332849d069a30ac1698605078e0eb21a6c23705062de2169cc2b0a320dd2110c1fb0a1a0af43ca82d3208e180427c8221046e383c5bc422196be307c6128c2101ae105c44141fb96a608dc5cd41bd8a7a36f4030853d098e2d2c0f981bd0a9236fc7c48220837b157473a80610a7a131c5a5816103b23624334846d1692004c01681b103e614841b881bd0436148c3f141bd879e15a426382090cd2345418188f913ea14341c2834d07123be440083cf0aae14b40fd81bd075907ee60e8bb9192e328c6438c9b193a07ec03a85a30cf11486030853d098e2d2c0b081d91b1219a4236855d169201140f985050abe2ba440082090a4231ca2afc55d0aae018429e84c7169605840ec8d890cd211b45a48045002607cc0af82090a0a157c1ff8f811001157e27882e7023633ec21083ad078e116c1ba823716e22de45018b5286eb2d7c5cd8c2b183e0dd4610455d80c214f42638b4b02c206c40f990531c3215746e8855f124e0eaa2afc5bb098e07cc35b8d0e8abb14f426384f70a7a38648298061098e2d2c0b081b10aba152426381f30ad223e431685bf1c691576030853d098e2d2c0b081b11c321524687905303b207cc282852187fe1484391453d84124242286cd471b2e265c1e383891df1141640a806103c2058409b8d570412414c84840618a0a018440a891a8a0b082428284e900c20e7c48d9091029e42ba282c0611efd0dc63ce83710f7d12860648e1888b7308c29e8b72880336f48484329894203a218ac55b09c10b4e79083d684e72104434831f10c101861048061062a0ae402e4061841201820c8cd91193101861398191062a018416988968607131c58f42d3898e1efc2c3820b000624bc1b8872b0bc109ce18a909100b9064618a806104e6064402e88970cd20b4c27387bf125e0dc4639830310760ca2181cc7305a60c0c49743718a92139400e856906e21952194c77f20aa3bb2181c26d0606171410d88b0860742543bf419184e60c5403084e500ba225c33482d309ce1efc497854915b21004155819105d6) (q (ReplayFast.packedGroup 6 0x17c472047dd87ce34641d08e208f6b081c3bf476f849a00ea0c5c2291025034e0d280d303151d0672885d10b9e3112390c25300591c4603088e08e1b165c2ee46eb91061ba601d802c8dcf01ac01646b7910600b202fc06900be00ea359c0691c5200ec074469f81960fb21b5c36b06de1dfa2cdc3ab0981146e7628b26852b0a5434844d79eba22da24dc4b10dce1ba4077876309361dd428d84d70b351a062078da3021205721cdc39b08850a660dc82988ceb18ec747465384fa2e5231cc07d1cfd033630e8615019917fe0118da08bdf0e0401a86748b8712c42558cc88b7f04d47434161860a170c71a406980d205820efc3d10dad05860ef8f9902c115b664c8cb9046631522b3ca331a5d15563da82528a7b25ec23889008a6717bc3ee44458c5a1112237c3050612133c6f1446d9c76328220ec6430c72249215ac10b1c6906166738c09030a2f420e9c3330d023d820d1c7410346074c43f4299837e044436d421588de254a0e6c1cd08d9070e810856c83471d044694037806e15f435c41939f8e30a208fc59912f5033629386ea816b0e44307408b90fe1c444e6407980f20332038c53303460a6400e808b09ea17740388215120901c614c81a31d96022c27a8e8b023e0f241f3801d0bba094c1e78d8d00ce1a1c498824d0b9208a414d829504f6144c2959047016a1554814866b011e01c425b8a85093a1a7c6138889198101c61738070816b1adc459408b8346022c05a82e70f1902d61e4808b05360a5400e834f05ce0b6c29583cf1e7621bc326892080e32efc6568bfb00e232da045c531034608a414d8295053209ec00e83c91d9614f40e1806d02be36240fd825302260f3c1f4808b09da3ffc08e8ed1093a072c0c980b50a5619442398a850a0a3d9c5a841c38532068c76583c904520a6c14a827b03862f1c6cd8c75196630b47af8029056a1c820e1c27b05320a5414d81a3045214c41e48ecb0a7a10745dc8c67192a307464b84b500520f6c0e1453d98462efc65e8c99194a12d401485cf04021b1435f868b0cee2cec5b983a5149e32e2292ced10a0b12742cc8a84883b173c1a7864d1da20d9e80c8896869b36240fd808a856b1b1c0fe41c782ce1aca0d1c1a3074a068c15a84e905360a5414c801d069a14ac76184e909de09ec00e81c7011e0eac1b38941208606d40af81210f090d9e64c8c2316e62efc62a802903fa352c591434d83460ad4274829505320074848852b1d86071e04783ab038d0ad60d182950532007415a83670a620d321b3c01d05320a540d1805d056b1004848852509ce159c25481c7838e16fc18141c7838e0c0c68781bf1f11071e7d38d14834714cc00e8367038e00ec295806505360a541d083c91d1624c42ee808f0b6e194c16d81a3119e06c415a43df9972308c11c8c9886cf0d141a781c700760194298829b052a0a6400e866f06ce0f24329825705ce16b40d181ad0362022c78443678a5600ec032865909960e841e483cf031a0f7c41583671a1d0f7e78985ff0f8e24b420e43679b263e1c15a41c7838e0d9c110815e86cf071c14c82b905360a5400e815f1b1207ec09083c90ca6022c44d41c786b20a6415c853105360a54289835b069e0d14439859705b60b9c1d383871a261dbc2828e8b20220acc495870d0a7a196c03083df114a228c44a889f1142071c41f81670bce14ec05883670722253a282c5130536165c3b783c9052a00743bf852b0a091dbe0c8885510d6217c43081d10bce1dba439c5310532177443948dba0722dea468c0652161016e35b805a861b0c3411348cf8b7620f2465c9711375085627682150499230e1fb8f3b0b4522763f38cb69137257410746478556191a12cc14b04b1224e80e8c7c8bdf17bc5c3823916c1217642e8a84911f11c4328488d8d16003402b4889895e28a426f488389ea1772425c8db11c60fc4425481b93b222241f889fc8253196c09440b7918a02da3b4c0c91cf516be0dc87688a1701ac7db42af8a160aba1f0c1f70b5d05ee009817a86cb0d941f047a38e52206a35cc3810d71192632587a2890719247d940f9883203e2094c3f102510d9e1b3848290f3269480446798cf2243a439c40100b90b3630783e9059a1b6a3bcced10ef22a123c2c3950f09162e2e78ed08a0b14142c5450199aa333463d850118bd0e561ca87b690e325dc43883f112d91ade0db81bf0d6d21be34d883c90bb1944238849c9093409c2a288f8908336644a0483d8a0a0c2241dc14d02a22d6a157c2af1ed120a624f85bf1f3d207e6e988159b26343a316c63b0c59204e01d82b88803100415c480d8d362cba18bc31d062e21e2404c65302c1153e1c9854f07cd164e2c9810f0ff91cae1f58eaf0e5501c60388cb48ffb1b6c3fdca951a311fae3f5802700562e8a3f5cbe500522e4a3f3cb7501ae2f023f1cb7b0f8b40e465e47bf820a138a3dbc6db07d91ebe5eb8c3d1e6a32020bcc1790b4511067d68fc908811e1600f86db0f0901ae035879580d200ea3c4c0d71d6511ce2398eac8ef3113437a42799ec609e22b1c563003d1dae3b588868ee728442358a088ed7224c235888e8e9327e4399c91708e22842395c3e907ce032480047239b462b3c24f811c85630acc39782b10c9619146e981031fad1c666118cb904762dca0e1c1c304011c461f889bc8deb) (ReplayFast.packedGroup 6 0x17741718c830dae00da09fc1c50ff5046e0788229007601a42b78071041103c60788c15047a08c462c40f196ca2ddc1198c1481c3000c2ea85d309d610342d287a081833d2c6958dd4817f3b3c85482ae817b1e1c732836c817709fc36c4055848a36f201bc11b129a267c3198986800f029c003829705ae015405d8297006d02ee14b820905ca02f407080bf037e20d483884f50b5e1e7c80f866502ed01560d8837f006f01a47bf4007819e02fc06080e104f609bc0f88ef7006e04fc05d80071baa1e947574007819e02fc070827b04de07c477b8037027e06fc0d882c708de0b8c11481bf019e02fc070827b04de07c477b8037027e37ac163883505da0b94003807700aa2ddc25c8b6e80ef32e425c8ca480ab033c03b8cc917fe329c647802308aa00d402a407780d2139425c8ca9192a32ac5fb855b0292173447a40079bd601dc27c80f103de124c6448c8f191a001c5b540f1837603c45bc8b7316de2dec5b585c314a20e0433f40f1836632ec6528c99197a2fec2e180f08377331c66488c517fe329c64785c308aa0e0435d41b38366170c2568cca8367001c6548c9517ee156c0a487d6800f001c6508ccb180203c60a485cd0bfd001e2ad871515261d5401180ef1806001c5f940778a3e03c403b413f80060b946f580f1036206e410485af06f63d2c11484b705c60b5c03bc07716f22ddc5b98b6f16f62dac5b485c309fe0e0452881ef0cfd01de03b8cb91976329464c8c8d197a31e463685c309fe0e0433f890c80ef0f2c1e8813f195e2ffc6538c7100ee008c0f685ee827f06cc2ad8b8b027e32846658c011952109c35741b3837606cc6338c950682325a0ddcccb180232a4256888c8367170c38a87d70eaa05243398bf903762fda01bc26f05ca09c413781f11dee09ec07080c100d21e3c104822904a241c41cf83cb06320dbc01b8c5316e206cc645436f9956366c62e836f192500de24a80370962115a24acb73191a06cc62a4037806e115e6548c9118b60f6c1b7c2ef0ca900de27e836f16de2dac5b283db097a07bc01b436f86de31441ed81510b9e237a1b7c36f036632221b7c3db15621c5c389868d0e3a002459d431996da32646508c87189e328c64a8c971ffa07bc2be84bd09621ae216ec2dd0632238216ec55f11c909c616b826f84f60384016824b04f60b740df85af04de34bc41a8069112d09be05f827b05ba1d2c05d85af04e202f4137436b896612bc66342dd81c20b74179c27b00590b76070825301c20f2c1258003017e02ec0d881b903e61eac0858fc2838308a43f784ca82b3111c6ba4003958e115c570849506d6000c0ac8a708007115c57083a5143e12542bd8aeb00060dbc16e82f3158a06ce2e7815105de231a0acc57b15d6173c22b8ae1092a044c1b781c1074a06cc0ac8a1f0292000c46382ef1225125624a857b88ae2b84001836f0c8219642bd83a5143e0bcc0a888a105de0b6c562457b88ae2b8427a857a8c83115c570857b0006082c1b783a505be19a450f82f3158a05441779071114115ee22b8ae105ca0dae001820b074a092c179836a88af115c56282db08ae2b1416c8a711e722b6c57584ad0b9a15ec3be86c720ba1b8a22bc45705ce190222bc4570005190600182ef0c8229c222bc45715d5190626a81c10c8206cc1b7864f0bbe05742e8814d118d244e16b8ac4921b173411e8a4e920f1b6c1f44905978a035c65d48cd85da28e2037c06b00dd2316664857d191d1ae61ed84fd0d711ad61b486b5168922360118a92907b20ac15b481f893e3e1c1124815806a23323d9c56f1da118c601585031e3a22343624051846e3c72006cf1d001a01422d0c0f70afa1682253c4a3094d17b642f85ec872b304c4824017802e0e522e0c4f50c610e6e2e0839a8c8f010432342cd844a127c0f98815043d07de0fb82cc880308a4200451d9f2620f2220c51d0881129e25387b28e6b231440f459383ee164a10ec1f50439195632a8734920b16ec7e148ff87fe3ab247cce031c0d05ae32d816a91df08a401d48ed96ee035c65c453d8a7a25ba474c0710a6911ae542849d08d61dac4f083f1140d238e1758f271e6d23762ad83db1a760fcc3b048cd80ea008406b80d91cd1232655e8d9f164522ce11e85d102a23682393ce711a6d0fce39383f28f0f12bc2ad8d1b0f0d22960dc81b103390e3678190aa81b31c3c339803507b603641c64731837e0c2439844459a1a11122f8cdd5060d05060a083048a9b15342f842fb9b7a27fc17d4823904623fa44fc3d11985226e42f85708f97309c5e0828319851ede2858070826f04dc3c6889f0bba057c17281d91cee17241ef8cb918462fec015819f1eb2315425b8da8826f1e3444f85dd02be0b94034801d03b2057409a813b026e3a2c73b88a307423e0c3db889b15660f3c54284cb1e26377c43887cb09e208e46b848a3803a1e144a0489f874a0d0a44dc069003a0e62157c3e7055e0fa2444c3cf0add093e127802c90e730dc2ad8c3290d7089424f8106864321ac18d8321135921ae466831d1191218661f841917d11c1e16488288af715ec4b946939b1a3a2c38343b19a621b1434986bd0e1e00a427e80750762383c04e84531519217e27984e500e221561d2802c8ce319c421e483f896a009411b8202902707c413282d104390ff61fe88968be3))) (q (q (ReplayFast.packedGroup 6 0x23412581f9000e03b40c481cb112e01a4272818104aa3dfc7d58ed711f20a120fbc0a910a906d602380a9024f0e9435b40ad8e46118203cca85089a3b42023c04709ea13b427980ad06b20f2c1ad801d03ee0e941e880791b1204741198cb7198a162c64e4079873e0074056829b05260f2c0528181008e13d444b4047815a0d641e5834f05260a5c1ad829b003a07dc1d2839f07a2029403c81270302011c277815f036a229c6af822d08c6223c5424047873e0074056829b05260d641e580a50302049c1d281f7052e0d3c1e8807906b60ac46848e21008e083c6af822d04661a1c36b8ec915090ac61cf801d015a0a6c14983cb014a225c0c0c6491f01049e1cf80ad05360a4c1e580a5003a049c00f90530fe22ba416382b5112d049e1cf83a5098e07dc056829b06b20a5c149834f07960f440528079068a0074020812702be053c0f281810e52117c49682ea824f0e7c26380ad05360a4c1e580a5003a36f41ff8ec91be23e043d88d151f0e225a03cc01d05b201e40939065056a066e181900d0a92166a093d0530216056a03cc01d0562049c00a812100f207941784127803e049c68481fb008d063e8298e1910320dc439a8f85098102b61d2802d015a066c1a3835106ba00740fb83a509e613d433782dd00fa3ad45418483094609d42e3818f0c8e133216ec3cb003a02b40cd8ee109da04741e9819705ba02b40cd83a5099902b61e583a5015a0f4c1e8837310aa13342ba84ed1c222d24770801d0bb21e3418c45d985b2049c2fb82b506c2089c5338ad885bb091427a82dd05d50dce1e883d30aea0f2c77081f7074a00b41a98373003a08a427984ed023a08cc26682450a6e21c467a8cdd19e62e1461e85cf096200940a8807e899b092c17187bd0633018436b88e085bb0e7c16c8ffb0f1a225c324843c83ef0b74266801d073e0f2c1f381f7120e0fa43078803037206fc7f842dd873e0e94171829705ae00b4441878d1bd60f2c31782f707a60c641e886d705b909e67678278899b0e7c54d42678d9203bc50a8eba818f13cc063802d0bc218ec192882d210a131c2a4862909ca007426640c7864a178431d8549105a131c2ec80c704ce38d22ecc4f30bc219b42ec8bd910f1176619285e10c7613cc5ec84e50bb218d40fd8d211be23414756829303220dd231ac8310649176619285e10c7615240638e351c3e131c133c5d90f8637c413282670a92031c272801d05a212a2192c4f30bc219b431d8bd90a9213941cf8635007600b431b8013064918de01d801d1f021a640c8877f018e22c231ac5e117b20e7c31d854909ca007456c895a8bc3217c2f0463382ce06ac37e83308c6321a4440830f10f5186e30c82748c273e343e4457390be15ca2f8c89b0ae513367c3882b116212a41368df085fb08343c0863505f90e76697839d099a17c22ffc2e50619085e44987f48283085c0a045c180da13d42e0825287f306b482040c3818600f40f084ad02ba42146d48135093e0d4c1a78ded1eaa0fdc33583f88187055401e82d90186058410f40c3807a01a400e87ff05b2055401e81e10102030c75582cc84fb32145ed827d188512b60f08e76847712b411d8630892f172c01585031eb21b0c24b8753153917be4a18949088e25122ecc1031bbd175e02080788bab029440545d388f61c022d7c6c3093219ea245c3b9091516961da860e8b0b139400e8dbe815f0a7c0578d928b073a8c576439987320572186c24d04a600f4186457b95ae1ad22b6cad71e1d06ae56b81aa8abf2b5c31b455595ae1d421f0cad70e99067630d861304e905de0bb90ae82b70f8440e4063956607640ad819d0372018a156c2ad0075147e01684f50e4113fe1a8890089d738140d2901a8997063c1b041199ea2046225ed0a314390db630c852706da12a2075c4cf01d51296278819119422db460e84b3073e235401a8c9481b301d406c428380262342102c2830409018e034801d00c6046a24ac13b0235124e1d38eaf006d11be03683a688af020c82d44559be608ca216c5a90f2d107640888e08837218420a842317cd104e67b8c0d1805041e3768025161d000e0018106881b000c43542f180060bc2041c003010502060018080880b000c33843f980061a4a066c00301990f16001855484b7000c12d4181800606021c2c0030839063e001818e8703000c3f9437f80061f921bdc0030f550dbe00184a48023000c008436d8006104a1abc00308090d0600183f88657000c1e242bd80060e12157c00306f50ab6001835684ff000c195427580060af2138c06b127d09be13782e504a509be13784f5000609bc27985ad0b06161450d807d05260b9454182750f4e0cf433782bc84df0a4c01641d58b4e07520fac003055a106a0f6c29303d9075600181f503a908ce33c8ee9141627ca0f6c1f503da02660ec8399013107b603485748333000c0cc41c593de37442dd82db03da17640e241ed89de07166e882d90b7604e43ec82db026e1cec3d441bb831604b415c41b38b5212a20bbc4f50859046e00181d90bad03c67118e5a806f132c01b822901e200ec08d8e8b1079046e17280371d4a08a4078803b00d2082403889650f6615b201bc2e512ca15b408d822901e200ec17285dd074201a400e8037078e3b441f481b10b7e1b6a01bc22901e200ec16b892305ca) (ReplayFast.packedGroup 6 0x7f41e38be3004e2e820fec8a7134604dc3c686810ca225040f08489061e022a0f3c02b17ea00a45a785c907420e943f58b8f172e12e411c84af09be1d543ae86730d8e34441ed8b91079220e40ff419f8002049c0ac819b022e10ac255855b097213741c7419b9752009c5f6415997ce009c5d2412797d6009c5d34117973e009c5f041079c3240042b5405f802634cc02f8ee104fd040e64b8f5f18cd03d6330865f12d103ce32e83e3204903be757900d07d903861f389070206200a068c4850ec101fe18789a280ef042c28e4051806e250400240338c1e0fa42c38589053100c61f88a00805f194408a86f4801f3a2c2db400d824e1772002c005197a0b94006800505b632f2006cc23001e003465c8005197a07f45fd8ad3191a03dc0198c5503e601dc5b9871900a2052c37681170846106408386bd0d8a32dc65a8ca50d9e03bc34583d10b0e13447578d05143a01645df84a9053e0bb40058031005e073c04a84f904ba0afc16085eb0c6501de61181fd17f601dc2118cb707a20f3c1e38bbf197615dc1d88cac80ef003c6118c8d0076051c0fe8bfb001a32e41ef8d7480a3308c0068cb903fa2fec5b98719211500ce64681fd17f6003465c802b045e1cfc362868b006609645b9403383fa2fec0068cb9033e00ac117873f0d7a19cc00783a1007632940a381591a9d003e006800f049a003c62a8005197a07f45fd8c9905be00ca007c005197a07f45fd800f0486326416f80e0801f308c00781fd17f600ac114800d19720e8403b8c990ba23d62007c253001b086c00681fd17f632640028cbd00920b6c070400d800a32f417281fd17f60e945b98023005a09ec64c8c2308b63c1c362868b16761c7a002c19b001a00141d283de800b07f45fd819b184600ac64c814d096a173c20f8cb50b2e0bac15d842515a6140c03f8f1d0d7a1b14361800f01ea03cc36786a50ea61bdc002859d0b3e0c8c28d81d1164e12642bc82ed0e0a1c2447186f1035631b417f82a104c100360fe8bfb193205342e7819b184612d401584250b2e2b4c5b9845b03ce003441f805100fe32e436286c301ea03cc0eb80a10d4a1d4c5df80050b3a03442e98b2683cf052c212823a833707f45fd81e716e6008c1018c55193205342cb82d7191a03843c58793005a32e4176828d0335079e1018c55048600f40fe81e70f862fec1d2820919720b5c1468c8d119a0b32101c1fd17f63264212822316e60e9465c82870405088e0fe8bfb1932008c147820385ae32320fec2e303fa0f7c1018c23197212bc1738cbd0b960b646468f190efa1ddc36386770dda293c5b983a11949080e1018cb708420b9c65e4203878e32b41e7820284370e945b941fd85ce32f46118c99074a2dcc1cf81fd1dfd080e65d8c2307a22efc2bb83b083fb00d465241f78b9a392a070c1f718462dcc011822901c2080c6a240e1991a00cc62a81f316e607dc129811309e6308c01180f7045212cc25a8cbb197a086c36281fd04f603844dc902a8437308c0a486a50c4a108c1e78cb684071b143458b3b1d9632920fbc03318aa09146468cb916e61e2c1728cbc8067323407b822905de07dc5b98023029200cc1338f4083ef082c0fb83a5049907de64c8c8d049232e411482ef029a17441d08323194a401437941e780d637a20d6c83b05a50666308861a831f12d43c4413da1022422087c21b1025011e842815f0e22011c09e8203031e043c1e886a0831f00540f3804705d504f6023801520a608a484281e704061294175810f079e1a82023c13d002a414c2638227210a079c00c804303e6011c0fb818f0946205c0d681b9090e09dc687863d0b5235740b8418f808e0054829908503ce08a427a84a5033216b20a2c35b0b59011e0238bf4827b00548298bf51c52011e1e884231939010e09e90851f3205140238043027a414c84281e703ee09c209ec14504da0c0409e824505d504f609e8dbd00860a6a09ec14504e209b402184c709ea3864112813d06020bac409818e8407108c5fa4145874a09c402181bf035e06dc0a283010b12414c1bd8fb9085a16b20a2c3a504e209ec1368bf5008606bc0db84c704060abc11182ed028a04f411482451f062db46438c1d1936008c45a81fc84070e94136822d0562091460e822917ea2db401184f500c2080a158c3a504da2fd41168043098e08940a2813d073e3e0c19280611f323b3c64c8c9b0832212a138c04304e20a6e2798285818e3862138cdeb045a09c428f8247848e00ea138c26d17ea08b46de8229048e018460e802b04072db41cf8c95006a3dcc34186850ce61afc101848d071e10a444b426d808608b407f826d04e238640f9802d003e09940c7426d848e0914116804303e613d427980ff035e06dc44b8145078a0e7c00f8f991df632641428405094609b439a4285887611041ae8f3b093a2a147688599194508b62638147169608a41228247045a2db460e8ca3004a12d410186c50d160e7c7b98c94845b131c5a5824706a907de1148071094906f60578d0e836b023c3ff85dd0746057a02bc02b1482015a0c4c00701d906061c28619057a0db2060cdd5086e0302054c3f113b5029e0de83170c6102861cf83a5008e0f2c1e883d30152028405381b503ee3a0403484ed1f4204740c48245112e0ff427181811f92238a0c4cfa100d2)) (q (ReplayFast.packedGroup 6 0x34620d3c28713da04cc1d983b713e61ffc0b4878d0af6252a0b5c0cb002e3b3c1f58393076e0ed40da40df868e243c4fb81291386198c443816b130a0d144b78e0509d6037c059804913aa069c22a416b9386198c1a3890f110e02c4702834512dd04a6094834f12dd04a6822890f110e00744fb81a901b6032c094898506a627ec30689f304fe0ecc74c846902d60cf44d841a9a08a1714487888713de23840d4866b13ee07a42dd899d0252261429d80b10d963a7c4a582b513f504a682285c5121e221c4f788e1035227dc1a989fb0c1a27cc0948df313a907a600e873b03d227ec3068519025227cc73089d504fe09d2164c8871d2225ba13ac9850aa609d204bc0970e750206195808105390ad627a8a3a851303143ff87c2850f04ec2274031888e00c2123c62101f5087e235849d0dea022c7688505115d07361c880fa835f1da41c641a9839a1f3a0d3c5ab06b61ada080c5590c061552077c7c10083087c02080ee814b1edc05283d681ff0a443db801d06a604046ae863b0c7a19ac3369027034e0b9c16c81a9035e0a1c1e18309048e03fc3c282c0850f06a41d281a902023574335866d06a61edc81381a705ce06bc01d806705c61dbc11381011aba19ac33681a705ce06a414883c907420fbc16041af9a0601b427b8da904ad06a63db81a90059069e08083530f6e357433685450cd6069c3c684ad0b7e08248158f54834f0d4c3db81011aba19b4335902b0f6e0d4c0808d5d0cda069c29a85070f6e1ba40d481011aba19b4335829107420bdc16041ad9ff6104a0d3c7b70dd20e940d441018f6e078408081a705ce1baa0d3c1e10f6e1ba40d483a506a607843db86e90352040419e837d034e409c0d682e300ce0a4412681af044e3a8c16041af8f6e1ba40338291056a0b020d3c1e10f6e1ba40d4810105c6019c0d78291003a217c72a8de5034e09347c48fb0835b0b9c08041a78cda069a080c7b703c21ba40d881af06a60a4400e81ad02020a1c33681a70f0637941728f8906190a1e080902b070a21243358a370bfd06b63db81e10dd206a437583a5079e0a220cbc1970f9906a61a981a907920f4c1e782c9035a0a1a164c85f059106b63db8fa10a6a1514811869105920e7c15981ac850f1edc1e980e9079e0f240d4824b0976094c7658431205603ec29a85450d223e8416982530496131c25d8351050d0b4e0f08808850f03a47d08229050e08cc44e87790f5d0a1e245811d0d0e3f240dc8fbf066906b62768fa10f7a09141718351067a1cbc0d68233023a1a1c7a381b900a506b6074889d050e01e40d642c98f6e1c8417182e505131b5c12c41a99f4206a429586b705ca147a0d4c289020206a2144c66b051106a633581a88583209c00242bf8f2a3ab449a4101852201c427a84f302010af644c8627112900460dc81b10f8600420f5c12503d50ad6035801d07422bec45882d10b4a1a6a159c4a30a0e183a018c89700d20dd401889dc84ff17d42fc827e85630194034801d1a1241e2157c1c5005a01941578e8b056620ac16642af805a071484282af07560aca157c4e9005a071400e882b07f6023a0b0c1611e250a862ad8004853708ec7e8429187a61aca09fc13f12710a3e027831b16d903ee00e83c907d20f9c30780c50c9618f400e8769003e164407d83e9037e06c40ae88fb01c1090647a824111710a2682385de850f213c4298843108e05ac4224097812e36da141c6d11e520e7c780427fa15a363213bc069024a076400e839884e30d64092800302bd099e00c87be84c312ec01641dd89ca0074130811904ce08242b783cf0a5a0f241d3846f1bda019c3c18de70d0e09b40ee864d194507760ee8233198909b618382c909a5099e71c826189e602841d2826116aa2f542778209069e1f141334261874a09845bd426789ca029c574837484c313cc10484ef069e0e9427280d704c21eec139426181ae13cc104835b09ca01c4277801d0aae334c67687e119b60f1c675876b06ea0eec1dc845c800709841ae83470f86076412e8069003a12540ae806d1cee099c09b826d05d6000c206829104af00dc12b426d826e0fdc5a584f704d9099e40381d904ba0984036835d068e099c3e18069003a125442a826d806e083a133c7c31cee4214112840d099e0bac560821084c31e34104425d80d2007414140ad80d200740568dcb0239096e157825084470e7c57d419581ee0bbc1334099832a0264111802c849309247d2425992ca27e2124c4f30411050e29585d4826f049409b40bb896602ea029c14300a5090e42f825a847716f4253417b8a52153200bc015002d006e00d817a845f279417d422d8872230a069c1cf01a5058609c816084471e541b7421b87661caa0f9c1f3093e089425185890f8d084640f85ac840721cc61c41ff8a7641820b9cb2702e6382a0fec0950511079e0fd8d78833f1cac01b419b8a8e15cc692417588e23a4a0acc21120bd049e7e2801d120d020e04187fe822f199404b8274804f2fd40ba802b173900065a783a50bba00041e7806b00e236340f383a1022e00741e480270212056420d842b13d904262c3876c804f425c76c869100b500065a783a50bba079c09383a1022e12e43f5806b003a00042e4819b033e12ac2ad84910b0e136c6e787550ce634441c783d908523e0c4968109106a) (ReplayFast.packedGroup 6 0x10842e24187874e007401e81871b5a058400dc82b0ffe030c00d418788de2582084c39f074200b4127822902fe134434b8233186a33ac5e78c7b031e2dfa056c05b05220f243db801d052a0cdc42f8119015a0e8413040ad8a120f3c06d80ad0466327206dcfad1f92111444b405b85d60a443db809f07920e1406d89b90a8a1a441e783d300b63d1c084800508d621c45428581083610643298bf080b7027c4dc829107a61edc81586910792007402d83a10a3d05b6235808b01e61574075c5e7136d036e04f89b901831edc1e48291003a23a481586910566024412183d3119e060a052c3a70182093a04fc09f0f1a217c3db82611bce296c1d0852d1e76061a04fc85f0f6e09846f38a5b0076019404f81c1006e0664108409f8f6e09841d0885f1bce00ec7568a5b041d01fe0f89047141a14d2038c2e705c601440ab86b70f6e00042ee839f00d20764441801d09d2163c0d883ab07da00143288941093a2a1423883ad193901460388dd1000201a400e813700fe09743c6815d02be04d409d800f074a17747458d8d1f061504028809f000a228c51d823306723c4c6d480eb055e07b41eb409f80a201fc12e800100d200743e180a506fd014603f815f04ba0e94034801d0f860e8474583ed06fe003c03883cb0792022414e815f0f1a01a4157816100a101fe110806900fe01c400e84e9074a07ec6b38fff07760ef41a09047215a023c33a85da80ff0004034801d044213d41d28855014a3ffa038c2d905b605b40af400180fe00041cf83a503f6057c1e383e907a2044c03484ef09ea2154038813706b60d14002834f150a1944045849d03a20a7412a8175119621f203fc001074a1eea000c5dd000201fc1748f6e80ff00142ee800105d20b846e88e8b079e3cfc1e3807f00d207ec1d38d191a0a210203fc0010bba0f1c0928d8d00d2007403283a10e9e3dc404f8d40800317740af800f034a11dc1e38d8d07f2119c3c683a10e9e24b42c3868103c2072c6e88e8b079e419c09b83d100021f0c1f6806500d201441058f1305f20b3432b8255000a3744745906700d2127404589410ca211b403f887101b6069c2ad851718522f0c3968cae834f268c18783790e0a1c0437886f91de2396c4da407f8a3201fc77241a59d1617741e79067026e35020d0c2eb1e4e1ee40e94187912e286c21c840481eb198c07a896a81cf0414073840e83070e84127817f09a237541f5822682ff00f47e5416f898e0a1427b416d874a17720b5c25312ad04a668a879d1052103a08bce811ac20f1204ec08b12162502007c00f040e0e9417285dd0f6e01ac1d081f10ade00ec03282e30f86027440f89390581040e54289411da200dc0c6803081e30a643fd400f874a0b944b285dd01e2003c0358005078e0f242b7881b05c61b5a078c20900ce0e841d2846f001e01ac6f681f105ca220c4b282c113f215bc6f38783111214b407f826d0d0e193406fc7731939003e0078209074a07c41d0846f07ce2bec30780cb0476225a007cded04120e940f883a1076e0ed4237800f112e18b47c0400f8dd6003c04740dd8802129206dc2630f3502762ee82568123128c1da80b4811b3cbc5ee4073811a0d74039408d80e6060c06f89b113ee04a44e18663110e075c4fd85e716061c24381869d0e4a1d9c07888e1012206940b7816d13e6023423c81030b2e0cbc2ae86090a2611d406d87431e1a037434a80210139040e7e98f6516220ea446c89d4811b2c0c38187670bce198c046810314f2385c2cb89d5009e252c27a901f1621040e19780ab12dd024606f89b113f604a403985e71386221c58187010df20cc412a89f706b225bc1648519130a278c04840f1826e01ca06dc23501b502466f789d480e7243c06f89b10252270c4fb88871c121c0437c811713f63bcc72d82550e121ac42f387030ece1c9433181d70b9203c4234847d1fb2182c6e38d8b0f32114c04885151e563c64039877507b20ecc387810281e304a44e1888701be26c448789f71c121c0437c811713f6396c12a83610f6e1c243588ef30bce1c0c3b3872503ae0074078817f02d6165c843855d13e6145c28a8729071601ce4fb866306c6221c417883300e505fe0b3811305c641cc0c340f181e227dc44381291386037c4d8811706c2243c70487010df227ec72d82550f6e3bcc15d87090bce1c0c3b387250cc6075c1b1882f106600740b5859705ca421c2ae89f30a2e14540bf8073950a275429c8a7901662bdc1f080730afe0f720bfc5a707662a542328f470a2206dc1cd867c82d7382438086f91de60aec2f387030ece1c24358866303ae05ac7ec8dc71b161e6464e80911e5503c609480df022e0d843db82e3121e221c09489c313ee037c4d88e090e121ac40b381d70226061c38086f9022e03c44fd416b8a420bac103903512960c6c18788e11ba2267208bc129138627dc06f89b1110e243c0b38663003a16ac1ad896f0b8a406c53c846913aa05ac81e8513022e1b4c2a9898482d727dc2f181a114ee3aa44c240df8252037c0a3834702d60d244fd416b921e221c4e189f70c022c9c38186d5068a25bc28c85c50c1a278c0fe828b13e6275412a81f90bfa05fc706833b083a2ee41ea904c81bf221c09489c303ae00744fb88e101be2a141a3890f15fe032c4ce801702d6261405881a70512)))) (q (q (ReplayFast.packedGroup 6 0x12720d3c01d09c506960038650834700743244199803a1e8a0c9c0071509063e00386988313001c4a04187803a0b3a0c1c01d08b9023e00e808e819700740654181800e42020bfc00710e105c600e905a82db00747e84163803a411a0a0c01d1f0104ae0038f5a8247001c768411f800e36d208ec01d1a110466003884e803f007400f4117800e216a085c00710c90426003887c8207007425440ff800e215a07dc00710d903de003887681e3001c43a40ed800e2212075c007112103a6003886281cb001c44540df800e0dd2052c00710cd0216003884c80d7001c4284069800e2162023c00710fd007600e800781be01ac7d0804701d203ac034864d010a1acc076806b01ca3e2406f80b701d6001c28582910796042c0528f2302560282076c0df00d62aac0728309058e0ca2074c00701be01ac0f18e3101d23e8408b863b0c5503ae06f80070c0d039e7a6879a810b037c03580e51f1202144064047800e01ac06f825309ea01ac06f82530496131c0748fa11d023e64034839f112e110c574843f0b7a045c0ed83cb07a204742088fc9008d037e28586e681b7335c2ad8cd8819f02444aa40cd87a2006c33384e5003a070c6a48a450ae101666638cc90c0a3302003c06b05ca0b8c16b80cf000e2fd46438c9f19461e2c5b6400780b20b940038353019a033e03580a101d1033603485dd0c990166003829100d603a47cc82e5052e0b5c16587d91a5e0c146db8deb079a3ea43b8400780d603a414880cd01b60b9414b800700d63e64265832705c60b5c05080ed1d02033c0f882090452016406f8747028220342fd8639073a0e9a02ccc0116f2324466586c101ee39b47cb805881bf0c9c002806909ca170c2ee875b0a7e2e2c2ad851917fe058c66440db81b61acc17280a081b70334148806b0d660b9414b800705c60b5c5fa8f991942328c6438c9f099607bc07b857d064e0f2c1618c97070613f41e8903709350336148806b03c606243594085876a2442006c01b0522003203dc07b010a0a7204fc09f06b2000e0928002818332445db828118c902b600d8e2a813f006c715803a81270af43d688228123006c2b74013802601ba03fc14b084a173c2ce877b0d4a1a2c25e405b8bce097a025c29100360034002401b87921394025800f00360012025c531005a148c272801d0bda12ec02582e30f19012e27985310a4614b4272801d0f06094425d8249079e03fc0bf83c9112e1a1c478864d03221dac64e401b801a006c173809e80370034291801d0bda217c00d824d04ad006e006801b0a4600742f683cf07a6217c3db817f04c2379c3c180ff07421a1c0b8825900b60b6403f87230b2a012c25b880112ca1dcc64e8cc11782309c1ba80931ccd01fe12c85671d5a19344b280de80b706b402d401b8a5a00363db800d0a4e006c42a839f09ea091c031ca851da20074018844d08e61bd200dc00d0036091c1d087b7005a018c006801b1d96091a00dc063003618f4325807f0742177c048806d0ef1024603f894103160194081407f84a60ae44a040638036003429387b7001e01fc031801d074e13240d982c080c71edc1048645079e0f2400e86210ed2073407d868707ca0b5c171835d06a6200c3c681e50681006e00685270f6e0f2400e801b001e082403183eb0ed2153c68c80c5095206e40d882d104b5018e00687b70a4e006c03f800f003a0e9c0c082c080370034310800d0a4e0f2400e863f00360e841f382c080370034293801d0f6e0f2430a861d019a1cdc0c183a6801b006c1e787b70a8a14d48118f9507920074006876901220f9c68c83c10eda0e841cf81fb00c640ac3f8818305d20b7c07840638d6e225a006c0630f6e21c400682db05ce016a031c2e5150a127432884710f6e0f3c0318ed10a0a3312031c8830411006e3db853520463e541e983cf079200742898e150036003c10482e5015a0b8c03183510d6e087a00dc7b71f2a0f4c1e783c9003a006c00688710f0a048c0d7401b87921edc81183cf1c2a0f4c00e85130b2e40ac8228137068e006c3db8f950792030417081ae8037068c0b6849c801b0f2413d9023079e003470a83d30d2214d47ca801d003602b668c83c101922014452401b8a261274235827d0a0a3b4409b9045068e068c0458e57159603aa006c3d3079e00341cf8108801b09ec1e790231f2a0f2400682331d322172006c3c904f61a441e783d3001a0b647ca827d00362a140e687dd0bba225a00dc3cf0792061c2c98412801b09ec1e983cf0d22151481183c9003a016c056801b01ce003422f823304fa16042e7841713f1006e14883d30f6e0f3c00d80fb150a1274438865108e209f4282800d1da1006e06d805b079e0a441e98109015a0f243db801d0a460464437811f07a600741e7895713f21ccc29983391b5a00f400d8f1281b7016c1e7829107a604240c7811901b5047e08f87ed079e14f42e88cf8823f17340c9811f12dd036e291801d04a601b406d418f879e0a4408487b701f62a1424e88710ca211c413e81878a0a1774768410987921edc42f8855074a03ec542849d0ca208a427a84711da214145ed8b8919de205467840ad85220f241e987b7003a0f3c0568109030e217c42a80fb10e213d42928c3a830f016c1e78291003a1edc1e983c9015a042400681870a021d2429e86a71876) (q (ReplayFast.packedGroup 6 0xac6638ca1029210a42158cbf002a332c21285cf08a1005600b8ca100362de460085871f0624b400a8c91032a316c12284c71c3201540fa805c80570e1c51f801b874a331c60083a1001e32a461584b900363282005c0170312002c0c68036803700ac2e88e66802f024404180ad1e86031c02980990e0e028c00b809f1a8e0f1c1d284ef012e001403c801b0aae161405582330b5a31bc5e08cc316ea019c66240ab815a39f442a40a3873e020c05688551e86014c04c8ae902720e946c4815f09ce025c03c801b07ae028c1ad847c814706cc0cc84a30c25014e04183a502be0e7c2778079003602ac1eb80b5014611dc02980ae816b0e9404184ef00f2006c14180af8322037a055c005074a2db4041815f073e13bc03c801b078e027c051828301be035c5e48bcd03a62f3a051cacf1b6216f4756409f878e02b40638083074a36240fd815f073e139c0e483bb077204147c681290475026627780ad10f1020e05686e909de0d6c0414097815a027c048885509de0d7c1a1808280cf12c40334095888e03a2044c4cf1c3501e604883a500f213bc3fb807980f20334048808380a6225a03cc15f05ce0284048406f8b56025a034c8d304e22422033c7270ead014605180ab013201240bf827705ce012c1ae81a906a2022c0288bf5180204dc28c83951fd5014613b81cb029a0022018cf711e2e3f240dc8479072e3a84057400b8016048a009c1c3028100265b6800f16da06fc002800900620f2c01880130742019c1e38c1d04520e940288bd117922f3c2ad8a5101121d62028c229017a0342018c3a50122004c2e483a500960e8403688971d1a156c06d8ccf07b61ce409380b5080e1022009c01300de0f2c1d280310b92002c0cf908280630f2c1d083a515d2092c31d86430c960be41f38050802701bc009803b006204ec1d084430b7a2ba43c883a502da0ed4028c037031100c62e4800b210600461d08ecf00ca0e941da83b7006e03bc70d880f02b600445264027912e159403c81ca8027307464b8a031771002e0188192801306fc5b680090016325c05d8027074a379c5608957013e0e8402583c713f2004c756806501be014403482110e9233ac212808317e9014648b87e9067202543a4852f12f1004e1d080130282225a013c0bb074a038c01d83c703d6048c0d285dd0b5601c40c980510b2e06a45fa8027030a122421181e10ab62f3c045820509f60dda071c3a1074a012c767803b09e2038c4bb83c707660d2c0f58fe5193902ee1e58009192d002e5b681bf00120e941148c1d0016335c05e8bcb00ce01b404883a1074a012c06d8ed70bba16ac7458d8d07a20f9c0ed81f119a9002e5b681bf0796002c60e8229074a0f1c03380d1062a02f43ac8bcf01131d8c05d8bb3011205c404889f682e3108c20a8bf502e22f32068c3a5193d002e1d2899480130e9402584fd0012080c61b84ab07420ea437d8c2f09720fcc26d871b0eaa0ebc339800b0e89002600480d107420e9464f88dd19290346114804b04f603448268099043d034602584f08013012c00484f100120e940688c9f062a1d7436382e70e7e00ac5fa40d184f60e942ee8957074a327c036819717ea125c6514009874a0344259804b0012038c69c400989660e943af87650e1e1b1c100800907420f6c66740d18ab6034469d416f8c0a05ba0e9c42b05a906fe0258ca082df109c0b740cf84a60ae406741878a96144207ac55701e904960928186834f3c4c73c41a3847207da0cdc4a3046905be2598d310b5e383a017c181005d04264658108827b13d40f6402f805e04f209bc123063e072a096c137024a027c0af40af8b72050201fc03f17fd017605781bd060616ec398405380a613cc37484f3018e266c029909700ba0d3c326405d825a2fd40b784f3018e1e7484b805303363cec1cf800500ba02846c89091049e10940ee419b873e07a421e85430c7617c20b7c4f300a600ea096c05300360e7c19681e9034e10f413483bd0345014e2799097003605bc063879d025a066c0fd8053073e0a0c75681d3048e3cec31d864b003e0d5c05083b904d20d320cdc0650746055c7948ead03a60ac41138269034504b600d812d02bd05be279801b005a04b61d188fe80df0e940484017802e04b404840178a8e005c00d8e2b00de066c336863b1aa600142b7839f02de0fd46bc8f11037e0c2c3bf818f07963642096c3a5073e079a083cddf0032056a034c6671bba041a01fc03f000900be0eb8068803b00740964007800e00ba031c00700c5072600e81c8849f001c443409d800e0272008c0070021092e00e82be832f001c0cb4073800e01ca124c0070581025e00e8096848f00741334243803a0a6a04cc01d013108ee00e856280ef007403b4083803a020a070c01d01c100ce00e8032846b00742d2413d800e04f203cc00700f1089e00e8456843f001c2ba41fd800e175a08dc01d023506ee00e81ba827f007409f40b5803a02d20f8c00708d507be00e87fe83db007431f41e9803a10120f2c01d0d3d078e00385048117001c04541db803a1a1a0ecc01d0f09074e00e847283a300743fe4179803a05e20e6c01d0db5072e00386f48387007431641c1800e38420dcc01d0ad1029e00380a6836f001c26241b5803a15820d9c01d0b4506be00e860e835b001c13941a9800e) (ReplayFast.packedGroup 6 0x9404640ad82be00f600182e70181009617280118182000e13d80bd0006012c0128c73002207142ee83ab00e2057c3e181a1210a0ada008c003017a33ec639803d04f600441cf8005017e016605680748023000c008403d8046012c05e800319f631cc13d84f10026173c1d2815f00e20e7c00280bf00e9000e173805902be012c00183a5017a01644f7801502be13c477380d30ba2255c0618036800709ec02c815f000601640af83a5017a0b6c13d804b18e600f41a48ff70d4500f602c815f00da02f402c804b09e2005477385d105b6057c01e813b1a5e1e4401b80d8807b02f413d8059009613c400a8ee70ba20d8463982db07f2057c06c8037007a207c0b0826b05b601640dd81350222102c79d8df3000a000404d80a50f950366028895681a701b402c40bd801e1eec02cc04b004b0054002802500b213c4639827b017a05341738838817b1ba476580bf015101662788015004609ec0098cfb074a215427a82c502a2173c05e4025804609ec0fc800f04120b94171802509ea018405e80a711e614642cc88db00b1029e47385190199008e13d86010096029c069800f05ca0d2417182d701820f5c36b8d970045034e025835d04f60d4c06c85ab0b52034c0e083cb043e00140e880d12099034e1a480a7009609ec06940d98692029c025827b0182034e3518c72818302840094023802a143406080d91686341c01184b10b41029e1e880a681a3034404540a7814e012c31182e301a6001413d834901b2160c04d844d0412004c27a807481b31f542868149001e341a069c0a70c2e188c002804b04f602a41a9834905ae160c3ea83c70412061c03b813d0c99029e002804b04f631cc31180a701520d242c140a7809631cc002827b0692160c04d844d0dd601d200dc01b0199029604f8471014500365a9800d002a2dec50180a5078e2dc2052cb5916ea2d7c0b78b5280df0d3c1ac87bb212201442c6815f068a044c1a7909106b6031c02887db0626029c4ab87f90cb6179c2cc81cf038d0146096805101a6031c01780a5127623f44ac86630b5601bc30f8a3b0bb611a426a816309d60bd457b891b123e14e40bd83b5128d034e028809912b216ac037861f1476176c2da8163027e066c1d181fa80a304b4002893b06c600bc063865b01320a1c4a788fd1c121c243808d6b014a014410d8df307662c1448f89290a7602c415381330b6615b40d5825507c224cc0b285e301cd014605280c71c121c2437f86b10e160d8c32d821512a6034c0798acb090211642198100802f005c0284027802e009a06bc0170211034600b813680e3005c0384007802e001a031c01700c5027600b809c819b005c4fb4073802e01ca063c01712a902f600b82408177005c4bb40b5802e0372057c017045d02b600b81e28157005c200408b802e022a054c0170395028e00b81a8813f005c0d2409b802e064a04cc0170311025e00b853e8123005c0bf4087802e27fa041c017183101fe00b8d4c80f3005c2604075802e048a033c0171b79017600b84f680b3005c08c4057802e22fa02ac01701d9014e00b88f4808b005c4d14039802e273201ac0171315006e05480e48027004401a83a107960f4400b89650bba09244fc801b0dad00464b285dd006a012c1d0803907ae00444ab806d002e0014091819b076e004c44b4011802e00d4025803907ae177401281f90452062c00882488073005c01a83a1000a25942ee80490012012c01281f9078e048c76781af0072066c00d8afb05ee0fa416887c3010d00d601281f90bba2594014402b8ab60052012c02b001e0014012800d002a156c2ee896505c6005c0af806111e900ae00b8005004a003400a855b019e307461685cd0bba0e840158c27084227da015c017183e30b4002802b13ee105c61283c7020a308409383db13d100ae00b8c2d17ba10944fb4029857205aa012cc2905c6003c012822916ee25942ee8cc902be2ffc212811e804b003c5bb8c9f1992012c01283d105c6016403f8bfe804b003c4b285dd178623b40754021802e081c456401b824e0414070401580362de400a83a11951005600d8b79074a331c00a8ccb004230ac01283d1178a00a40d18ca0804b006c5bc83a5198e005466585cb198610842ee89f8802b0b9c00a401b8036008617180148037012400d8253194230ac1b58025201e331c00a88c90ba222cc3908c5b12ae32a40228d051d5e3a2c2dd8106803701241cf8ca9000a006c1e883c7178a24146588021102a036403a82290d1e0bcc04d401b9986005c002839f002a006c015819305ce1084665402b820a0e7c09383b3076a088c0098ace803700146548cbf082a10ac00b89ed14ca064a00ac0151952006c0af8c0116f232840a4839f198e08f40158253115500ae6508cc70ba2006c5bc815f180205244d4801b16f23004472806b0846227c48240159802006c5bc8ca10292008c01a801518563bf411b848f091a0dac3e88057143a03e413d8683197e10d43398587098e3c7c08184291f0640a408683b90be6147c1164015802e00ac66383870036057c6008b79194205240028015045208c462d805503963b3c25081e4802b005c0158cc700362de401a838702be30046508149143a1a0c33980151e3e353c25b8c5b048a01540a788a8802b006c5bc803518022874344873d0d06))) (q (q (ReplayFast.packedGroup 6 0x3072006c0091849002e0198bf4801300d400680090015003601181f90012094a005c15f001207e401e8023057100260058009000601b448d800d0012055c090815503f2012c040801c80130024001800d00460e848578f7f0dd6363401883be806b008c1738012801300141a7800d001600f401a8049001203441b3864c806b0b9c441400d8016003401a806d007100d6006804b009200240118003017600fc0a68034801b0124004800b07420034036834f00a221e4036800b15d2083a006c3a100920024006834f0fa61932006c00b007a012c1ac81f900461dbc1d080490012004c1a78e8b000f003401d80050152022c0038311007e011201dcecf15f6066c49b8a7c801b0e5410c8143011d002e477800b069e07841d08003000a16fc0488afb0039002e114800d11de002c01b8089034e38d4012c2db0025002e114800d006e07e400588ef009600141d08ecf004a0194024829d04ca0aac08e811b008600ec0044043800a08a400688ef0016012400080710012027c11c8836807708a404e402580060242005c019004608e4114803b001628ec0968e8b00020e8449b800500223302005c229007601940118239045631640128f13044a154456c811d00150096114803b0272002e114803b00ca008c11c822b18b2207c01283a100160012020c037007b011c01e8041000613fa01ec03d0086000c48e8047869e0102021c04100860d3c00181168087000c48d88ab025601040028099129604540238027009a02c4021404d82ce0cfc4994047867e37bc499825502e9010e063894b115604ac1b4853b1c161ab46b5847b055204bc098820b12523c944a740419156013401e88ab0082256400d88fd0006246c1a2893302ce05cc039404180060d6448d403d80060d6c48d402f800a252c04c8957005e370a01cc003123500d600188b68067052c0044027804e00cc4c040278006257c01a8027131a00f4481800312be2c9c3818767130a016c021403586b6263a013c027123e13d401a866300062614020803901ee03ec3868359068a177417380ff12fe1e340b385e70806021201cc03d0006257c020898f006a198c69487090d62075c4c2890308e200e445e81151b8e010e1a2897e8083000c1ad895e807b000c1ac895e8073009c2e0891e804f08a40138033869e000c4af402781e2006c48f8027003600cc48f8039123e008c00c849280730c3c011897d0bba0b6c6e84033930a006c01a891f01e2263426c831d1612260c2238989004e00be1c8819b15f604ec121402780760a3c45e402380720d3c00684f50072012c1d28207007a0b9c0af802302b2009c32680b4804f0e9401c800d0046056482f8213073e3b3c01e82e702be0d6c27a8f3b06b213b41e583d102f208cc32683a502be2fd40038cdc80470e9401e82e702be00e400684f520be081c025839f000a008c14e83cb006607f40688043004d008e01e82e7074a057c0028039001a417c105835b068a081c27a804b073e09541498279016a020c3268ae90702195c03080850046112c6948d6d005d00f601c800d06b60d641a2820709ea012c1cf80a1053a095413c800500b201d404f80a30022414406b4023810a015c1f888ba801b0e9400680410046057c01e4041874a00e41cf804700c2001402080a9010a0d6c1ac80cb07ce24dc1e383b3164a1f9a023c00d004700e402582e705c6028414e400d80720e7c1d2828d0526011c0118041000a0d141ac8279001a41947d687f120a6424404c400d800a0184006808511c21f8c212850e804700e4149828d00960e940438067016a008c0da806e80470e9401c828d0156255c149804b016a0e7c02780af15d20ccc13c80230009013e1a788c0808f075403c805d098606741fb404180e2057a01ec05d0986021c03c839f112e001481f8062801b00345af4039874a00b427a839f000600140488afb0336060c400402f854602e415280b10a760152011c957018e17bc1f880950215006e00d808b0009006e023801b1276008c024804f11a6057c06580388047000c4b3801b06b627440118181008e24ec0398471005e234c08a803d1326085c09781530d561aa44d58d6b0dde0bf47448980807b112480c89c6805f032c017815f007304840ec402f805e06c42df81cc805f07941d185dd0b4e04fa011c00312ce0d64484401b800a00e40458023003621e409c8f89004b04fc0d880c5019207bc0ae401b8116006c77d8025139d006e023800901aa008c138802f028e01a44e7807f1276136441288210116012c0018981002a0da429d803d0416010410d87812032272c36e86e10dbe271c0b486cd0b6206ac11f855f085e12cc25f801a807b313c49d8981139e022c1068993203200966e289c28047011c49d87df11a6013c004401f849a003c128401b89f617942f48d3e803301240044017800600ac05d4011814a026a003c0070135000e025801904f6000c008819703be009400c827b0dd2001476580030796065c01183d10066006c10f801704dd006e00c827b000600440cb8015004a023421185368023004400a80190046006c1738061014d006e001801904f6001400a802307420f2c0cb80cd0066146400d4019807a009413d800300960054056805f0032007c03e808d074a0f447de8537084600142ad80cc8033006409281c0811b) (ReplayFast.packedGroup 4 0x8c1a7800d04420034000804106b21edc2ee8e8b05ca00240c5803d1d96001a000c00d0bba0b9c006878d025a28ec0af87c300a2003c0328037103e0074013804d0002001401a80ef0021003601880190fbe081c018803b004a174400d80190082082c3ef825300921edc00a822906b23f247f4800d006600841768d2f01fa063c22586e50cee138418a81fe80431edc0108014804b00c400d80190fbe1edc1038253009201041058015007600e42e8814d11ae014c035853b0ab6418200cc01b1f9e00bc00c801d806e3f3c15c802500ad006e018801d00821edc00a801b0076062c01e804500430a8404b401d804200c43db8fcf008e048400c803b0ba200a4156807b00390086018805900821edc00d818b007200f402280130626010c1ad8f3a80370a5c3da8021009e081c1a28359007e00f400d8093035a3ebc1ad82d706360c741c483210cc638240b38d2f00ee23dc29c80b30e0223ac1d4836480b300c47e7815f00320194009803b0ba2255c01b81f30289010600f8040806300c417280128033003c3dd40098032033c0048202804f06f40134057853e058202ac0090e81013e0878026809b0874013404788fe009a022c0b7004d010e0048bfc807f37bc013403b801230a201cc00917b900d60048c268067002460d40318012)) (q (ReplayFast.packedGroup 3 0x18400640018006000400482e7002a05f4008801b00150046001800c80130004004802300a9000600380030cd6007c000400980060042002c0170009001e01180070032000c010804b001e0022003c023000e009400e815f05d2004a012c06d000d000600086e88043000405d401f800205da00ec0010e41006e00084d68033000401640178002024200ac0011cbd00460008978801b000445b4009807600ac00240078046000400180bb00962664000801f0416000c05d8009036e1d6c022853b0f0235ac380800d12ca1744003400d8002000c0db80bb01ea34a44b540098bba00040258005002e001e172803a8003) (ReplayFast.packedGroup 0 0x7000600046c1863d03c216fc0ec80048003000400782e30006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24817 : (runProg 6 (evenMask 217) (s24817,get4 s24817 0) p24817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h44 h48 h88 h90 h92 h94 h98 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u114 := (R u102 (R u100 (R u98 Z1750 98) 100) 102)
  have u66 := (R u102 (R u100 (R u98 Z1751 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s24817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4306,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z887,(R (R Z5857 u48 48) u112 112),Z887,Z887⟩,⟨Z2108,(R (R Z7093 u24 24) u88 88),Z2108,Z2108⟩,Z3177⟩,⟨⟨(R u65 Z232 65),Z4857,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1086,Z6148,Z1086,Z1086⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7470 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3327⟩,⟨⟨(R u65 Z437 65),(R (R Z5084 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,(R Z6488 u92 92),Z1381,Z1381⟩,(R u49 Z2719 49),Z3614⟩,⟨⟨Z669,(R (R Z5460 u48 48) u112 112),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6827 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2932 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4537 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z965,(R (R Z5976 u24 24) u88 88),Z965,Z965⟩,⟨(R u44 Z2148 44),(R (R Z7207 u24 24) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u94 Z3221 94)⟩,⟨⟨(R u102 Z277 102),Z4924,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1141,Z6219,Z1141,Z1141⟩,⟨(R u113 Z2533 113),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3412⟩,⟨⟨(R u90 Z488 90),Z5235,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1414,Z6616,Z1414,Z1414⟩,Z2781,Z3670⟩,⟨⟨(R u15 Z728 15),(R (R Z5639 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 (R u98 Z1848 98) 100),Z6909,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,(R Z2990 u26 26),Z3955⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4734,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z996 u24 24),Z6026,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2238 u108 108),Z7287,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z335 79),Z4980,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1259 u26 26),Z6342,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2621 113),(R (R Z7561 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3491⟩,⟨⟨(R u79 Z555 79),Z5267,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1529 94),Z6672,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u63 Z2826 63),Z3746⟩,⟨⟨(R u79 Z752 79),(R Z5732 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1913,(R (R Z6955 u24 24) u88 88),Z1913,Z1913⟩,(R u127 Z3061 127),Z4058⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4773,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1049,Z6079,Z1049,Z1049⟩,⟨Z2343,(R Z7340 u92 92),Z2343,Z2343⟩,(R u63 Z3271 63)⟩,⟨⟨Z380,(R (R (R Z5038 u48 48) u106 106) u112 112),Z380,Z380⟩,⟨(R u90 Z1324 90),(R (R Z6390 u24 24) u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2672 u36 36),(R Z7674 u92 92),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3542⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z5341,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u94 Z1550 94),Z6760,(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R Z2883 u24 24),Z3811⟩,⟨⟨(R u79 Z790 79),(R (R Z5828 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2003,Z7044,Z2003,Z2003⟩,(R (R Z3123 u92 92) u108 108),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4426,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z913 u66 66) u114 114),(R (R Z5864 u48 48) u112 112),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨Z2128,(R Z7115 u92 92),Z2128,Z2128⟩,(R Z3200 u30 30)⟩,⟨⟨(R u65 Z239 65),(R Z4887 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z6164,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7492 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3355⟩,⟨⟨(R u65 Z447 65),(R (R Z5144 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1390 u92 92),(R Z6574 u104 104),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2733 113),Z3618⟩,⟨⟨(R Z694 u30 30),(R (R Z5495 u48 48) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1786 u36 36),Z6880,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2947 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4630,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,Z5998,Z970,Z970⟩,⟨Z2189,(R (R Z7212 u24 24) u88 88),Z2189,Z2189⟩,(R u63 Z3232 63)⟩,⟨⟨(R u102 Z289 102),Z4931,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1154 u24 24),(R (R Z6240 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R Z7537 u24 24) u88 88),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3432⟩,⟨⟨Z512,(R (R Z5243 u48 48) u112 112),Z512,Z512⟩,⟨Z1464,Z6628,Z1464,Z1464⟩,Z2788,Z3691⟩,⟨⟨(R u15 Z738 15),Z5650,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1871,Z6915,Z1871,Z1871⟩,(R u90 Z2998 90),Z3982⟩⟩,⟨⟨⟨Z141,Z4740,Z141,Z141⟩,⟨Z1012,Z6043,Z1012,Z1012⟩,⟨(R u44 Z2246 44),Z7294,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z344 79),Z4991,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1265 90),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2632 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3498⟩,⟨⟨Z579,Z5290,Z579,Z579⟩,⟨(R u94 (R u90 Z1533 90) 94),Z6702,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R u127 Z2841 127),Z3765⟩,⟨⟨(R u79 Z757 79),Z5741,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 (R u98 Z1956 98) 102),(R Z6973 u92 92),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,Z3071,Z4122⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4782,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1059,Z6091,Z1059,Z1059⟩,⟨Z2348,(R (R Z7402 u24 24) u88 88),Z2348,Z2348⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5043 u48 48) u112 112),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1334 90),(R (R Z6396 u24 24) u88 88),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u100 Z2681 100),(R Z7683 u92 92),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3559⟩,⟨⟨(R u15 Z622 15),Z5370,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6779 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2896,Z3826⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5835,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2025 u104 104),Z7049,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3136 63),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z948,(R (R Z5871 u48 48) u112 112),Z948,Z948⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R Z7174 u24 24) u88 88),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3208⟩,⟨⟨Z258,(R (R Z4899 u48 48) u112 112),Z258,Z258⟩,⟨Z1109,(R (R Z6180 u24 24) u88 88),Z1109,Z1109⟩,⟨(R u49 Z2512 49),(R (R Z7499 u24 24) u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3375⟩,⟨⟨Z455,(R (R Z5179 u48 48) u112 112),Z455,Z455⟩,⟨Z1400,Z6588,Z1400,Z1400⟩,Z2750,Z3644⟩,⟨⟨Z708,(R Z5601 u106 106),Z708,Z708⟩,⟨(R u100 Z1796 100),Z6893,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u113 Z2956 113),Z3880⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z978,Z6006,Z978,Z978⟩,⟨Z2203,(R Z7230 u92 92),Z2203,Z2203⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z308 15),Z4936,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z6288,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2546 49),(R (R Z7544 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3456⟩,⟨⟨(R u15 Z519 15),Z5247,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1471 u30 30),(R Z6640 u104 104),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u102 Z2795 102),Z3697⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),Z6933,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3024 63),Z4006⟩⟩,⟨⟨⟨Z162,Z4749,Z162,Z162⟩,⟨(R (R Z1021 u88 88) u92 92),Z6066,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R Z7311 u24 24) u88 88),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,(R u127 Z3260 127)⟩,⟨⟨Z354,Z5006,Z354,Z354⟩,⟨Z1277,(R (R Z6372 u24 24) u88 88),Z1277,Z1277⟩,⟨(R u113 Z2636 113),(R Z7658 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3524⟩,⟨⟨(R u44 Z585 44),Z5300,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z6714,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,(R u127 Z2850 127),Z3774⟩,⟨⟨(R u15 Z761 15),(R (R Z5749 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 (R u98 Z1968 98) 102),(R Z6979 u92 92),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,(R u44 Z3091 44),Z4146⟩⟩,⟨⟨⟨Z194,(R (R Z4795 u48 48) u112 112),Z194,Z194⟩,⟨Z1070,(R (R Z6114 u24 24) u88 88),Z1070,Z1070⟩,⟨Z2367,(R (R Z7408 u24 24) u88 88),Z2367,Z2367⟩,Z3317⟩,⟨⟨Z406,(R (R Z5052 u48 48) u112 112),Z406,Z406⟩,⟨Z1344,(R Z6422 u104 104),Z1344,Z1344⟩,⟨Z2691,Z7814,Z2691,Z2691⟩,Z3575⟩,⟨⟨(R u79 Z645 79),(R (R Z5404 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6798 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z2909 u88 88) u104 104),Z3831⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5841 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2040,Z7078,Z2040,Z2040⟩,(R u127 Z3152 127),Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4506,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,Z5959,Z952,Z952⟩,⟨(R u44 Z2140 44),(R Z7190 u92 92),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3214⟩,⟨⟨(R Z269 u38 38),Z4910,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u94 Z1120 94),Z6203,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u49 Z2518 49),(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3393⟩,⟨⟨(R Z482 u26 26),(R (R Z5189 u48 48) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1404,(R Z6602 u104 104),Z1404,Z1404⟩,Z2768,Z3661⟩,⟨⟨(R u94 Z716 94),Z5607,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u100 Z1800 100),Z6902,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2977,Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4710 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z985,Z6016,Z985,Z985⟩,⟨Z2230,(R Z7236 u92 92),Z2230,Z2230⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z320 15),Z4950,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1181,Z6299,Z1181,Z1181⟩,⟨(R u49 Z2597 49),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3464⟩,⟨⟨(R u79 Z544 79),(R Z5261 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1482 94),Z6660,(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u63 Z2814 63),Z3726⟩,⟨⟨(R u79 Z748 79),Z5700,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1905 102),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3050 127),Z4042⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4764 u48 48) u112 112),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1037,Z6072,Z1037,Z1037⟩,⟨Z2318,(R (R Z7317 u24 24) u88 88),Z2318,Z2318⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z374 u24 24),Z5011,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2665,(R Z7665 u92 92),Z2665,Z2665⟩,Z3536⟩,⟨⟨(R Z612 u92 92),(R (R Z5309 u48 48) u112 112),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R (R Z6734 u24 24) u88 88),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,Z2862,Z3795⟩,⟨⟨(R u79 Z785 79),(R Z5821 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1977,Z7023,Z1977,Z1977⟩,(R Z3119 u92 92),Z4178⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1075,Z6135,Z1075,Z1075⟩,⟨(R u102 Z2383 102),(R Z7416 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3323⟩,⟨⟨(R u1 Z415 1),Z5060,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1361,Z6448,Z1361,Z1361⟩,⟨Z2700,Z7850,Z2700,Z2700⟩,Z3589⟩,⟨⟨(R u79 Z657 79),(R (R Z5413 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1629 u30 30),(R (R Z6804 u24 24) u88 88),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u49 Z2914 49),Z3847⟩,⟨⟨Z864,(R (R (R Z5848 u48 48) u106 106) u112 112),Z864,Z864⟩,⟨Z2084,(R (R Z7087 u24 24) u88 88),Z2084,Z2084⟩,(R u127 Z3164 127),Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4310,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z888 u26 26),(R (R Z5858 u48 48) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2121,(R (R Z7094 u24 24) u88 88),Z2121,Z2121⟩,Z3182⟩,⟨⟨(R u65 Z233 65),(R Z4876 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z6156,Z1095,Z1095⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7475,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3351⟩,⟨⟨(R u65 Z440 65),(R (R Z5098 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z6570,Z1382,Z1382⟩,(R u113 Z2727 113),Z3615⟩,⟨⟨Z671,(R (R Z5484 u48 48) u112 112),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6828 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2940 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4538 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z966,Z5978,Z966,Z966⟩,⟨(R u44 Z2149 44),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u94 Z3222 94)⟩,⟨⟨(R u102 Z282 102),Z4925,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1150 u24 24),Z6232,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u113 Z2534 113),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3417⟩,⟨⟨(R u90 Z491 90),Z5236,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1418 u26 26),Z6619,(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u102 Z2782 102),Z3680⟩,⟨⟨(R u15 Z730 15),(R (R Z5647 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1854 100),(R Z6910 u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R Z2991 u26 26),(R (R Z3959 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,Z6031,Z999,Z999⟩,⟨(R Z2240 u108 108),Z7289,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z4987 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),Z6344,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2622 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3493⟩,⟨⟨(R u79 Z556 79),(R Z5285 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1530 94),Z6691,(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u127 Z2834 127),Z3749⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1917,(R (R Z6956 u24 24) u88 88),Z1917,Z1917⟩,(R u127 Z3062 127),Z4074⟩⟩,⟨⟨⟨Z175,(R Z4777 u106 106),Z175,Z175⟩,⟨Z1051,Z6080,Z1051,Z1051⟩,⟨Z2344,(R Z7341 u92 92),Z2344,Z2344⟩,(R u63 Z3273 63)⟩,⟨⟨Z390,(R Z5039 u106 106),Z390,Z390⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z6392 u24 24) u88 88),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R Z2673 u36 36),(R Z7676 u92 92),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3553⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R Z5348 u48 48) u112 112),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6762,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2884 u24 24),Z3813⟩,⟨⟨(R u79 Z792 79),(R (R Z5832 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2016,Z7045,Z2016,Z2016⟩,Z3124,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4450,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R (R Z5865 u48 48) u112 112),Z917,Z917⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z7116 u92 92),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R Z3201 u30 30)⟩,⟨⟨Z244,(R Z4888 u106 106),Z244,Z244⟩,⟨(R (R Z1102 u24 24) u30 30),Z6168,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7493 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3357⟩,⟨⟨(R u65 Z449 65),Z5146,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1392 u92 92),(R Z6576 u104 104),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 Z2739 113),Z3619⟩,⟨⟨(R Z695 u30 30),(R (R Z5503 u48 48) u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1787 u36 36),Z6884,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u113 Z2952 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4634 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z972,Z5999,Z972,Z972⟩,⟨(R u44 Z2191 44),(R (R Z7213 u24 24) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u102 Z293 102),(R (R Z4933 u48 48) u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1167,(R Z6248 u92 92),Z1167,Z1167⟩,⟨(R u49 Z2542 49),(R (R Z7538 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3433⟩,⟨⟨(R u15 Z513 15),Z5244,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1465,(R Z6630 u104 104),Z1465,Z1465⟩,(R u102 Z2789 102),Z3692⟩,⟨⟨(R u15 Z741 15),(R (R Z5659 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1892 u38 38),Z6917,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u90 Z3004 90),Z3986⟩⟩,⟨⟨⟨Z146,(R Z4744 u106 106),Z146,Z146⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z6046 u24 24) u88 88),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u44 Z2252 44),(R Z7295 u92 92),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z4998 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1268 90),(R (R Z6366 u24 24) u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2633 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3505⟩,⟨⟨(R u44 Z580 44),(R (R (R Z5294 u48 48) u106 106) u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u94 Z1535 94),Z6703,(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u127 Z2846 127),Z3767⟩,⟨⟨Z758,(R (R Z5743 u48 48) u112 112),Z758,Z758⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z6974 u92 92),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,(R u44 Z3085 44),Z4126⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4783,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1063,Z6096,Z1063,Z1063⟩,⟨Z2354,(R (R Z7403 u24 24) u88 88),Z2354,Z2354⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5045,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z6398 u24 24) u88 88),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2682,(R Z7684 u92 92),Z2682,Z2682⟩,Z3560⟩,⟨⟨(R u15 Z630 15),Z5371,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6793 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2906 u104 104),Z3827⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5838 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),Z7050,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3137 63),(R (R Z4238 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4490,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z949,Z5922,Z949,Z949⟩,⟨(R Z2135 u97 97),(R Z7181 u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u94 Z3210 94)⟩,⟨⟨Z259,(R (R Z4900 u48 48) u112 112),Z259,Z259⟩,⟨(R u94 Z1110 94),Z6182,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u49 Z2513 49),(R (R Z7500 u24 24) u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3378⟩,⟨⟨Z459,(R (R Z5183 u48 48) u112 112),Z459,Z459⟩,⟨Z1401,Z6594,Z1401,Z1401⟩,Z2753,Z3645⟩,⟨⟨(R u94 Z709 94),(R (R Z5604 u48 48) u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u100 Z1797 100),(R Z6894 u104 104),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u113 Z2958 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,Z6007,Z979,Z979⟩,⟨Z2205,(R (R Z7231 u92 92) u104 104),Z2205,Z2205⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z309 15),Z4939,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z6292,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2548 49),(R (R Z7545 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3458⟩,⟨⟨(R u15 Z531 15),(R (R Z5254 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1478 94),(R Z6646 u104 104),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u102 Z2799 102),Z3699⟩,⟨⟨(R u79 Z745 79),(R (R Z5694 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1899 102),(R Z6934 u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z3037 63),Z4026⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4750,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1022 u88 88) u92 92),Z6068,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2295,(R (R Z7312 u24 24) u88 88),Z2295,Z2295⟩,(R u127 Z3261 127)⟩,⟨⟨Z357,(R (R Z5008 u48 48) u112 112),Z357,Z357⟩,⟨Z1280,(R (R (R Z6373 u24 24) u88 88) u104 104),Z1280,Z1280⟩,⟨Z2645,(R Z7659 u92 92),Z2645,Z2645⟩,Z3527⟩,⟨⟨Z586,(R (R Z5303 u48 48) u112 112),Z586,Z586⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z6717 u24 24) u88 88),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,(R u127 Z2852 127),Z3787⟩,⟨⟨(R u15 Z763 15),Z5750,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z6980 u92 92),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,Z3099,Z4158⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4797,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1071,(R (R Z6116 u24 24) u88 88),Z1071,Z1071⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z7409 u24 24) u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3318⟩,⟨⟨(R u1 Z408 1),(R (R Z5053 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,(R Z6424 u104 104),Z1349,Z1349⟩,⟨(R u100 Z2692 100),(R Z7828 u104 104),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3581⟩,⟨⟨(R u79 Z646 79),Z5405,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,(R (R (R Z6799 u24 24) u88 88) u104 104),Z1606,Z1606⟩,(R (R Z2910 u88 88) u104 104),Z3832⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R Z7082 u24 24) u88 88),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,(R u127 Z3153 127),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4510,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z960,Z5962,Z960,Z960⟩,⟨Z2142,(R (R Z7202 u24 24) u88 88),Z2142,Z2142⟩,(R u94 Z3216 94)⟩,⟨⟨(R Z270 u38 38),(R (R Z4917 u48 48) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u94 Z1122 94),(R Z6206 u104 104),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u49 Z2524 49),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩,⟨⟨(R Z483 u26 26),(R (R Z5204 u48 48) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1411,(R Z6604 u104 104),Z1411,Z1411⟩,(R Z2774 u38 38),Z3663⟩,⟨⟨(R u94 Z717 94),(R (R Z5628 u48 48) u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1808,(R (R Z6903 u24 24) u88 88),Z1808,Z1808⟩,(R Z2987 u26 26),Z3895⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4714 u48 48) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z986,Z6019,Z986,Z986⟩,⟨Z2231,(R Z7237 u92 92),Z2231,Z2231⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z328 79),Z4958,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,(R Z6303 u92 92),Z1235,Z1235⟩,⟨(R u49 Z2598 49),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3465⟩,⟨⟨(R u79 Z545 79),(R (R Z5264 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1499,Z6663,Z1499,Z1499⟩,(R u63 Z2815 63),Z3727⟩,⟨⟨(R u79 Z749 79),(R (R Z5702 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1906 102),(R (R Z6950 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3051 127),Z4046⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4768,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1038,(R Z6074 u104 104),Z1038,Z1038⟩,⟨Z2319,(R (R Z7318 u24 24) u88 88),Z2319,Z2319⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z377 u24 24),(R Z5029 u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z6378 u24 24) u88 88),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R Z2668 u36 36),(R Z7666 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3538⟩,⟨⟨(R Z613 u108 108),Z5310,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z6741 u104 104),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,Z2871,Z3799⟩,⟨⟨(R u79 Z786 79),(R Z5822 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,Z7033,Z1978,Z1978⟩,(R (R Z3120 u92 92) u108 108),Z4182⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4836,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1076,Z6139,Z1076,Z1076⟩,⟨Z2384,(R Z7430 u92 92),Z2384,Z2384⟩,Z3324⟩,⟨⟨(R u1 Z420 1),Z5062,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1364,(R Z6460 u92 92),Z1364,Z1364⟩,(R u49 Z2705 49),Z3591⟩,⟨⟨(R u79 Z658 79),(R (R Z5414 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z6805 u24 24) u88 88),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u49 Z2920 49),Z3848⟩,⟨⟨Z876,(R (R (R Z5849 u48 48) u106 106) u112 112),Z876,Z876⟩,⟨Z2095,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2095,Z2095⟩,(R u127 Z3165 127),Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4354 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z889 u26 26),(R (R Z5859 u48 48) u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2122,(R (R Z7111 u92 92) u104 104),Z2122,Z2122⟩,Z3194⟩,⟨⟨(R u65 Z237 65),Z4880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z6159,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7485,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3352⟩,⟨⟨(R u65 Z441 65),Z5116,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1388 u92 92),Z6571,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u113 Z2731 113),Z3616⟩,⟨⟨Z689,(R (R (R Z5490 u48 48) u106 106) u112 112),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6865 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2943 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4539 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z967,(R Z5982 u92 92),Z967,Z967⟩,⟨(R u44 Z2152 44),(R (R Z7209 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u94 Z3223 94)⟩,⟨⟨(R u102 Z283 102),Z4926,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1151 u24 24),Z6235,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u113 Z2536 113),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3418⟩,⟨⟨(R u90 Z497 90),Z5239,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1420 u26 26),Z6622,(R Z1420 u26 26),(R Z1420 u26 26)⟩,Z2783,Z3686⟩,⟨⟨(R u15 Z732 15),(R (R Z5648 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 (R u98 Z1860 98) 100),Z6911,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,Z2992,Z3974⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4736,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1000,Z6040,Z1000,Z1000⟩,⟨Z2241,Z7291,Z2241,Z2241⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z341 79),Z4988,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1262 90),(R (R Z6350 u24 24) u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2623 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3495⟩,⟨⟨(R u79 Z557 79),Z5286,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z6696,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,(R u127 Z2837 127),Z3756⟩,⟨⟨(R u79 Z754 79),(R Z5736 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1923 u97 97),(R (R Z6957 u24 24) u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3063 127),(R (R Z4106 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4778,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1052,Z6087,Z1052,Z1052⟩,⟨Z2345,(R (R Z7398 u24 24) u88 88),Z2345,Z2345⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z400 u88 88),(R Z5040 u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R Z6394 u24 24) u88 88),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2678,(R Z7677 u92 92),Z2678,Z2678⟩,Z3555⟩,⟨⟨Z618,Z5350,Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6765 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2885 u24 24),Z3817⟩,⟨⟨(R Z810 u112 112),(R (R Z5833 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2022,(R Z7046 u104 104),Z2022,Z2022⟩,(R u63 Z3127 63),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4454 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R (R Z5869 u48 48) u112 112),Z922,Z922⟩,⟨(R (R Z2131 u97 97) u106 106),Z7159,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R Z3202 u30 30)⟩,⟨⟨Z247,(R (R Z4890 u48 48) u112 112),Z247,Z247⟩,⟨(R u94 Z1107 94),Z6172,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u49 Z2509 49),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3359⟩,⟨⟨(R u65 Z450 65),(R (R Z5168 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,Z6580,Z1393,Z1393⟩,(R u113 Z2744 113),Z3620⟩,⟨⟨Z702,(R (R Z5504 u48 48) u112 112),Z702,Z702⟩,⟨(R Z1788 u36 36),(R (R Z6887 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2953 113),Z3878⟩⟩,⟨⟨⟨Z88,Z4646,Z88,Z88⟩,⟨Z973,Z6000,Z973,Z973⟩,⟨(R u44 Z2193 44),(R (R Z7214 u24 24) u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z294 u66 66),Z4934,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1168,Z6272,Z1168,Z1168⟩,⟨(R u49 Z2543 49),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3451⟩,⟨⟨(R u15 Z517 15),Z5245,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1469 u30 30),(R Z6632 u104 104),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u102 Z2793 102),Z3694⟩,⟨⟨(R u79 Z742 79),Z5661,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),(R (R Z6918 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z3012 u106 106) u114 114),Z3998⟩⟩,⟨⟨⟨Z152,(R (R Z4747 u48 48) u112 112),Z152,Z152⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z6047 u24 24) u88 88),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u44 Z2258 44),Z7305,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u127 Z3258 127)⟩,⟨⟨Z349,Z5000,Z349,Z349⟩,⟨(R u90 Z1271 90),(R (R Z6368 u24 24) u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2634 113),(R Z7656 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3510⟩,⟨⟨(R u44 Z581 44),(R Z5296 u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u94 Z1536 94),Z6712,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u127 Z2847 127),Z3771⟩,⟨⟨(R u15 Z759 15),(R (R Z5747 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1959 102),(R Z6976 u92 92),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3086,Z4138⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4784,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1065,Z6100,Z1065,Z1065⟩,⟨Z2355,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2355,Z2355⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5047 u48 48) u112 112),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1341,(R (R Z6399 u24 24) u88 88),Z1341,Z1341⟩,⟨(R u100 Z2683 100),(R Z7687 u92 92),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3561⟩,⟨⟨(R u15 Z632 15),(R (R Z5393 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2907 u88 88),Z3829⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),Z7051,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3140 63),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4494,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z5954,Z950,Z950⟩,⟨(R u44 Z2137 44),Z7186,(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u94 Z3212 94)⟩,⟨⟨Z261,Z4904,Z261,Z261⟩,⟨(R u94 Z1111 94),(R Z6186 u92 92),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u49 Z2514 49),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3380⟩,⟨⟨Z472,(R (R Z5187 u48 48) u112 112),Z472,Z472⟩,⟨Z1402,Z6596,Z1402,Z1402⟩,Z2755,Z3649⟩,⟨⟨(R u94 Z711 94),Z5605,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u100 Z1798 100),Z6897,(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2961,Z3884⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4678 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,Z6008,Z980,Z980⟩,⟨Z2209,(R Z7234 u92 92),Z2209,Z2209⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z314 15),Z4941,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1179 u88 88),(R (R Z6294 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2550 49),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3460⟩,⟨⟨(R u79 Z539 79),Z5256,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1479 94),(R Z6648 u104 104),(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R Z2801 u114 114),Z3703⟩,⟨⟨(R u79 Z746 79),Z5695,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1900 102),Z6944,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3045 127),Z4030⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4751,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1023,Z6070,Z1023,Z1023⟩,⟨Z2300,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2300,Z2300⟩,(R u127 Z3263 127)⟩,⟨⟨Z360,Z5009,Z360,Z360⟩,⟨Z1287,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1287,Z1287⟩,⟨Z2647,(R Z7663 u92 92),Z2647,Z2647⟩,Z3528⟩,⟨⟨Z593,(R (R Z5307 u48 48) u112 112),Z593,Z593⟩,⟨(R u94 Z1540 94),Z6730,(R u94 Z1540 94),(R u94 Z1540 94)⟩,Z2855,Z3793⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1970 102),(R Z6981 u92 92),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3108,Z4170⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4809 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1072,(R Z6122 u92 92),Z1072,Z1072⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z7410 u24 24) u88 88),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3319⟩,⟨⟨(R u1 Z411 1),Z5054,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1355,Z6428,Z1355,Z1355⟩,⟨(R u100 Z2693 100),(R Z7829 u104 104),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3582⟩,⟨⟨(R u79 Z648 79),Z5409,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z6802 u24 24) u88 88),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R (R Z2911 u88 88) u104 104),Z3842⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5845 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z7083 u24 24) u88 88) u92 92),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,(R u127 Z3162 127),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4522,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,Z5970,Z961,Z961⟩,⟨Z2143,(R (R (R Z7203 u24 24) u88 88) u92 92),Z2143,Z2143⟩,(R u94 Z3218 94)⟩,⟨⟨(R Z272 u38 38),Z4919,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1125 u88 88),Z6210,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u113 Z2530 113),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3397⟩,⟨⟨(R Z484 u26 26),Z5207,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1412,Z6608,Z1412,Z1412⟩,(R Z2776 u38 38),Z3665⟩,⟨⟨Z719,(R (R (R Z5634 u48 48) u106 106) u112 112),Z719,Z719⟩,⟨(R Z1817 u97 97),(R Z6905 u92 92),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R Z2988 u26 26),Z3907⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4718 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,Z6022,Z990,Z990⟩,⟨(R Z2236 u108 108),(R Z7274 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z4962 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1247,Z6314,Z1247,Z1247⟩,⟨(R u49 Z2610 49),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3488⟩,⟨⟨(R u79 Z550 79),Z5265,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z6668,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,(R u63 Z2821 63),Z3729⟩,⟨⟨(R u79 Z750 79),(R (R Z5728 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1907 102),(R (R Z6951 u24 24) u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R u127 Z3056 127),Z4050⟩⟩,⟨⟨⟨Z172,Z4771,Z172,Z172⟩,⟨Z1046,(R Z6075 u104 104),Z1046,Z1046⟩,⟨Z2321,(R (R Z7319 u24 24) u88 88),Z2321,Z2321⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z378 u24 24),(R (R Z5032 u48 48) u112 112),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1322 90),(R (R Z6380 u24 24) u88 88),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2670 u36 36),(R (R Z7669 u92 92) u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3539⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z5312,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z6746,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,(R Z2881 u24 24),Z3800⟩,⟨⟨(R u79 Z787 79),(R (R Z5824 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2001,(R (R Z7039 u24 24) u88 88),Z2001,Z2001⟩,(R (R Z3121 u92 92) u108 108),Z4186⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4845 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1082,(R Z6142 u104 104),Z1082,Z1082⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7432 u92 92),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3325⟩,⟨⟨(R u1 Z426 1),(R (R Z5069 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,(R Z6464 u92 92),Z1366,Z1366⟩,(R u49 Z2706 49),Z3595⟩,⟨⟨(R u79 Z659 79),(R (R Z5439 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1648 94),(R (R Z6822 u92 92) u104 104),(R u94 Z1648 94),(R u94 Z1648 94)⟩,(R u49 Z2921 49),Z3849⟩,⟨⟨(R Z885 u26 26),(R Z5850 u106 106),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2104,(R (R Z7091 u24 24) u88 88),Z2104,Z2104⟩,(R u127 Z3166 127),(R (R Z4298 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4422,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z901 90),(R (R Z5863 u48 48) u112 112),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2125,(R Z7114 u92 92),Z2125,Z2125⟩,(R Z3199 u30 30)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z6162,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3353⟩,⟨⟨(R u65 Z446 65),Z5125,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1389 u92 92),Z6572,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u113 Z2732 113),Z3617⟩,⟨⟨(R Z692 u30 30),(R Z5492 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1765,Z6878,Z1765,Z1765⟩,(R u113 Z2946 113),Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4550,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5994,Z969,Z969⟩,⟨Z2155,(R (R Z7211 u24 24) u88 88),Z2155,Z2155⟩,Z3224⟩,⟨⟨(R u102 Z288 102),Z4929,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1153 u24 24),(R (R Z6238 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2538 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3420⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R Z5240 u106 106),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨Z1447,Z6624,Z1447,Z1447⟩,(R u102 Z2787 102),Z3690⟩,⟨⟨(R u15 Z734 15),(R (R Z5649 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z6914,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,(R u90 Z2995 90),Z3978⟩⟩,⟨⟨⟨Z139,Z4739,Z139,Z139⟩,⟨Z1006,Z6042,Z1006,Z1006⟩,⟨(R u44 Z2245 44),(R (R Z7293 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z343 79),Z4989,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1264 90),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2624 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3496⟩,⟨⟨Z565,(R (R Z5288 u48 48) u112 112),Z565,Z565⟩,⟨(R u94 (R u90 Z1532 90) 94),Z6700,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,(R u127 Z2840 127),Z3763⟩,⟨⟨(R u79 Z755 79),(R (R Z5739 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 (R u98 Z1955 98) 102),(R (R Z6958 u24 24) u88 88),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,Z3068,Z4118⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4780 u48 48) u112 112),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1053,Z6088,Z1053,Z1053⟩,⟨Z2347,(R (R (R Z7399 u24 24) u88 88) u92 92),Z2347,Z2347⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z401 u104 104),(R Z5041 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z6395 u24 24) u88 88),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u100 Z2679 100),(R Z7682 u92 92),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3557⟩,⟨⟨(R u15 Z621 15),(R (R Z5369 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6777,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2886,Z3823⟩,⟨⟨Z811,(R (R Z5834 u48 48) u112 112),Z811,Z811⟩,⟨(R Z2024 u104 104),Z7047,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3128 63),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4466,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R (R Z5870 u48 48) u112 112),Z941,Z941⟩,⟨(R (R Z2133 u97 97) u106 106),Z7173,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R Z3203 u30 30)⟩,⟨⟨Z249,(R (R Z4894 u48 48) u112 112),Z249,Z249⟩,⟨Z1108,(R (R Z6178 u24 24) u88 88),Z1108,Z1108⟩,⟨(R u49 Z2511 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3372⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,Z6587,Z1399,Z1399⟩,(R u113 Z2745 113),Z3642⟩,⟨⟨(R u94 Z705 94),(R (R Z5505 u48 48) u112 112),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1789 u36 36),Z6892,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2955 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z974,(R Z6002 u104 104),Z974,Z974⟩,⟨(R u44 Z2198 44),(R Z7229 u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u63 Z3237 63)⟩,⟨⟨Z300,Z4935,Z300,Z300⟩,⟨Z1171,Z6280,Z1171,Z1171⟩,⟨(R u49 Z2545 49),(R (R Z7543 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3452⟩,⟨⟨(R u15 Z518 15),Z5246,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1470 u30 30),(R Z6638 u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2794,Z3696⟩,⟨⟨(R u79 Z743 79),(R (R Z5683 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),(R (R Z6932 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3018,Z4002⟩⟩,⟨⟨⟨Z158,Z4748,Z158,Z158⟩,⟨(R Z1020 u92 92),(R Z6054 u92 92),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R (R Z7308 u24 24) u88 88) u92 92),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,(R u127 Z3259 127)⟩,⟨⟨Z353,Z5004,Z353,Z353⟩,⟨Z1273,(R (R Z6370 u24 24) u88 88),Z1273,Z1273⟩,⟨(R u113 Z2635 113),(R Z7657 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3517⟩,⟨⟨(R u44 Z584 44),(R (R Z5299 u48 48) u112 112),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z6713,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,(R u127 Z2849 127),Z3773⟩,⟨⟨(R u15 Z760 15),(R (R Z5748 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 (R u98 Z1967 98) 102),(R Z6978 u92 92),(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,(R u44 Z3087 44),Z4142⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4788,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1069,Z6102,Z1069,Z1069⟩,⟨Z2358,(R (R Z7407 u24 24) u88 88),Z2358,Z2358⟩,(R Z3316 u112 112)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5051 u48 48) u112 112),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1343,(R (R Z6400 u24 24) u88 88),Z1343,Z1343⟩,⟨(R u100 Z2690 100),Z7793,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3572⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5399 u48 48) u106 106) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6797 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2908 u88 88) u104 104),Z3830⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5840 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R (R Z7068 u24 24) u88 88),Z2029,Z2029⟩,(R u127 Z3151 127),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4498 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z951,Z5958,Z951,Z951⟩,⟨(R u44 Z2139 44),(R (R Z7188 u24 24) u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u94 Z3213 94)⟩,⟨⟨Z264,Z4908,Z264,Z264⟩,⟨(R u94 Z1119 94),Z6200,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u49 Z2515 49),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3392⟩,⟨⟨(R Z480 u26 26),(R (R Z5188 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1403,Z6600,Z1403,Z1403⟩,Z2764,Z3651⟩,⟨⟨(R u94 Z714 94),Z5606,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u100 Z1799 100),Z6898,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2965,Z3885⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4694 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z984,Z6015,Z984,Z984⟩,⟨Z2229,(R Z7235 u92 92),Z2229,Z2229⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z317 15),(R (R Z4948 u48 48) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1180 u88 88),(R (R Z6296 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2594,(R (R (R Z7548 u24 24) u88 88) u104 104),Z2594,Z2594⟩,Z3462⟩,⟨⟨(R u79 Z543 79),Z5260,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1481 94),(R Z6652 u104 104),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2806,Z3725⟩,⟨⟨(R u79 Z747 79),(R (R Z5698 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1901 102),(R (R Z6946 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3049 127),(R (R Z4034 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4753,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1025,Z6071,Z1025,Z1025⟩,⟨Z2303,(R (R Z7316 u24 24) u88 88),Z2303,Z2303⟩,Z3264⟩,⟨⟨Z366,Z5010,Z366,Z366⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2652,(R Z7664 u92 92),Z2652,Z2652⟩,Z3531⟩,⟨⟨Z602,(R (R Z5308 u48 48) u112 112),Z602,Z602⟩,⟨(R u94 Z1542 94),Z6731,(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2859,Z3794⟩,⟨⟨(R u15 Z766 15),(R Z5820 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z7018 u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R Z3118 u108 108),(R (R Z4174 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4812,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1074,(R Z6123 u92 92),Z1074,Z1074⟩,⟨(R u102 Z2382 102),(R Z7411 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3320⟩,⟨⟨(R u1 Z414 1),Z5056,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,Z6442,Z1356,Z1356⟩,⟨(R Z2695 u114 114),Z7839,(R Z2695 u114 114),(R Z2695 u114 114)⟩,Z3585⟩,⟨⟨(R u79 Z656 79),(R (R Z5412 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z6803 u24 24) u88 88),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,Z2912,Z3843⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7086 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3163 127),Z4282⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4534,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z964,(R (R Z5974 u24 24) u88 88),Z964,Z964⟩,⟨Z2146,(R (R Z7206 u24 24) u88 88),Z2146,Z2146⟩,(R u94 Z3219 94)⟩,⟨⟨Z275,Z4922,Z275,Z275⟩,⟨Z1129,Z6212,Z1129,Z1129⟩,⟨(R u113 Z2531 113),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3399⟩,⟨⟨(R Z485 u26 26),(R (R Z5218 u48 48) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1413,Z6615,Z1413,Z1413⟩,(R Z2778 u38 38),Z3668⟩,⟨⟨(R u15 Z726 15),(R Z5636 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 (R u98 Z1847 98) 100),Z6908,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,(R Z2989 u26 26),Z3911⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z992 u24 24),Z6024,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2237 u108 108),Z7279,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z334 79),Z4963,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1256 u26 26),(R Z6322 u104 104),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2619,(R (R Z7555 u24 24) u88 88),Z2619,Z2619⟩,Z3489⟩,⟨⟨(R u79 Z551 79),Z5266,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1528 94),Z6670,(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u63 Z2824 63),Z3739⟩,⟨⟨(R u79 Z751 79),Z5730,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R (R (R Z6952 u24 24) u88 88) u104 104),Z1911,Z1911⟩,(R u127 Z3057 127),Z4054⟩⟩,⟨⟨⟨Z173,Z4772,Z173,Z173⟩,⟨Z1048,(R Z6076 u104 104),Z1048,Z1048⟩,⟨Z2342,(R Z7339 u92 92),Z2342,Z2342⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z379 u24 24),Z5034,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1323 90),(R (R Z6388 u24 24) u88 88),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2671 u36 36),(R (R Z7671 u92 92) u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3540⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z5323 u48 48) u112 112),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u94 Z1546 94),(R (R Z6750 u24 24) u88 88),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R Z2882 u24 24),Z3810⟩,⟨⟨(R u79 Z789 79),Z5825,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2002,(R Z7041 u92 92),Z2002,Z2002⟩,(R (R Z3122 u92 92) u108 108),Z4190⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4855 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1083,(R Z6144 u104 104),Z1083,Z1083⟩,⟨Z2401,(R Z7433 u92 92),Z2401,Z2401⟩,Z3326⟩,⟨⟨(R u65 Z434 65),Z5071,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1367,(R Z6483 u92 92),Z1367,Z1367⟩,(R u49 Z2707 49),Z3613⟩,⟨⟨(R u79 Z660 79),(R (R Z5450 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z6825 u92 92),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R u49 Z2927 49),Z3854⟩,⟨⟨(R Z886 u26 26),(R (R Z5853 u48 48) u112 112),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2107,(R (R Z7092 u24 24) u88 88),Z2107,Z2107⟩,Z3175,Z4302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24817 ok24817)
