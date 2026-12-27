import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s21314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549404860444) (lf 57349) (lf 57349)) (node (lf 63225610018867) (lf 1135030259721961500) (lf 63225610018867) (lf 63225610018867)) (node (lf 9224371956382669815962) (lf 882786900220870676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445872513900345131228)) (node (node (lf 1138699) (lf 1135020368882270286) (lf 1138699) (lf 1138699)) (node (lf 16711622839) (lf 136347495530548) (lf 16711622839) (lf 16711622839)) (node (lf 7047258181) (lf 891820487754694724) (lf 7047258181) (lf 7047258181)) (lf 3408159)) (node (node (lf 10268893331) (lf 1116992771199516688) (lf 10268893331) (lf 10268893331)) (node (lf 125357547602052) (lf 1135030264822464608) (lf 125357547602052) (lf 125357547602052)) (node (lf 138554371817700) (lf 8117513229723985657876) (lf 138554371817700) (lf 138554371817700)) (lf 3277139)) (node (node (lf 2214797329) (lf 981868287690899480) (lf 2214797329) (lf 2214797329)) (node (lf 1089990970954113218) (lf 103363489030204) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 7305757431078695960632) (lf 16577880279) (lf 16577880279)) (lf 3473791))) (node (node (node (lf 1204363) (lf 13086916660) (lf 1204363) (lf 1204363)) (node (lf 33538661834773) (lf 1135009369000722478) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555702301) (lf 945846091097194532) (lf 53332555702301) (lf 53332555702301)) (lf 2056439)) (node (node (lf 1155210) (lf 119859854573658) (lf 1155210) (lf 1155210)) (node (lf 138001260109979) (lf 138546787516468) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547813) (lf 990907376138420306) (lf 16443547813) (lf 16443547813)) (lf 3506477)) (node (node (lf 3825410057) (lf 1117015860944044048) (lf 3825410057) (lf 3825410057)) (node (lf 15638012101) (lf 1135026961187029068) (lf 15638012101) (lf 15638012101)) (node (lf 13577380161132323242088) (lf 7305739405685070168100) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375457)) (node (node (lf 10773348927598900822020) (lf 1116976278525575192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7852433477) (lf 1044916484390510612) (lf 7852433477) (lf 7852433477)) (node (lf 141303956283625) (lf 8707809066472044118084) (lf 141303956283625) (lf 141303956283625)) (lf 13086916624))) (node (node (node (lf 13221568645) (lf 102265520750650) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593337364) (lf 123151745450030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778327) (lf 891806194103533610) (lf 778327) (lf 778327)) (lf 2105569)) (node (node (lf 5570207763) (lf 963853888912556048) (lf 5570207763) (lf 5570207763)) (node (lf 68723570810909) (lf 9150593966940080570422) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266164902) (lf 8560027921910960783380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035)) (node (node (lf 3959644179) (lf 109961363701784) (lf 3959644179) (lf 3959644179)) (node (lf 51132458688581) (lf 123152819290196) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880243) (lf 8560235096289913225252) (lf 16577880243) (lf 16577880243)) (lf 3309929)) (node (node (lf 1351817) (lf 136347495333916) (lf 1351817) (lf 1351817)) (node (lf 1108007568553853078) (lf 1044946171204460618) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980599003) (lf 107212584878104))) (node (node (node (lf 13355786375) (lf 138551888470140) (lf 13355786375) (lf 13355786375)) (node (lf 135801968320663) (lf 1116992771199516724) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925349) (lf 882806691430170680) (lf 1925349) (lf 1925349)) (lf 3440913)) (node (node (lf 29139004465157) (lf 7516569616) (lf 29139004465157) (lf 29139004465157)) (node (lf 680003) (lf 117661166649420) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 9002812830075578630164) (lf 15906726091) (lf 15906726091)) (lf 3260743)) (node (node (lf 221199) (lf 819738700165857304) (lf 221199) (lf 221199)) (node (lf 8781650092016033906830) (lf 1135030259722092640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187076642734132) (lf 8560118005998136262698) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3252619)) (node (node (lf 1053944578863022218) (lf 138546787221532) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1549304248956256280) (lf 1062926487001071624) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 139105067245805) (lf 100066497314844)))) (node (node (node (node (lf 155655) (lf 10939367470) (lf 155655) (lf 155655)) (node (lf 92487031319405306755432466) (lf 13422198830) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725987057755) (lf 990873291277959188) (lf 68725987057755) (lf 68725987057755)) (lf 9335178535360133824700)) (node (node (lf 10403029131) (lf 10939662420) (lf 10403029131) (lf 10403029131)) (node (lf 16711622809) (lf 117653516222516) (lf 16711622809) (lf 16711622809)) (node (lf 7315693605) (lf 1044942875085570116) (lf 7315693605) (lf 7315693605)) (lf 3522847)) (node (node (lf 12282159251) (lf 136352864600080) (lf 12282159251) (lf 12282159251)) (node (lf 12027736546106338197510) (lf 113255335444556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16913375460) (lf 6789149506826970382372) (lf 16913375460) (lf 16913375460)) (lf 3277145)) (node (node (lf 15100813465) (lf 1134990677303197720) (lf 15100813465) (lf 15100813465)) (node (lf 8929206034056095482002) (lf 111060070424650) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 8707746009480191049784) (lf 16577650871) (lf 16577650871)) (lf 89620398407696))) (node (node (node (lf 1597587) (lf 123158389325876) (lf 1597587) (lf 1597587)) (node (lf 64324987412501) (lf 136352864600110) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718556701) (lf 1098968478428069924) (lf 68725718556701) (lf 68725718556701)) (lf 1153058960071049438)) (node (node (lf 3154255887) (lf 1117015865977405536) (lf 3154255887) (lf 3154255887)) (node (lf 1126003273486450842) (lf 109963377213494) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7047274535) (lf 1062970467734618204) (lf 7047274535) (lf 7047274535)) (lf 3457327)) (node (node (lf 88520954912905) (lf 83566373601304) (lf 88520954912905) (lf 88520954912905)) (node (lf 1044945627757707400) (lf 136347495825484) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657395039200706664) (lf 9002839860469435924516) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3490145)) (node (node (lf 10847144912192639614982) (lf 102258474074140) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132995510293) (lf 882798991828877354) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445854497302812360888) (lf 8707908145663846449220) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 123156241842192))) (node (node (node (lf 11074183301) (lf 107214866645050) (lf 11074183301) (lf 11074183301)) (node (lf 30239992635415) (lf 1008923970718318638) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827031) (lf 1062942979943923754) (lf 1827031) (lf 1827031)) (lf 3227907)) (node (node (lf 10403094675) (lf 1134990677302771728) (lf 10403094675) (lf 10403094675)) (node (lf 516155) (lf 109963645648954) (lf 516155) (lf 516155)) (node (lf 1621361843598311524) (lf 9002758786880050085908) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3522875)) (node (node (lf 12550627467) (lf 1008889885857529880) (lf 12550627467) (lf 12550627467)) (node (lf 1495254456089550922) (lf 138546787516500) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 2007157) (lf 8707908128071660404772) (lf 2007157) (lf 2007157)) (lf 3408241)) (node (node (lf 1908921) (lf 102260219002908) (lf 1908921) (lf 1908921)) (node (lf 5839167513) (lf 1062977062656868447) (lf 5839167513) (lf 5839167513)) (lf 16846250203) (lf 963877532842246168))) (node (node (node (lf 13355901063) (lf 119859854393420) (lf 13355901063) (lf 13355901063)) (node (lf 1107986675685179542) (lf 102262098051124) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1925351) (lf 990893082487259192) (lf 1925351) (lf 1925351)) (lf 3522835)) (node (node (lf 83418980840616371454885892) (lf 102258474123280) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1728707) (lf 113263120121934) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 8560117993903508357140) (lf 16846250187) (lf 16846250187)) (lf 3195211)) (node (node (lf 86441664369572614215221262) (lf 8264979098121896673304) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1835214) (lf 666607518017028104) (lf 1835214) (lf 1835214)) (node (lf 1135043461982863588) (lf 6936804531906789441586) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3187075)) (node (node (lf 7315365931) (lf 123151745450012) (lf 7315365931) (lf 7315365931)) (node (lf 51133398212635) (lf 7231790284410349322248) (lf 51133398212635) (lf 51133398212635)) (lf 139105067180221) (lf 113260637044764)))) (node (node (node (node (lf 1138821) (lf 13086916654) (lf 1138821) (lf 1138821)) (node (lf 1089971177395601554) (lf 7516618798) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398294557) (lf 747687707492532260) (lf 51133398294557) (lf 51133398294557)) (lf 1056879)) (node (node (lf 13624270987) (lf 138551552344148) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124558541550665770) (lf 138546787287092) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15906709733) (lf 1044943974597197894) (lf 15906709733) (lf 15906709733)) (lf 3326245)) (node (node (lf 14429905047) (lf 123151745450000) (lf 14429905047) (lf 14429905047)) (node (lf 127007486189767) (lf 123151745450060) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211023) (lf 7305712384087305895972) (lf 7584211023) (lf 7584211023)) (lf 3391835)) (node (node (lf 319523) (lf 1116976278525345816) (lf 319523) (lf 319523)) (node (lf 5704933397) (lf 129751768203359) (lf 5704933397) (lf 5704933397)) (node (lf 8121131113) (lf 9003002001051137835064) (lf 8121131113) (lf 8121131113)) (lf 100066497314832))) (node (node (node (lf 2483101701) (lf 107214598144054) (lf 2483101701) (lf 2483101701)) (node (lf 31339638464533) (lf 7516815406) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103322218715) (lf 882796795825520678) (lf 139103322218715) (lf 139103322218715)) (lf 8658034801)) (node (node (lf 13892706439) (lf 1135043456478969976) (lf 13892706439) (lf 13892706439)) (node (lf 4094124085) (lf 100063074943030) (lf 4094124085) (lf 4094124085)) (node (lf 16040927463) (lf 1099008060846669932) (lf 16040927463) (lf 16040927463)) (lf 3375413)) (node (node (lf 720660063086346376) (lf 963853888912588824) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99740291233316286277107722) (lf 1135020364117213262) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7986896947) (lf 9002857874867945439268) (lf 7986896947) (lf 7986896947)) (lf 3195235)) (node (node (lf 11208532105) (lf 7516569628) (lf 11208532105) (lf 11208532105)) (node (lf 5839052823) (lf 945863680263340100) (lf 5839052823) (lf 5839052823)) (node (lf 1153058410180968632) (lf 8707809069770579001418) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 138551552344080))) (node (node (node (lf 2617319431) (lf 1135009371618508858) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407855638) (lf 123152819290158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248821469) (lf 882803392895287346) (lf 17248821469) (lf 17248821469)) (lf 3326211)) (node (node (lf 14161207443) (lf 123151744991248) (lf 14161207443) (lf 14161207443)) (node (lf 1548449) (lf 102260219150394) (lf 1548449) (lf 1548449)) (node (lf 15638241481) (lf 9002776801278559600660) (lf 15638241481) (lf 15638241481)) (lf 3195205)) (node (node (lf 10478164982626875818004) (lf 837753097467363352) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12322920488879339913230) (lf 1117010363386036310) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867093) (lf 6789203551122010554406) (lf 68727597867093) (lf 68727597867093)) (lf 3506545)) (node (node (lf 1400875) (lf 136352864600092) (lf 1400875) (lf 1400875)) (node (lf 8120967253) (lf 828739306377379848) (lf 8120967253) (lf 8120967253)) (lf 68727732084845) (lf 89620399128600))) (node (node (node (lf 1188963496369373188) (lf 138551552344140) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 66524279136309) (lf 123158724870196) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925315) (lf 882808890453426236) (lf 1925315) (lf 1925315)) (lf 3293461)) (node (node (lf 83572884127876) (lf 5637570576) (lf 83572884127876) (lf 83572884127876)) (node (lf 11953940561512599404548) (lf 13422690388) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1941613) (lf 7748479269057321205780) (lf 1941613) (lf 1941613)) (lf 3342667)) (node (node (lf 1269911) (lf 963880281621315608) (lf 1269911) (lf 1269911)) (node (lf 63228026200147) (lf 1044909887320743944) (lf 63228026200147) (lf 63228026200147)) (node (lf 138555110105316) (lf 8707691962986127622194) (lf 138555110105316) (lf 138555110105316)) (lf 3416479)) (node (node (lf 164933992415268) (lf 1008923970718318620) (lf 164933992415268) (lf 164933992415268)) (node (lf 138003542139091) (lf 9002839845076273135624) (lf 138003542139091) (lf 138003542139091)) (lf 141304224719037) (lf 117660831105052)))) (node (node (node (node (lf 1138823) (lf 136350381572142) (lf 1138823) (lf 1138823)) (node (lf 31339638579237) (lf 102259682132014) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555767885) (lf 846766899294863396) (lf 53332555767885) (lf 53332555767885)) (lf 115457138689183988937637950)) (node (node (lf 7453250302387237781643) (lf 1117010368419266646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916399648923) (lf 123152819290164) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443613413) (lf 990902978091909194) (lf 16443613413) (lf 16443613413)) (lf 3244331)) (node (node (lf 31337759285257) (lf 1008923970718318608) (lf 31337759285257) (lf 31337759285257)) (node (lf 13490512069) (lf 1008923970718318668) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 8707664933691781955620) (lf 16040911055) (lf 16040911055)) (lf 3178845)) (node (node (lf 1368227) (lf 9150548914451132366872) (lf 1368227) (lf 1368227)) (node (lf 46734814781461) (lf 891794096455729172) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950943288) (lf 7748515319844572790844) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 13086851088))) (node (node (node (lf 4630814725) (lf 100066497790006) (lf 4630814725) (lf 4630814725)) (node (lf 64325524299813) (lf 1117005965339246638) (lf 64325524299813) (lf 64325524299813)) (node (lf 16913244378) (lf 801734201555959850) (lf 16913244378) (lf 16913244378)) (lf 17249050849)) (node (node (lf 149535729000462) (lf 83566373568528) (lf 149535729000462) (lf 149535729000462)) (node (lf 8389107771) (lf 1135007169977679926) (lf 8389107771) (lf 8389107771)) (node (lf 16040911015) (lf 6936714443421567451156) (lf 16040911015) (lf 16040911015)) (lf 3473719)) (node (node (lf 828750302635262088) (lf 1134990677302804504) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1053962173398212802) (lf 1117010363385823316) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846332147) (lf 8707745998485074772004) (lf 16846332147) (lf 16846332147)) (lf 3342691)) (node (node (lf 1908903) (lf 13422198812) (lf 1908903) (lf 1908903)) (node (lf 135804116066455) (lf 945864779774967878) (lf 135804116066455) (lf 135804116066455)) (lf 8255332411) (lf 878301993096364056))) (node (node (node (lf 4765048839) (lf 117661167542358) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669491) (lf 138546787516462) (lf 135802102669491) (lf 135802102669491)) (node (lf 942181) (lf 990889783952375858) (lf 942181) (lf 942181)) (lf 3293449)) (node (node (lf 1220629) (lf 5100650512) (lf 1220629) (lf 1220629)) (node (lf 140750106329248) (lf 9150593969139103825978) (lf 140750106329248) (lf 140750106329248)) (node (lf 7315742763) (lf 7305712375291212873748) (lf 7315742763) (lf 7315742763)) (lf 3342661)) (node (node (lf 10478164998020239958036) (lf 963853888912785432) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16040714439) (lf 9298167939321234718810) (lf 16040714439) (lf 16040714439)) (node (lf 112434676557187077582389332) (lf 6789203553321033809962) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3195253)) (node (node (lf 90068884532267569981440010) (lf 119852807847964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1549304248956272724) (lf 909804099670196232) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 114852675792889672658288700) (lf 1134996726496591896))) (node (node (node (lf 10268778629) (lf 113260637323342) (lf 10268778629) (lf 10268778629)) (node (lf 1515703) (lf 5637767220) (lf 1515703) (lf 1515703)) (node (lf 8929278100447367282850) (lf 990895281510514748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440925)) (node (node (lf 3691192343) (lf 136347495333904) (lf 3691192343) (lf 3691192343)) (node (lf 125357748953282) (lf 117661166862422) (lf 125357748953282) (lf 125357748953282)) (node (lf 8389533805) (lf 8117450179329202356244) (lf 8389533805) (lf 8389533805)) (lf 3539279)) (node (node (lf 999887088542466190) (lf 1135017067461705752) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 102158438020456222141603906) (lf 91268861124646) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 9002857882564526833714) (lf 16712130803) (lf 16712130803)) (lf 3539325)) (node (node (lf 11142328850567594852366) (lf 1117012562409111580) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029675210) (lf 765693309909024788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139104664527069) (lf 123158389325852))))) (node (node (node (node (node (lf 155653) (lf 10939170862) (lf 155653) (lf 155653)) (node (lf 32439150206995) (lf 136347495825436) (lf 32439150206995) (lf 32439150206995)) (node (lf 1810525) (lf 891794099475628052) (lf 1810525) (lf 1810525)) (lf 9445872513900345131196)) (node (node (lf 2885804043) (lf 117660831105108) (lf 2885804043) (lf 2885804043)) (node (lf 136901614297241) (lf 138546787221556) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047258149) (lf 909834886264209476) (lf 7047258149) (lf 7047258149)) (lf 3440927)) (node (node (lf 10268893319) (lf 13422395408) (lf 10268893319) (lf 10268893319)) (node (lf 1630279) (lf 136352864600176) (lf 1630279) (lf 1630279)) (node (lf 15906717924) (lf 8707809040083765051412) (lf 15906717924) (lf 15906717924)) (lf 3342675)) (node (node (lf 6509830169) (lf 1008889885857775640) (lf 6509830169) (lf 6509830169)) (node (lf 981902380672499858) (lf 107761535541316) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 8707709980683172020280) (lf 16577880247) (lf 16577880247)) (lf 3506559))) (node (node (node (lf 1335435) (lf 119857706909748) (lf 1335435) (lf 1335435)) (node (lf 64325524299827) (lf 13422460974) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057693) (lf 990882087370981412) (lf 68725987057693) (lf 68725987057693)) (lf 2056431)) (node (node (lf 1155204) (lf 1117012567442522202) (lf 1155204) (lf 1155204)) (node (lf 138001260044443) (lf 1135043453861691444) (lf 138001260044443) (lf 138001260044443)) (node (lf 15369543845) (lf 1062964970176479314) (lf 15369543845) (lf 15369543845)) (lf 3359023)) (node (node (lf 84122774184073) (lf 1135030259721961488) (lf 84122774184073) (lf 84122774184073)) (node (lf 13490495625) (lf 123152819290188) (lf 13490495625) (lf 13490495625)) (node (lf 1657386792662171752) (lf 8117396144929766834212) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3408225)) (node (node (lf 125355399856260) (lf 1134990677303492632) (lf 125355399856260) (lf 125355399856260)) (node (lf 5704818709) (lf 1062930883168428052) (lf 5704818709) (lf 5704818709)) (node (lf 141303956283577) (lf 9002956971651933814852) (lf 141303956283577) (lf 141303956283577)) (lf 117660831105040))) (node (node (node (lf 10000375941) (lf 107214866579514) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 7516880942) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 945849389632077866) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 3422773267) (lf 1008889885857349648) (lf 3422773267) (lf 3422773267)) (node (lf 8389107741) (lf 9298167919530025418806) (lf 8389107741) (lf 8389107741)) (node (lf 1908841) (lf 8707601874500905631764) (lf 1908841) (lf 1908841)) (lf 3391803)) (node (node (lf 6107389979) (lf 83567984361496) (lf 6107389979) (lf 6107389979)) (node (lf 59928551710789) (lf 1117015860944044116) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315731) (lf 9002956954059747770404) (lf 16846315731) (lf 16846315731)) (lf 3342697)) (node (node (lf 1908901) (lf 138546787024924) (lf 1908901) (lf 1908901)) (node (lf 9076798001593970114710) (lf 1062960569982378058) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980598971) (lf 927848735823216664))) (node (node (node (lf 11208351879) (lf 113262784528460) (lf 11208351879) (lf 11208351879)) (node (lf 828762948696850582) (lf 109963645501492) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1990885) (lf 891813890684928056) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 46732801187861) (lf 136347495284752) (lf 46732801187861) (lf 46732801187861)) (node (lf 1614019) (lf 13422690380) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 6936804515414115024916) (lf 15906726059) (lf 15906726059)) (lf 3293511)) (node (node (lf 778267) (lf 819738702581776408) (lf 778267) (lf 778267)) (node (lf 15101190345) (lf 9298276029010826690656) (lf 15101190345) (lf 15101190345)) (node (lf 139104933028083) (lf 8707691958588081111082) (lf 139104933028083) (lf 139104933028083)) (lf 3375481)) (node (node (lf 1053944578863022218) (lf 113255335444508) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1794139) (lf 1098955284020101128) (lf 1794139) (lf 1794139)) (lf 139105067245789) (lf 102265520603164)))) (node (node (node (node (lf 286739) (lf 13086851118) (lf 286739) (lf 286739)) (node (lf 102816619585683) (lf 5100699694) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 1044916486806503444) (lf 53332555816989) (lf 53332555816989)) (lf 9445872510601273245884)) (node (node (lf 11476770955) (lf 13087146068) (lf 11476770955) (lf 11476770955)) (node (lf 16711622809) (lf 119852807913524) (lf 16711622809) (lf 16711622809)) (node (lf 7852564549) (lf 1062957273595084868) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 14429642899) (lf 138551887888400) (lf 14429642899) (lf 14429642899)) (node (lf 12027736550504384708614) (lf 1008919572671742028) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1957999) (lf 6789167521225479897124) (lf 1957999) (lf 1957999)) (lf 3293529)) (node (node (lf 1843361) (lf 963853888913047576) (lf 1843361) (lf 1843361)) (node (lf 6241820755) (lf 115458116935762) (lf 6241820755) (lf 6241820755)) (node (lf 9150697582724241866934) (lf 9002893914660080746552) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 107212584452112))) (node (node (node (lf 7158066364012550996100) (lf 10939662388) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538930286629) (lf 138551887888430) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718491165) (lf 765703205513674790) (lf 68725718491165) (lf 68725718491165)) (lf 8658067577)) (node (node (lf 5301739535) (lf 1135030264486920288) (lf 5301739535) (lf 5301739535)) (node (lf 1126003273486385306) (lf 109963377508406) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7449927751) (lf 1098999264753647708) (lf 7449927751) (lf 7449927751)) (lf 3506479)) (node (node (lf 101715631349909) (lf 109961363554328) (lf 101715631349909) (lf 101715631349909)) (node (lf 50033081294923) (lf 138546787516492) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990771) (lf 7231970443788607258660) (lf 1990771) (lf 1990771)) (lf 3514795)) (node (node (lf 15503646887) (lf 5100650524) (lf 15503646887) (lf 15503646887)) (node (lf 64327135043605) (lf 1044928579018416170) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284664) (lf 9003056050843736145988) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 10939662352))) (node (node (node (lf 13221666949) (lf 1008908582051905594) (lf 13221666949) (lf 13221666949)) (node (lf 65424633258023) (lf 117655261069358) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827023) (lf 1098971776962953258) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 12013707411) (lf 3489890320) (lf 12013707411) (lf 12013707411)) (node (lf 516151) (lf 109963645714490) (lf 516151) (lf 516151)) (node (lf 16712016103) (lf 6567806583544469602324) (lf 16712016103) (lf 16712016103)) (lf 3350935)) (node (node (lf 14698111115) (lf 83570400280600) (lf 14698111115) (lf 14698111115)) (node (lf 1495254456089550916) (lf 1135043453861691476) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 66528306159669) (lf 9003056033251550101540) (lf 66528306159669) (lf 66528306159669)) (lf 3441009)) (node (node (lf 1908873) (lf 13422395420) (lf 1908873) (lf 1908873)) (node (lf 8120967255) (lf 666609719791747080) (lf 8120967255) (lf 8120967255)) (lf 16846250171) (lf 981891931351760920))) (node (node (node (lf 13356032135) (lf 123158389325900) (lf 13356032135) (lf 13356032135)) (node (lf 1107986125593821334) (lf 1116994970222805044) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990887) (lf 1044936278015803448) (lf 1990887) (lf 1990887)) (lf 3178773)) (node (node (lf 83572884127876) (lf 13422198800) (lf 83572884127876) (lf 83572884127876)) (node (lf 1613893) (lf 117661166649428) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 8707691946493453205524) (lf 16846250155) (lf 16846250155)) (lf 3244363)) (node (node (lf 1319067) (lf 837753101091291160) (lf 1319067) (lf 1319067)) (node (lf 1835208) (lf 882780300131205128) (lf 1835208) (lf 1835208)) (node (lf 138555110105330) (lf 7305739413381651562546) (lf 138555110105330) (lf 138555110105330)) (lf 3219847)) (node (node (lf 7315365925) (lf 7516880924) (lf 7315365925) (lf 7315365925)) (node (lf 104576584825608357357961242) (lf 8707529810309797806088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067049149) (lf 113262784528412)))) (node (node (node (node (lf 1204357) (lf 117658683621422) (lf 1204357) (lf 1204357)) (node (lf 1089973376418857106) (lf 136347495333934) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605901) (lf 765702106002047012) (lf 68725718605901) (lf 68725718605901)) (lf 1007735)) (node (node (lf 11476885643) (lf 981902379597906006) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665754) (lf 1008923970718318644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443580645) (lf 1062958373106712646) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 7896026202252887867526) (lf 7516880912) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8486430125394151096454) (lf 7516880972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210991) (lf 7748434241857140441124) (lf 7584210991) (lf 7584210991)) (lf 3440987)) (node (node (lf 352291) (lf 1134990677303263256) (lf 352291) (lf 352291)) (node (lf 51132995625029) (lf 134149814779999) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 8707908139066776682552) (lf 66528306077753) (lf 66528306077753)) (lf 102265520603152))) (node (node (node (lf 4630585349) (lf 107214598209590) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864357) (lf 138546787221550) (lf 64325255864357) (lf 64325255864357)) (node (lf 138553499295962) (lf 891803995080278054) (lf 138553499295962) (lf 138553499295962)) (lf 8658034785)) (node (node (lf 113259295359110) (lf 1135043458626453624) (lf 113259295359110) (lf 113259295359110)) (node (lf 33539064504349) (lf 963870381587464246) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577798375) (lf 6272631656766815633428) (lf 16577798375) (lf 16577798375)) (lf 3424565)) (node (node (lf 828750302635278484) (lf 1008889885857382424) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 99740291233317385788735498) (lf 9298276019115222040654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255332403) (lf 7748515306650433257508) (lf 8255332403) (lf 8255332403)) (lf 3228003)) (node (node (lf 15637733541) (lf 136347495284764) (lf 15637733541) (lf 15637733541)) (node (lf 135804116164807) (lf 990899676537126980) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 9003002015344788996178) (lf 2056315) (lf 2056315)) (lf 107212584484888))) (node (node (node (lf 4764803079) (lf 13423108172) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407757334) (lf 1117015860944044078) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304993) (lf 891810592150044722) (lf 15101304993) (lf 15101304993)) (lf 3350935)) (node (node (lf 12013756563) (lf 3490037776) (lf 12013756563) (lf 12013756563)) (node (lf 2105533) (lf 1008908577555513402) (lf 2105533) (lf 2105533)) (node (lf 16712016073) (lf 6789203541226405904404) (lf 16712016073) (lf 16712016073)) (lf 3227973)) (node (node (lf 85837127663781805736280084) (lf 109961363750936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13893198023) (lf 1135024762163953750) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867061) (lf 6936777503711955402790) (lf 68727597867061) (lf 68727597867061)) (lf 3539313)) (node (node (lf 3959808043) (lf 138551887888412) (lf 3959808043) (lf 3959808043)) (node (lf 6510256153) (lf 846753704886894600) (lf 6510256153) (lf 6510256153)) (lf 68727329366109) (lf 107212585173016))) (node (node (node (lf 10268778631) (lf 113262784577614) (lf 10268778631) (lf 10268778631)) (node (lf 66524279136281) (lf 13422690356) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925283) (lf 891816089708183612) (lf 1925283) (lf 1925283)) (lf 3326229)) (node (node (lf 10000416900) (lf 119852807651344) (lf 10000416900) (lf 10000416900)) (node (lf 11953940565910645915652) (lf 136352864600148) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930667) (lf 8560136008302017871892) (lf 68727060930667) (lf 68727060930667)) (lf 3391821)) (node (node (lf 1269903) (lf 1008916277895102488) (lf 1269903) (lf 1269903)) (node (lf 50033483997203) (lf 1062924286098661384) (lf 50033483997203) (lf 50033483997203)) (node (lf 2023543) (lf 9002839868166017318962) (lf 2023543) (lf 2023543)) (lf 3441021)) (node (node (lf 25841409253391) (lf 117655261069340) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733439131) (lf 9002893888271801679880) (lf 121510733439131) (lf 121510733439131)) (lf 141304224653533) (lf 119857706909724)))) (node (node (node (node (lf 1204359) (lf 138549404860462) (lf 1204359) (lf 1204359)) (node (lf 31339638579221) (lf 1008908577555300398) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057749) (lf 882795696313892900) (lf 68725987057749) (lf 68725987057749)) (lf 2105595)) (node (node (lf 9463480452) (lf 1135024766928781398) (lf 9463480452) (lf 9463480452)) (node (lf 138001394393267) (lf 1117015860944044084) (lf 138001394393267) (lf 138001394393267)) (node (lf 15906676933) (lf 1044946173620453450) (lf 15906676933) (lf 15906676933)) (lf 3309867)) (node (node (lf 1677893641) (lf 117655261069328) (lf 1677893641) (lf 1677893641)) (node (lf 15638012103) (lf 1117010363385823308) (lf 15638012103) (lf 15638012103)) (node (lf 131407344877774) (lf 9002812838871671652388) (lf 131407344877774) (lf 131407344877774)) (lf 3244381)) (node (node (lf 1400995) (lf 1008889886931681304) (lf 1400995) (lf 1400995)) (node (lf 6241820741) (lf 909808494965243924) (lf 6241820741) (lf 6241820741)) (node (lf 136905775554793) (lf 9002893916859104002108) (lf 136905775554793) (lf 136905775554793)) (lf 113260637044752))) (node (node (node (lf 9463472261) (lf 1116999922186387510) (lf 9463472261) (lf 9463472261)) (node (lf 64325524299797) (lf 1135020364117164078) (lf 64325524299797) (lf 64325524299797)) (node (lf 16913268957) (lf 828755799320231978) (lf 16913268957) (lf 16913268957)) (lf 2105597)) (node (node (lf 1224996691971784712) (lf 819738698689216528) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 68723570860061) (lf 963870383332311094) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781959) (lf 7231862348601457147924) (lf 16577781959) (lf 16577781959)) (lf 3506487)) (node (node (lf 1269787) (lf 83566373748760) (lf 1269787) (lf 1269787)) (node (lf 981897982089117834) (lf 1135024762163740756) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662547) (lf 9002893903664964468772) (lf 16443662547) (lf 16443662547)) (lf 3178857)) (node (node (lf 15637880999) (lf 5637570588) (lf 15637880999) (lf 15637880999)) (node (lf 1108007568553951430) (lf 1044943972181205062) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8255135803) (lf 878304192119652376))) (node (node (node (lf 9597689991) (lf 119860190797914) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669479) (lf 1135043453861691438) (lf 135802102669479) (lf 135802102669479)) (node (lf 942183) (lf 1062947377990434866) (lf 942183) (lf 942183)) (lf 3326217)) (node (node (lf 29139004497941) (lf 5637521424) (lf 29139004497941) (lf 29139004497941)) (node (lf 565315) (lf 1116994970223247418) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 7748434233061047418900) (lf 7181262891) (lf 7181262891)) (lf 3162439)) (node (node (lf 270363) (lf 1008889885857579032) (lf 270363) (lf 270363)) (node (lf 13893165199) (lf 1117012562409291866) (lf 13893165199) (lf 13893165199)) (node (lf 112434676557187077582258228) (lf 6936804527508742930474) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3277173)) (node (node (lf 102266058326154) (lf 123151745384476) (lf 102266058326154) (lf 102266058326154)) (node (lf 1549291054145634328) (lf 945832896689225736) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 114852675792889672121417788) (lf 1135014318682636312))) (node (node (node (lf 13490004101) (lf 113262784806990) (lf 13490004101) (lf 13490004101)) (node (lf 12416639129) (lf 119852807847988) (lf 12416639129) (lf 12416639129)) (node (lf 1876069) (lf 1044938477039059004) (lf 1876069) (lf 1876069)) (lf 3473693)) (node (node (lf 5838675991) (lf 138546787024912) (lf 5838675991) (lf 5838675991)) (node (lf 109964384813188) (lf 1117010368754810966) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584194637) (lf 8560172037099036901396) (lf 7584194637) (lf 7584194637)) (lf 3162451)) (node (node (lf 2214830105) (lf 927825091357147160) (lf 2214830105) (lf 2214830105)) (node (lf 102157552558725185994768402) (lf 93467884380202) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 9002902918560800620594) (lf 16712130791) (lf 16712130791)) (lf 3359103)) (node (node (lf 11142328850567594819598) (lf 1135026961187029020) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191345281055680184474) (lf 801722106928054292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139104664527037) (lf 10939662364))))) (node (node (node (node (node (lf 286725) (lf 100066497314862) (lf 286725) (lf 286725)) (node (lf 63225878437907) (lf 1135043453861691420) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332555817045) (lf 909808497985142804) (lf 53332555817045) (lf 53332555817045)) (lf 9445872513900345000124)) (node (node (lf 5033517067) (lf 119859854393428) (lf 5033517067) (lf 5033517067)) (node (lf 1515673) (lf 113255335444532) (lf 1515673) (lf 1515673)) (node (lf 7852630117) (lf 945863683283238980) (lf 7852630117) (lf 7852630117)) (lf 3473695)) (node (node (lf 12282175639) (lf 13422460944) (lf 12282175639) (lf 12282175639)) (node (lf 12027736550504854511682) (lf 138551887888496) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16913375466) (lf 9002956945263654748180) (lf 16913375466) (lf 16913375466)) (lf 3178841)) (node (node (lf 6509830161) (lf 83570400526360) (lf 6509830161) (lf 6509830161)) (node (lf 1089988771729391762) (lf 108861047169094) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 9002857885863061717048) (lf 16577781975) (lf 16577781975)) (lf 3539327))) (node (node (node (lf 1597579) (lf 119859854393396) (lf 1597579) (lf 1597579)) (node (lf 29140480991253) (lf 117661166649390) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718556749) (lf 1044925282899525668) (lf 68725718556749) (lf 68725718556749)) (lf 2023663)) (node (node (lf 1140973579) (lf 1135026963804553306) (lf 1140973579) (lf 1140973579)) (node (lf 846779546229620890) (lf 837769591886659638) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9003074085041038983332) (lf 1098993767195508818) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408175)) (node (node (lf 101715094462613) (lf 1135043453861691408) (lf 101715094462613) (lf 101715094462613)) (node (lf 128106595131529) (lf 1117015860944044108) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657395039200723052) (lf 8560118002699601379364) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3440993)) (node (node (lf 1368103) (lf 9298275989428408090648) (lf 1368103) (lf 1368103)) (node (lf 7852433429) (lf 891802892548751396) (lf 7852433429) (lf 7852433429)) (node (lf 141303956185273) (lf 8560280149878373056580) (lf 141303956185273) (lf 141303956185273)) (lf 119857706909712))) (node (node (node (lf 11074117765) (lf 927843788759089210) (lf 11074117765) (lf 11074117765)) (node (lf 31339772796967) (lf 136347495596078) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843423) (lf 990885385905864746) (lf 1843423) (lf 1843423)) (lf 3187075)) (node (node (lf 82814444134824463330082835) (lf 83570400100368) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16980091067) (lf 1116992771199991862) (lf 16980091067) (lf 16980091067)) (node (lf 13282196226605860044900) (lf 9002749779680795328532) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440955)) (node (node (lf 12550627475) (lf 83568521232408) (lf 12550627475) (lf 12550627475)) (node (lf 59929625469003) (lf 1135030259721961556) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315699) (lf 8560280132286187012132) (lf 16846315699) (lf 16846315699)) (lf 3285391)) (node (node (lf 15637717129) (lf 1116992771199516700) (lf 15637717129) (lf 15637717129)) (node (lf 6510272597) (lf 1044950569250971730) (lf 6510272597) (lf 6510272597)) (lf 16846315739) (lf 107212584943640))) (node (node (node (lf 13355835527) (lf 13086916684) (lf 13355835527) (lf 13355835527)) (node (lf 1107986675685277862) (lf 102260219002932) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1876163) (lf 909828289194442808) (lf 1876163) (lf 1876163)) (lf 3490065)) (node (node (lf 83418980732527781374738436) (lf 138546786975760) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1630403) (lf 136352864600140) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 7231952420594004721684) (lf 16040943819) (lf 16040943819)) (lf 3342663)) (node (node (lf 188431) (lf 837753098675372056) (lf 188431) (lf 188431)) (node (lf 15034073288) (lf 1135043453861691504) (lf 15034073288) (lf 15034073288)) (node (lf 139104933028069) (lf 9002839863767970807850) (lf 139104933028069) (lf 139104933028069)) (lf 3424633)) (node (node (lf 4093992997) (lf 117653516222492) (lf 4093992997) (lf 4093992997)) (node (lf 51133398278219) (lf 6567707497755597504520) (lf 51133398278219) (lf 51133398278219)) (lf 139105067245757) (lf 13423370268)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113262784528430) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837769598262853778) (lf 5637570606) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398294605) (lf 1062930885316018196) (lf 51133398294605) (lf 51133398294605)) (lf 1056891)) (node (node (lf 13624254603) (lf 136352529055828) (lf 13624254603) (lf 13624254603)) (node (lf 33539064487979) (lf 123151745450036) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564517) (lf 1098986070614114372) (lf 7852564517) (lf 7852564517)) (lf 3260709)) (node (node (lf 12282159239) (lf 5637767184) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768159698950) (lf 117653516222540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211051) (lf 6789203550022498926628) (lf 7584211051) (lf 7584211051)) (lf 3342681)) (node (node (lf 1335331) (lf 1008889885857841176) (lf 1335331) (lf 1335331)) (node (lf 5704933445) (lf 120955675074652) (lf 5704933445) (lf 5704933445)) (node (lf 2039929) (lf 9002902921859335503928) (lf 2039929) (lf 2039929)) (lf 10938974224))) (node (node (node (lf 1089541) (lf 138549404860468) (lf 1089541) (lf 1089541)) (node (lf 33538930286613) (lf 113254932774958) (lf 33538930286613) (lf 33538930286613)) (node (lf 105181121531399715726983244) (lf 828753600296976422) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 8658067569)) (node (node (lf 5301985295) (lf 136350381572208) (lf 5301985295) (lf 5301985295)) (node (lf 1126002723126591642) (lf 1135017069474971702) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7986798631) (lf 1062977064804384872) (lf 7986798631) (lf 7986798631)) (lf 3162419)) (node (node (lf 101715094446217) (lf 83567984214040) (lf 101715094446217) (lf 101715094446217)) (node (lf 43435877294091) (lf 1135043453861691468) (lf 43435877294091) (lf 43435877294091)) (node (lf 7852679251) (lf 8560136017098110894116) (lf 7852679251) (lf 7852679251)) (lf 3539297)) (node (node (lf 1035927981061849222) (lf 5637521436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1761367) (lf 1062950674377728056) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933496) (lf 9003074065242245660740) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 13087146000))) (node (node (node (lf 13221798021) (lf 1008913531397734458) (lf 13221798021) (lf 13221798021)) (node (lf 65424633159703) (lf 1117010363385823278) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843297) (lf 828760197366743090) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 14161191059) (lf 5100503056) (lf 14161191059) (lf 14161191059)) (node (lf 516143) (lf 109963645943866) (lf 516143) (lf 516143)) (node (lf 15638257865) (lf 6789167512429386874900) (lf 15638257865) (lf 15638257865)) (lf 3547567)) (node (node (lf 14698373275) (lf 1116976278525034520) (lf 14698373275) (lf 14698373275)) (node (lf 1695823) (lf 1008923971792142422) (lf 1695823) (lf 1695823)) (node (lf 68727329415253) (lf 9003074047650059616292) (lf 68727329415253) (lf 68727329415253)) (lf 3457393)) (node (node (lf 15637880969) (lf 13422460956) (lf 15637880969) (lf 15637880969)) (node (lf 6510272537) (lf 738667313829806088) (lf 6510272537) (lf 6510272537)) (lf 16846119099) (lf 1008895936929988632))) (node (node (node (lf 1122313) (lf 13087146060) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 13422395444) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 1062950676525318200) (lf 1892547) (lf 1892547)) (lf 3195157)) (node (node (lf 83572884127876) (lf 5100699664) (lf 83572884127876) (lf 83572884127876)) (node (lf 11953940565911115702338) (lf 119860189937748) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15772246187) (lf 9002839851673342902292) (lf 15772246187) (lf 15772246187)) (lf 3260747)) (node (node (lf 1319063) (lf 109961363947544) (lf 1319063) (lf 1319063)) (node (lf 1728595) (lf 891787499385962504) (lf 1728595) (lf 1728595)) (node (lf 136355885498596) (lf 8117396152626348228658) (lf 136355885498596) (lf 136355885498596)) (lf 3375485)) (node (node (lf 164933992267812) (lf 136347495596060) (lf 164933992267812) (lf 164933992267812)) (node (lf 104576584825608357357895706) (lf 8560027915313891016712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141304224719085) (lf 10939432988)))) (node (node (node (node (lf 1335429) (lf 119857706909742) (lf 1335429) (lf 1335429)) (node (lf 8929061901273685835922) (lf 1008906378532012078) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398229021) (lf 801730903021076516) (lf 51133398229021) (lf 51133398229021)) (lf 1007727)) (node (node (lf 13624369291) (lf 1008923977362178134) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550600218) (lf 117655261069364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638241477) (lf 1098987170125742150) (lf 15638241477) (lf 15638241477)) (lf 3309863)) (node (node (lf 1253401) (lf 136347495596048) (lf 1253401) (lf 1253401)) (node (lf 8486466154191170060422) (lf 136347495596108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 8117369123332002562084) (lf 7449731119) (lf 7449731119)) (lf 3490139)) (node (node (lf 417827) (lf 8265105198911463276568) (lf 417827) (lf 417827)) (node (lf 51132995624981) (lf 738671709124853780) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131065) (lf 9003056044246666379320) (lf 8121131065) (lf 8121131065)) (lf 13423370256))) (node (node (node (lf 2483200005) (lf 1008906383028650038) (lf 2483200005) (lf 2483200005)) (node (lf 64325255864341) (lf 113255335444526) (lf 64325255864341) (lf 64325255864341)) (node (lf 15034196186) (lf 1044926382411153446) (lf 15034196186) (lf 15034196186)) (lf 8657969249)) (node (node (lf 1224996691971784712) (lf 83564762955792) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 68723570860085) (lf 1008906378532257846) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257863) (lf 6567779561946705330196) (lf 15638257863) (lf 15638257863)) (lf 3359031)) (node (node (lf 828746454143238280) (lf 83570400133144) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 129207314800843) (lf 1008923970718318676) (lf 129207314800843) (lf 129207314800843)) (node (lf 111830139851395719213236274) (lf 8117450188125295378468) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3260771)) (node (node (lf 1515687) (lf 138546786975772) (lf 1515687) (lf 1515687)) (node (lf 118211661586583) (lf 1062957271447494724) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 8707908158857985982556) (lf 8389615707) (lf 8389615707)) (lf 89620398587928))) (node (node (node (lf 2617368583) (lf 13423370316) (lf 2617368583) (lf 2617368583)) (node (lf 101717107957927) (lf 1135030259721961518) (lf 101717107957927) (lf 101717107957927)) (node (lf 1153045214564941984) (lf 909824990659559474) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178761)) (node (node (lf 14161240211) (lf 102258474074128) (lf 14161240211) (lf 14161240211)) (node (lf 1515681) (lf 102262098264122) (lf 1515681) (lf 1515681)) (node (lf 1117020816129425608) (lf 6936777493816350752788) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260741)) (node (node (lf 10478164998020239958042) (lf 83567984410648) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16040714443) (lf 9298276023513268551766) (lf 16040714443) (lf 16040714443)) (node (lf 66528305913909) (lf 6936804525309719674918) (lf 66528305913909) (lf 66528305913909)) (lf 3424627)) (node (node (lf 3154468875) (lf 5637767196) (lf 3154468875) (lf 3154468875)) (node (lf 8120868889) (lf 882782501905924104) (lf 8120868889) (lf 8120868889)) (lf 114852675792889672658419804) (lf 1116982327987077144))) (node (node (node (lf 110511187370119) (lf 963883583041880142) (lf 110511187370119) (lf 110511187370119)) (node (lf 66524279119897) (lf 138551887888436) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990851) (lf 909830488217698364) (lf 1990851) (lf 1990851)) (lf 3375389)) (node (node (lf 10201768068) (lf 123151745187856) (lf 10201768068) (lf 10201768068)) (node (lf 97926681115943859833552900) (lf 138551887888468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584194667) (lf 9002857866071852417044) (lf 7584194667) (lf 7584194667)) (lf 3359055)) (node (node (lf 1826971) (lf 109961364242456) (lf 1826971) (lf 1826971)) (node (lf 63227623530515) (lf 81373256474644) (lf 63227623530515) (lf 63227623530515)) (node (lf 8121147447) (lf 7231970451485188653106) (lf 8121147447) (lf 8121147447)) (lf 3473789)) (node (node (lf 61026049810471) (lf 1117010363385823260) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003542139083) (lf 9003074032256896827400) (lf 138003542139083) (lf 138003542139083)) (lf 141304224653501) (lf 119859854393372)))) (node (node (node (node (lf 1335431) (lf 100066497314868) (lf 1335431) (lf 1335431)) (node (lf 64325255864371) (lf 102262098051118) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555767837) (lf 891802895568650276) (lf 53332555767837) (lf 53332555767837)) (lf 2105591)) (node (node (lf 9463480452) (lf 1008926176385433690) (lf 9463480452) (lf 9463480452)) (node (lf 103916399583387) (lf 1135030259721961524) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906676901) (lf 1062960572129968202) (lf 15906676901) (lf 15906676901)) (lf 3326251)) (node (node (lf 3825410069) (lf 1117010363385823248) (lf 3825410069) (lf 3825410069)) (node (lf 13490512009) (lf 1008926169741606988) (lf 13490512009) (lf 13490512009)) (node (lf 62129856946281) (lf 6936804524210208047140) (lf 62129856946281) (lf 62129856946281)) (lf 3277149)) (node (node (lf 1466531) (lf 9150593950447406153752) (lf 1466531) (lf 1466531)) (node (lf 7852499029) (lf 945837291984273428) (lf 7852499029) (lf 7852499029)) (node (lf 136905775554745) (lf 9002956967253887303740) (lf 136905775554745) (lf 136905775554745)) (lf 113262784528400))) (node (node (node (lf 10000343173) (lf 1135007172595253302) (lf 10000343173) (lf 10000343173)) (node (lf 64324987297813) (lf 117653516222510) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 846770197829746730) (lf 794719) (lf 794719)) (lf 17249018081)) (node (node (lf 149535729000456) (lf 83567984181264) (lf 149535729000456) (lf 149535729000456)) (node (lf 4094074909) (lf 9298122883533751631926) (lf 4094074909) (lf 4094074909)) (node (lf 16577781927) (lf 7748371182666264117268) (lf 16577781927) (lf 16577781927)) (lf 3522871)) (node (node (lf 3959660571) (lf 819738698689396760) (lf 3959660571) (lf 3959660571)) (node (lf 1053955576127045770) (lf 1008926169741606996) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662515) (lf 8560181053094384680996) (lf 16443662515) (lf 16443662515)) (lf 3211625)) (node (node (lf 15637733513) (lf 123151745187868) (lf 15637733513) (lf 15637733513)) (node (lf 999917328870719638) (lf 1062958370959122502) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980599027) (lf 109964250251288))) (node (node (node (lf 10134560903) (lf 123158725681248) (lf 10134560903) (lf 10134560903)) (node (lf 135802102669463) (lf 1008906378532012084) (lf 135802102669463) (lf 135802102669463)) (node (lf 106994141370981130044981282) (lf 1098976175009464370) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375377)) (node (node (lf 46731190542357) (lf 117653515911184) (lf 46731190542357) (lf 46731190542357)) (node (lf 581699) (lf 9298276008120105762874) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 8560090972305744085012) (lf 16040960235) (lf 16040960235)) (lf 3211591)) (node (node (lf 270351) (lf 83570400329752) (lf 270351) (lf 270351)) (node (lf 16040714383) (lf 9298276025712291807322) (lf 16040714383) (lf 16040714383)) (node (lf 112434528969722038816768052) (lf 7231952432688632627242) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3309941)) (node (node (lf 128655344099490) (lf 7516815388) (lf 128655344099490) (lf 128655344099490)) (node (lf 12691900407449786155032) (lf 990868892963012616) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 114852565098911132447113276) (lf 10939121692))) (node (node (node (lf 13490135177) (lf 1117005970372755534) (lf 13490135177) (lf 13490135177)) (node (lf 16711622839) (lf 123151745384500) (lf 16711622839) (lf 16711622839)) (node (lf 7315726437) (lf 1062952875548573756) (lf 7315726437) (lf 7315726437)) (lf 3490077)) (node (node (lf 3691175955) (lf 963870381587218448) (lf 3691175955) (lf 3691175955)) (node (lf 1026930679425286276) (lf 123158725001312) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389501005) (lf 8707745989688981749780) (lf 8389501005) (lf 8389501005)) (lf 3195219)) (node (node (lf 2214830097) (lf 83568521478168) (lf 2214830097) (lf 2214830097)) (node (lf 102158438002440724053245970) (lf 101164465512504) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 9002956961756329164850) (lf 16712130775) (lf 16712130775)) (lf 3383707)) (node (node (lf 1466419) (lf 123152819290140) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 828743704692326420) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104664395965) (lf 136350381572124))))) (node (node (node (node (node (lf 548869) (lf 102265520603182) (lf 548869) (lf 548869)) (node (lf 92487031301390908245950482) (lf 100059182432302) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332555817037) (lf 945837295004172308) (lf 53332555817037) (lf 53332555817037)) (lf 9445872513899808129212)) (node (node (lf 9597722763) (lf 123158389325908) (lf 9597722763) (lf 9597722763)) (node (lf 2039993) (lf 1135020364117164084) (lf 2039993) (lf 2039993)) (node (lf 7315693637) (lf 990899679557025860) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 14429659287) (lf 13422690320) (lf 14429659287) (lf 14429659287)) (node (lf 12027664488512300269574) (lf 1135043458961997944) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 138554371817700) (lf 9003074038853966594068) (lf 138554371817700) (lf 138554371817700)) (lf 3211609)) (node (node (lf 1319065) (lf 1116976278525280280) (lf 1319065) (lf 1319065)) (node (lf 1089990970752647314) (lf 111060070252607) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 7748515317645549535288) (lf 16577781943) (lf 16577781943)) (lf 10939662403))) (node (node (node (lf 1335443) (lf 123156241842228) (lf 1335443) (lf 1335443)) (node (lf 64324987412517) (lf 13422690350) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995575837) (lf 1062939681409040420) (lf 51132995575837) (lf 51132995575837)) (lf 1958111)) (node (node (lf 1140973575) (lf 1135026965952036954) (lf 1140973575) (lf 1140973575)) (node (lf 1126003273486450858) (lf 8264979114614571089974) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7047274567) (lf 1044956069225103452) (lf 7047274567) (lf 7047274567)) (lf 3440943)) (node (node (lf 101715094462601) (lf 83565970948120) (lf 101715094462601) (lf 101715094462601)) (node (lf 15638012041) (lf 1135030259721961548) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200723048) (lf 8707691955289546227748) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3473761)) (node (node (lf 10847144907794593103878) (lf 3490037788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327672045637) (lf 1062939679261450276) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315284712) (lf 9003002007648207601732) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 119859854393360))) (node (node (node (lf 13221601413) (lf 102265520816186) (lf 13221601413) (lf 13221601413)) (node (lf 31339772796951) (lf 138546787287086) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827035) (lf 1044928581434409002) (lf 1827035) (lf 1827035)) (lf 3219847)) (node (node (lf 10134659219) (lf 1116976278524854288) (lf 10134659219) (lf 10134659219)) (node (lf 16912982202) (lf 9298276005921082507318) (lf 16912982202) (lf 16912982202)) (node (lf 1621357445551800420) (lf 6567788569145960087572) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3506491)) (node (node (lf 14698111123) (lf 963853888912736280) (lf 14698111123) (lf 14698111123)) (node (lf 59929625468997) (lf 136347495825492) (lf 59929625468997) (lf 59929625468997)) (node (lf 16309182643) (lf 9003001990056021557284) (lf 16309182643) (lf 16309182643)) (lf 3375473)) (node (node (lf 1515657) (lf 102259682131996) (lf 1515657) (lf 1515657)) (node (lf 8120885333) (lf 1062970465587028060) (lf 8120885333) (lf 8120885333)) (lf 16846315707) (lf 963859940656201752))) (node (node (node (lf 11208417415) (lf 117660831105100) (lf 11208417415) (lf 11208417415)) (node (lf 1107986675685277846) (lf 1008908577555300404) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1876131) (lf 945857086213472312) (lf 1876131) (lf 1876131)) (lf 3522833)) (node (node (lf 83418980840614172431630340) (lf 100059182432272) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1663171) (lf 138551887888460) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 7748461254658811691028) (lf 16040943787) (lf 16040943787)) (lf 3162443)) (node (node (lf 778263) (lf 837753099212242968) (lf 778263) (lf 778263)) (node (lf 1687752) (lf 76974941528072) (lf 1687752) (lf 1687752)) (node (lf 1135043461982863588) (lf 8560280135584721895466) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3449251)) (node (node (lf 7315218469) (lf 119852807913500) (lf 7315218469) (lf 7315218469)) (node (lf 67626206978123) (lf 6936642379230459625480) (lf 67626206978123) (lf 67626206978123)) (lf 139105067180253) (lf 13086851100)))) (node (node (node (node (lf 1106053) (lf 10939433006) (lf 1106053) (lf 1106053)) (node (lf 1089973376620322978) (lf 123151745187886) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605909) (lf 1098959682335047700) (lf 68725718605909) (lf 68725718605909)) (lf 1056887)) (node (node (lf 11476787339) (lf 138549404860500) (lf 11476787339) (lf 11476787339)) (node (lf 32439015923739) (lf 7516880948) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778560549) (lf 909835985775837254) (lf 6778560549) (lf 6778560549)) (lf 3309861)) (node (node (lf 14429642887) (lf 117653516222480) (lf 14429642887) (lf 14429642887)) (node (lf 118211393167559) (lf 119852807913548) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211047) (lf 6936777502612443775012) (lf 7584211047) (lf 7584211047)) (lf 3359067)) (node (node (lf 303139) (lf 83570400591896) (lf 303139) (lf 303139)) (node (lf 7852433491) (lf 127552744915039) (lf 7852433491) (lf 7852433491)) (node (lf 8658034805) (lf 9002956965054864048184) (lf 8658034805) (lf 8658034805)) (lf 10939170832))) (node (node (node (lf 1409359877) (lf 138551552344116) (lf 1409359877) (lf 1409359877)) (node (lf 64325524332597) (lf 5637767214) (lf 64325524332597) (lf 64325524332597)) (node (lf 105181121517887267174711324) (lf 846767998806491174) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 8658067553)) (node (node (lf 13892706443) (lf 138549404860528) (lf 13892706443) (lf 13892706443)) (node (lf 1548349) (lf 100061195894838) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 1099005861823414376) (lf 6912794663) (lf 6912794663)) (lf 3326259)) (node (node (lf 6789122479188201341064) (lf 83568521084952) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 99740291233317385855918146) (lf 1008919572671791182) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852679219) (lf 8707709969688055742500) (lf 7852679219) (lf 7852679219)) (lf 3162467)) (node (node (lf 1368229) (lf 123151745138716) (lf 1368229) (lf 1368229)) (node (lf 5839151175) (lf 909834883244310596) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410315186360) (lf 8707773038774536716358) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 138549404860432))) (node (node (node (lf 1105927) (lf 102265521045562) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407855654) (lf 1135024762163740718) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450695200) (lf 846774595876257842) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3318163)) (node (node (lf 12013723795) (lf 5637373968) (lf 12013723795) (lf 12013723795)) (node (lf 1548473) (lf 1117002671233892410) (lf 1548473) (lf 1548473)) (node (lf 16712016101) (lf 8707628896098669903892) (lf 16712016101) (lf 16712016101)) (lf 3178821)) (node (node (lf 10478020867438799962132) (lf 1134990677302951960) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12322920488879339945998) (lf 9150593984532266614870) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 64329148440629) (lf 6789167522324991524902) (lf 64329148440629) (lf 64329148440629)) (lf 3482023)) (node (node (lf 1044936279761125512) (lf 13422690332) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8120885273) (lf 765688911594078216) (lf 8120885273) (lf 8120885273)) (lf 2072701) (lf 1008913529116033048))) (node (node (node (lf 1188959098322862084) (lf 136352529055820) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31339772813337) (lf 13422460980) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990891) (lf 1098979473544347704) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 10201768082) (lf 113254932578320) (lf 10201768082) (lf 10201768082)) (node (lf 11953868503918561476612) (lf 123158724870228) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9224444023324234301610) (lf 7231970434992514236436) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293515)) (node (node (lf 1319055) (lf 109961364013080) (lf 1319055) (lf 1319055)) (node (lf 50033618231379) (lf 990866691188293640) (lf 50033618231379) (lf 50033618231379)) (node (lf 138554908754148) (lf 8560118010396182773810) (lf 138554908754148) (lf 138554908754148)) (lf 3391869)) (node (node (lf 164933992415274) (lf 138546787287068) (lf 164933992415274) (lf 164933992415274)) (node (lf 121510733439179) (lf 6936804508817045258248) (lf 121510733439179) (lf 121510733439179)) (lf 141304224719069) (lf 13086916636)))) (node (node (node (node (lf 1597573) (lf 119859854393390) (lf 1597573) (lf 1597573)) (node (lf 33538930286643) (lf 1116992771199516718) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725718605853) (lf 828752500785348644) (lf 68725718605853) (lf 68725718605853)) (lf 974959)) (node (node (lf 13624500363) (lf 117660831318102) (lf 13624500363) (lf 13624500363)) (node (lf 103916399648939) (lf 1008926169741606964) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638241445) (lf 945866981818122314) (lf 15638241445) (lf 15638241445)) (lf 3326247)) (node (node (lf 1677910025) (lf 138546787287056) (lf 1677910025) (lf 1677910025)) (node (lf 8486466157489704943750) (lf 138546787287116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 8560090981101837107236) (lf 16040943823) (lf 16040943823)) (lf 3539291)) (node (node (lf 1351843) (lf 963853890657894424) (lf 1351843) (lf 1351843)) (node (lf 64327135158341) (lf 765693306889125908) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121032761) (lf 9003074058645175894072) (lf 8121032761) (lf 8121032761)) (lf 10939367440))) (node (node (node (lf 4630683653) (lf 1008913531129298998) (lf 4630683653) (lf 4630683653)) (node (lf 33538661720085) (lf 113257214492718) (lf 33538661720085) (lf 33538661720085)) (node (lf 138553499295962) (lf 1062940780920668198) (lf 138553499295962) (lf 138553499295962)) (lf 17249050873)) (node (node (lf 149534722342920) (lf 83565970915344) (lf 149534722342920) (lf 149534722342920)) (node (lf 4094124061) (lf 100063075008566) (lf 4094124061) (lf 4094124061)) (node (lf 16040911047) (lf 6789140490831622602772) (lf 16040911047) (lf 16040911047)) (lf 3424567)) (node (node (lf 828750302635278472) (lf 1116976278524887064) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 120410416439435) (lf 117655261069396) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 8560172045895129923620) (lf 16577896691) (lf 16577896691)) (lf 3309923)) (node (node (lf 1368201) (lf 102258474123292) (lf 1368201) (lf 1368201)) (node (lf 135804116164759) (lf 909835982755938374) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615675) (lf 9003074085033454960744) (lf 8389615675) (lf 8389615675)) (lf 89620398637080))) (node (node (node (lf 2617434119) (lf 13423370324) (lf 2617434119) (lf 2617434119)) (node (lf 101717107957911) (lf 136347495825454) (lf 101717107957911) (lf 101717107957911)) (node (lf 843877) (lf 945853787678588978) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 14161436819) (lf 13422149648) (lf 14161436819) (lf 14161436819)) (node (lf 2105529) (lf 9150566947541339553850) (lf 2105529) (lf 2105529)) (node (lf 7315742795) (lf 7231925398996240449556) (lf 7315742795) (lf 7315742795)) (lf 3293509)) (node (node (lf 10478164998020038606868) (lf 83568521281560) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13893197967) (lf 9150593986731289870426) (lf 13893197967) (lf 13893197967)) (node (lf 68727329169461) (lf 8707691956389057855526) (lf 68727329169461) (lf 68727329169461)) (lf 3178869)) (node (node (lf 32438747488267) (lf 117653516156956) (lf 32438747488267) (lf 32438747488267)) (node (lf 8120967193) (lf 891789701160681480) (lf 8120967193) (lf 8120967193)) (lf 114852675792889672658419772) (lf 1116999920173121560))) (node (node (node (lf 13490004103) (lf 981897981551394894) (lf 13490004103) (lf 13490004103)) (node (lf 1405189058262892568) (lf 113254932774964) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1990819) (lf 945859285236727868) (lf 1990819) (lf 1990819)) (lf 3391773)) (node (node (lf 1237015) (lf 7516618768) (lf 1237015) (lf 1237015)) (node (lf 125907571875973) (lf 1008923977697722454) (lf 125907571875973) (lf 125907571875973)) (node (lf 68727060930637) (lf 7748515297854340235284) (lf 68727060930637) (lf 68727060930637)) (lf 3408207)) (node (node (lf 1237135) (lf 1117002668952191000) (lf 1237135) (lf 1237135)) (node (lf 63228026183699) (lf 90169349496868) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986667575) (lf 8560136024794692288562) (lf 7986667575) (lf 7986667575)) (lf 3506557)) (node (node (lf 11142328850567594852390) (lf 1008926169741606940) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510733373595) (lf 738671712144752660) (lf 121510733373595) (lf 121510733373595)) (lf 141304224522429) (lf 123156241842204)))) (node (node (node (node (lf 1597575) (lf 102265520603188) (lf 1597575) (lf 1597575)) (node (lf 33538661834789) (lf 1116994970222805038) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057741) (lf 909817294078165028) (lf 68725987057741) (lf 68725987057741)) (lf 2105583)) (node (node (lf 9463480452) (lf 119857707090010) (lf 9463480452) (lf 9463480452)) (node (lf 138001394393259) (lf 136347495825460) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443547845) (lf 1098989369148997706) (lf 16443547845) (lf 16443547845)) (lf 3391789)) (node (node (lf 2214797321) (lf 1135024762163740688) (lf 2214797321) (lf 2214797321)) (node (lf 128106595147913) (lf 1117012562409111628) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577380161132323242088) (lf 7231952429390097743908) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3318163)) (node (node (lf 1351717) (lf 9298167903037351002136) (lf 1351717) (lf 1351717)) (node (lf 6241820693) (lf 990873288258060308) (lf 6241820693) (lf 6241820693)) (node (lf 136905775456441) (lf 8117513256112264724548) (lf 136905775456441) (lf 136905775456441)) (lf 10939432976))) (node (node (node (lf 11074084997) (lf 109964250529850) (lf 11074084997) (lf 11074084997)) (node (lf 93091568025198314593337380) (lf 119852807913518) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778331) (lf 882798994848776234) (lf 778331) (lf 778331)) (lf 2105593)) (node (node (lf 3422724115) (lf 83568521052176) (lf 3422724115) (lf 3422724115)) (node (lf 8389107765) (lf 1008906379606097974) (lf 8389107765) (lf 8389107765)) (node (lf 15503777959) (lf 8117306064141126238228) (lf 15503777959) (lf 15503777959)) (lf 3211577)) (node (node (lf 6107144219) (lf 837753097467314200) (lf 6107144219) (lf 6107144219)) (node (lf 1053962173196812426) (lf 119854284357716) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880275) (lf 8117513238520078680100) (lf 16577880275) (lf 16577880275)) (lf 3260777)) (node (node (lf 1515685) (lf 7516618780) (lf 1515685) (lf 1515685)) (node (lf 1108007568553951382) (lf 990902975072010314) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980599019) (lf 89620398833688))) (node (node (node (lf 11208302727) (lf 136352865214584) (lf 11208302727) (lf 11208302727)) (node (lf 135801968418983) (lf 100063074762804) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 846777894411141176) (lf 1892581) (lf 1892581)) (lf 3408145)) (node (node (lf 46732801155093) (lf 123151745138704) (lf 46732801155093) (lf 46732801155093)) (node (lf 614467) (lf 13422461004) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 8707664924895688933396) (lf 16846266603) (lf 16846266603)) (lf 3227975)) (node (node (lf 221207) (lf 1116976278525083672) (lf 221207) (lf 221207)) (node (lf 131405532717255) (lf 1117015860944175200) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676543674628493180980) (lf 7305739408983605051434) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3342709)) (node (node (lf 128654337392778) (lf 136347495530524) (lf 128654337392778) (lf 128654337392778)) (node (lf 1549304248956272664) (lf 1044912088491556872) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 114852675792886373586534460) (lf 10939170844))) (node (node (node (lf 900803497552822404) (lf 1135020366734786638) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12416639129) (lf 7516815412) (lf 12416639129) (lf 12416639129)) (node (lf 7852597349) (lf 1098981672567603260) (lf 7852597349) (lf 7852597349)) (lf 3522845)) (node (node (lf 5838921751) (lf 1008906378532012048) (lf 5838921751) (lf 5838921751)) (node (lf 1026930679425286276) (lf 1117015866312949856) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 138554371817700) (lf 9002893894868871446548) (lf 138554371817700) (lf 138554371817700)) (lf 3227987)) (node (node (lf 6509830173) (lf 963853888912982040) (lf 6509830173) (lf 6509830173)) (node (lf 102158438020455122562727954) (lf 101164465774648) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 7231970454783723536440) (lf 16712130743) (lf 16712130743)) (lf 3408255)) (node (node (lf 32439284441139) (lf 1117015860944044060) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029609626) (lf 846758103201841172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139104127525053) (lf 136352529055772))))))
set_option maxRecDepth 524288 in
private def p21314 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112472144bd85d212f2734c1851c55388e2a38e229c170b9c7054df385b637ca703c2c91c0d380616e8e0085fb0b8c17e436188960d820edc19b03b5077e0cd81de83bb066c0ee43f9888e0fe217cc2e305f10cee173833a86730b9c19c4571833a15c21c0c2e9070106b60cc81ac9b9b023c6e6420d833a0832108c19d04210e26174838887070ba41c1431585ca0c521e1c44907850f0622483c0877f11241df4215833a0852107c19d041d084e0ce821283c7066c0f1431785ca0c5a189c2e506250cf6173833c867f0b9c19f438785d20e1a1ddc44907750ef622483bc88ab111422a4401888e10021fec44707f90fee22383fa87ff111c1ff4e5b85ca396a72bc2831cad07860cd81e09be311246f84e05833a38126f3c0471bcd399e0258de28d031a040b44e65806e0bca731c46b0ad11ade3b386b69cc3023c0ef4e5f8ce21d7272ec189026d017e02f806b0651396e03584bf062d39660ce85c30b7a0852179c2db05e5395e2bf810504cd34d61c783a5074233da1c2c2e9070919fe366867e872b170c1534393872634cc65d83951a690bfe02082fe932b0f541e883c71329395608282628ecb1d9c3b24c9f8686327a67fccff0722368a729c61d0c4218021c2c54701ae0e12728c0431bad393e22281890c72115269fc18908a91a76365869c897b03341c344b9897a12e43144207832a081a65fc2e9019a0e121ccc5c305510e4e1cc8cbd072632fa1ccc3a9073234fa726c63b05b130d617483848e83129c02984c900e21a8e3a086598e3e1962298cc350d4512b605481fa849712b4298824b0e7311740d486530e71392e2e182aa83c313b404b81e08347065c25081a2993b120426442ef85b60bba64cc12102362ff2643cc99193a321c1a18ca8993b326464e83411915392624082f2993b0d1464ccc9d19320d1c6414e47809203aa722c6210c3616ba721c107077d01160cb80449c83121c17a46d78e3e1b5a71fc16b02e204da71ec4a10ad119c638f8670808b01140d14e3b893217ec2b44e398bfa15aa339c6cb0ce538de07181529c6b19040c582d89c6718ec3034e318a260b3405481f8882718b42da84f70826176c2928e2f8ede1dc43a44e2d8a2613e42924e2b887a18d42274e298a5e0e9405f80e7040e1ab43354e279c2218dc31445a58242046c672459f8b3e16943144e2582360e9407346ad8ed21ab209cc4f909f62c9a09ac13502da04e2711c0d70711094616582509c4316c43684e1f878a0f344be4e1d80660bc270dc77d0d45386621e844f02a2385e39186778ee219da70ac1871c27041c09b4e118b7e16f423c40a389ca146a050c0a10022028a707c1610171383609f83ec9c17023419f47298e561ca2704c105030e09ec09b4e078b76050c14942fd80960bf2702c54701ae0842074c229075602fc0744e0389060682700c4af00b20c2a32bc68b0b631dac32b45ad8b6218742d64dff8c8a1b3a6fec03b013d37ee0c381329bf30a740bc4df78b12044413346e78dce1da43674df58252048c0bc4df3891600dc1d582f49be3162408883be9bdf1dbc3b8865e9bd71a34337c7450cdd37862cd85a10c5103d62e083fc81df03d400980ee9baf022c04d469385ce1a4a6e3c0c702f20494075469389da025c19e40c78192031c0bc460b8992125e24b869285f70b8c17d46098c12186c3054697833a371a329c6530d2d1b8e38f86e2986b1df43a346db8ed21b9a322c6450db530c636d84978ed21cea002cde10009001e01080f2800b00140198031005a306c1718007184e0c0624d8300800f00c4002803318360b8c0168301000a00c40198c1b093e30a424b847d015600b400386450b2230d2003c0310066306c171802d0db6001c6184c358e760b8c26484a718630bec18c8c1c800b37840024701820e05e2325c64b0e01001e00380010e7b129c1844005800a30c40168dec8c8f191c39e4c31806606bc61846dd8992116c2ac4497800a1b746f084968dbb37840d781c31869193e32386dc800b02a4055802d000e00140008dd70952069c34986950c8a193c39d86e3061237ac0518033006200b460d8c1d05c60c6417f847b093e13242c88c289bd7375c6f0802d1bd637b62518dda9bd7000400284a9034e1a4c322873b006600b40df8c611bb611ec25084c90b2632326ebc02d1bae028c24b4dd7805a028c6eb4de985c60bfa6ebc033005a375a6f2c2e30601125e0198031005a125c60d8de51849379e24a8de585c60c8417e4de385c6127c1804dd7832e375a6f0c02d0145377e06580f28ddf193c3774497892e306c24a8c249bbb1da434946998ec21a626edc1970345376606680f29baf068c24bc497094632226eac0bd0cc71c9c284c74f0cc5141628484610a09043608681090055374e08181010055374605480ba9b9f13f41a44571819608422b5c57108c615aa6e6c19903b526661e983d1078a2662487c91512220f2c4874dc7819614f41084dc5930e2c941e68b1a9b8737146e38dc29b97313c60c822718fd371e6e38d31043235e26e4c5970242261a6e2cdc5045e085c1158d1a9b8f08741198d0e9b87370c6e2cdc5044608e46864dc59a52087c6b94dc39a3a35a41138d849b83018c03381789b7f011c1804dbd808603ca680c38d073634026ddcdb91b7600c45fb4dbb979636e601780351799) (ReplayFast.packedGroup 6 0xc424682330caf01c432b81a085df014401980711c420bba786c14d0b9a0ff2785c63d0b553c2609e85b705253c1e0c28eaa84a715dc07f82529e0b123c179477985761de2776c17f1dd93c0e13980f90aea094a09cc13916c213f45914db79e06364c2ca8db69e0716442cb8d969e030f3c1ea8b349df33be44bb4eff89f2177a1e1c11107853bf61eb8dc481a3035406881789df70f4c5794ef987a225ba75dc3231d753bde20f8421083227ba769c0ff1da53b0676082f09deb138c0ef4ef38a7a15b2778c13f082238da777c5bb1d8d3bb609e85bb08160a5476481549d4b05f43168ea49c1f05f4332867d1c1d3a6e0be8a811d353a9e31a81851d4d39fe73f80b89dbf3b7c0a3820c9dd701440d44edf9c0a3b7c1074ee989d6078a773c0db02f6054a772c17f1d353b8e2da85da9dc33b240a94edf8a8a0ff276ec03d00fd38760548e1d0eb53b6e131858304253b66065820c878304441e04ed7820e0f0276ac6bd0e6d1e0e31787829d8f074c7188ec705293b4e2bb82509da3006c0754ecf8c5a05f474246f98cd21be2766c0ff0aee1df2765c06d01753b2633e86c69d8f1b0c3524779827a16dc3bc81549c5313e47144ec580a212a4326477b820e1dea761c13f07d519861a8834f094e1984198414182820a4a760c4c91d7f191c3684301808e0c0275ec03d0efe00aa75dc04105f53ae625d83149d6f1184237856c9d6b00fc24e8dda9d6733fc3ad4eb18b7e078a757c1d105553ab6249856c9d5702ac05c4ea99d220bca753c51101561d4a752c4f71d413a7627d85249d1314ec65f4e7f8a121a0a37bc7110ded386632084549547127c2b64a9f8152386254dc0a9150339fc3934a6b8c3a18843034a618b0218a228ac515069d15062a08628942714540fc49c18092376a4afc4c911f3191c34546618dde1a12307ca13153e23e44e0817d150202a405c865d1c3638c40e886610d6e3a945518a9b1d1238d413684fb1d1e0a1413c8ea114d6257c530860f072a03e474e4ea595022a7c27b85cf13823a2405085051d470b0c63e4ea18152144c3a94e199c3202e254dc8f913822a0454d8a9f02fa108473487270a1202e40548a129d3f02a405c4e9d83fa094274dc4230c5e113a74cc13d0b6e0a5274bc4e303b91c0622487009d2b074c14a4e89953e23e44e0817d1d120b145098e8f14d53a4e02382fa9d231a4436c4e8f8152074c05c8e8d9c623a2e70d865c87db16ec19583ec9d13270455188f914262a7c743c17d0152144c3168e8589f21d4a741c4231cd93a062e684009cdb05fc7348e6d0e4e058473fc509017139ae2888e6a9cfb118c1084e7b80860272365c4f70c5a10ac09f85b50656176c36583ec8d0319dc34047798bb619fe33f87789cf3055470180b89cef041413447838f06113a707ce0f02a939d624d82f89ce714441a74e71897e0c52365c6cb0eed39b60bf8e6c9c5318b47388e688c2316dc3ad851303a61d1c70d86c11c5207e2294c14d0b9a0ffa291c5290c22148a738c7230e4e1d543a68e6f8bb618542924e6d9cd2385c0aa4e6b81560d3a724c13d02a939060aa8e17089d38be2e083fe9c5b13ec0f84e2982c20a52712c44f0e531ca43a84e1d8cce02ea70cc6f50cb9383628a81fa9c07142433d4dd58c961b5267fce2f0bb51e160bb81368f07176c3aa87228cc739a433180ba8f0306146ea844e8eff016c02e81788c9b1934342477d82d21cca3a9c0b90a4a199e33387528ef70c3c1e0477181ae151c109476f801e006c07946dd88fe1b72125c19104951dae0ca8e288ed305fc70c47679a6a33fa3b0c02f1c491d6e3168e2c8e9f00cc72444ad859a12b239ec2db1c811cae16d8e1c8e3f10fc706471585ba1cf2366c18f1c0503a601b80e883f30b340fc41d983260762199c2df0665113e21e844e860b0b74182430b85ba0c2a129c2cb04a506a60c881a8834f06440d341fb859a07ea127c2cb049d0a46164829083ef0b340fb41a1831e0682104c19504110bc616d82f085db0b6c17642f585b60bd21bec2e106f90c1e16e830686130b74184430d85ba0c321bcc2e106f10dee170837a87db10fc1f6434f88860d3a334c6cd0cd1031636680c48d931b3436446bd8d9a1af2333c6cd0ccd05a639581688cfb1cac33e46cb8e561c52332c72b0cc90036365800c8d231b2c348465b8d96196a357c6cb0d5d193638f864c8e171c7c385474d8e9e1d32354c74f0d5114d63b385348d671d9c35947558ee21dba388c7710e211bce3b886f28d871dc4361469f8ee21a7a398c77d0e611c3e3be870e8deb1df437a46c18efa1b0235ac77d0d691d163a2875a8e3b1d1438e47098e8a1c2238dc7610e351bae3b086ea8e0f1dac38346bf8ed61afa343c7690d0d190e3b486428df71da437d46198f02186239bc7850c311cd63bf86188e671e0c30c47318ef6186229ac7550a69117639a845c8e5f1ccc22e46898e621172343c72f08b91a1639b845c82d31a1c0b446838d0a05a2334c68902d119463418168818b19a4062400d8ca20032326c64d00191926324800c8c87190c0064e6180963792149c2c905250a56164829487d710fc1f5435188860d42198c2df06610cbe16f832e86ff0b841bf4d0187463402223c19b1cc10c06171830085ff0b8c17f40f5888e03d269fc4451a7d36fe1718dbe9c87)) (q (ReplayFast.packedGroup 6 0x22ee4808ac5117209c445d4ac584e609d447349019202183c13788c694bf258c3078a5f04e625724b1cac504ea09c44b14ac5958a09bc4d04ff3962613e458b4ff189f213ec5734fef9fd226847f6cb4707a62d7a7f5c14d0559125e24b84c69fd33fa44cd83d1131d3fa61eb83d516813eb62a98fac9df33bec77c46b38d6619e23bec57501f21df26f5c0431bd51b8e34a86e31c013f9e14e81e29eeb031c0754deb9eea03aa1c4c0d1071101be019806e863f0c7c0308dea80df01bc395ce210e55147e3a6851e98eb31d41a18c709fcb306c1a18c1e9fc7033c1084fe180c20c4a7a7cf4f05e13f7e04981de9d83120476045318a2614c277fc62d1dfd184615c86108ed708a43b5499987423f4a4cac99513313f0e0c28fc29f6312647d84fdd8902399277dc3d71df50fb60a183ec9fb70b0c7414fd7891e3f5a7c3c0391f0d3c2615d8f089fb30624709474f85b61d3a7ebc03905e13f56240872a9fa7122c1794fd1809203ca7e7c0c701e50f062c483c09f9b12c425986289f9715d41284fc9896e0c4a032c06502f11f262a082128f8f1f1c3e484789f8f24dc06f89ec969f294c0548920933326644ce899907922d3a120c1ff04813f1628b84789f8702a45408e689f8313e4316852486a302ac28883509c33062c70c4fbf812a0fdc19f4fbd8c3e188c3004fbb8c6e169a7dcc27b02653ede29e8568881310244f44fb5852e0b1a7d9c3af15d5000600082f29eaf00bc7ab4ded809a37b247cc8f903413ec62fd85009f2300d47c84faf879a2a227ccc65b0dc9195e01880510cad3bf677e8f9912b53bf61e583d712b11116222844b06d13afe75f82ec9cfb064c23e8efc89e7032c73e89c0898b13cc2624ebf9d7e32727d6c55516913eae01080ea9f5304b40774f518466183a781c4a9098d0dde32183770d0d3c064ef840b16491be637c834e9d33032c109445b8c8a1bec1be837b08b60cac182471395d60f34577420987ae3c02074c11501dd0156297867309160b6c11480e9017e157c2ae817b027e3d441048207082e0fac15d80f90e261c5c35b86c90cd23c0c02a8e989f4f126c7304f8b9f161b627d2c0cb1f4714f41094045894201127d0c0cb01e1284e0568a129f3f0f6c7cec7070da13e6e3328e9e9f330f3c5494f978196391a7cac0cd0705388e1748e229f2308f40d04f89893a2702204c9ef0812279a7b9c5cd029a0aaa7a8c5330b6e0822738c06b1ce13d3e75f84c69dd73d447a741a780b2069a6f5c4b506251ce62c885588e0717041fc468d89c6140a337c5ff0a0d1176270833c85ef156427b84c481cf13b419f4041808e0104026804b093e126c17b849501ce0e441c78c0e81cf11840088f8901ce30345fb81e703be2fe21bfc4a900a2069a073c46108f6117c01680130022003c6f580e7179a14b406082e1031e08f45f0866f06fa0dfc1d683e3062a0cfc5eb8bd9094e135c1f2845d17ba1d142af85cf087119be11e8f730e05039e231847b08be039a12ac4a700a60c22073c0e705c214b412a8a6e8cdb170c30145b189523baa12ac23d047608d41088213184e306460b824304aa0a5c6088c13032212a402884d90e71039e0738229047a3052073c52d0182046c073866b0cda19bc37d85b10d1a0df436683ad062a3d8c60e4deb88c611ec016801318522f8c7c88deb18b93e4e25384c89f2303046148cb11f22068434786710236039a7c8c237042631fc14b8f8f83ce312a6f5c11b1bd53e3627b8af09f13118c22f802d0026003c7c48c0a9f1719cc0734f8986da3e2418a83ad1be232bc5ef811b018214b41be87030ce6039c114823d0422345a7c4cc91075e0db457583bd020e25bc08d8bde878716241e14f8780622f527c2c0431eea03ca7c1c3ef09793e06247803903413d6624780391eb13aa62478ea89eff046c03840838daa0bca02ac191010601540064f5d88c23d727a3c31b09a900ee01d8f469ecf118c7b34f7d89ee1d4a7bdc05100e13aa601c8ea90d993de6009801b00fd3dde0098f758042027a7b9c6910d991a8e03786a3098d3dc625384c69edf14ec61a4f0f82423c3a7aacf5503413db637186849e9307747a481da9ed719647b146518d6e19427afc4991ebd3da622f84690a0514c678a853109593d9e23785069ecb12642fc85669ec7014c0384f618b26183a7afc4ff1ebb11bc2b44ed1801e3b427adc03b011a02727accea903413d5e029811900e13d5634786d705e123e647c84c69dfb13643434dc59b8a2c6477e897e9b8b0eb46e283cb079e260a7a9c1ad001e379272fce5f0ec1257e241895f0d993d461e783d712313d3e48e88c7079a24827a6c47f0b221d026f5c0bf044a37aa7a5c4bf00d606b27a4c469003206b27a3c07f003202727a2c12100e13d0e24a8e609e830d4c3494f3f894e0c12705c3ef1c153cf603083149e77021426d83309e73127c79bc32305fd3cd624f8dbe9e670c8417c4f318a76159a797c49505f13cb629e820e9e5701240d14f298a763ab26f5c0e71bd61b32793c5910c1d3c96253805306153c8e24f82fe9e4301f409b4f1f806a039c6f581a09e3b12d418a4f19839616ba192c3251e313c6e297855c9e33125417f4f178a7612f278ac5130a4915062a285408bb716dc2ed4ecb89863b2c1944f1389c613fa28ac0ad0a293c4608381309e1f) (q (ReplayFast.packedGroup 6 0x31260be8e8e987f155c4d247c1a0ca404c80b47bf8f821efc015476d8996133c23c4763984e0794624474387463aa2364c38d07423292362c4fb09fa2d2235ac4fb09fa2d92358c47108ca13fa356c46908c213522ecc07d0269131e61f8c8a863f0d4c18f4291807a3f3a127cd0307460e446d0424193aa2c5c2118b10840f12a412284c90e76377435681a90012081a11fc04d1a91059e1d78f2482bf022c6fe40fd81160a5c0ed40e584e207fc2db862b0aa6057c358876d047e175c07286c503ce0a42072c5530b6e18ac0ff827102be1db42eb85d9080615d43b1859908fa1ac4120823f006a036435b824f15f63f2c25480f702ce03f4364851d01ca38644cd82851bf503961cf842301ca1d0c263415f8d6a1b040af45218bae18542904ec388223b0a84ac0a91cfd424e1628398829715f41dd40f5886203d20a3c14b028d0c163228304a123036c546508fa10211e419a83fea11705347408385211542360a6908b8b9a0aa2844c289030e0b62843c49f05f13e3657a8f8d15bd42161d28ba0828f051c015507b873a41ea841c17308013a060a68e80a10317142e484789bab122c6ea4fab80223eaa83fc4b30b0211e2839d07306f141f6348870c96d30e945b4507b874a2e7a83cc443087e021426d8332a0db0cbc83685d2a0ef15f42d3408d811a39ea83ac23d0d99174e21f843d0ba537561cb82f31baa0de621f84410a5a0de239ec43f08820e5c29690750e79174e2e9842ca0eb37541bc50738df61c12838c7090dc10cbe221843f09ae0cba79fc44308823cfa837c70907b541b636d8718a0d70334015506980a60c1a1c1c3f3070e0e0c2c08ed6a0cf15fc31440e7812e039a6e0cdc103593166611822718b13ba614f8ee8a033150410748b3a032404c537855315e520be8338891116615544175067a02622342a98820a027154480945438a8614fc3145065962e29e42a98b149c0f07fc703506382f605f445e50618a7214dc314505f82fa0b0c0aa505d894215ba706c17d0ea502b60568e0ca0b7124426a50598af615e423c4fa5820a06242bf8e57050604cc7d28f0aa0030a0c73b4fc9897618a2780c49b1bd135262518de89a6b18f422a4b4388d6135259cc04b05f52c7e274833895ff123c6a44afb84e640024ccc03313311b3601886cc82b716240ad437785c20dda37cc4430df12bde69a8af715fe0f1457d499586b23f224c5cf01163d08264ca820916722d0a104c2091315415e6098c7c95ef34d41e88af69a6b2bbc57983cb15d530fe61f81e71835304e6098d34a0ab139419c4c1383d207ac6094d359832079c61e4d05861e0f023b3c7671a6a0e8c1c68d048e37126c17f46d38e361b4a829c41508422cf27aac48f00723d52712c1d317f1149631a8e250a4935860f38d60a0a312dc1ac851aa09f126c7e24d43871a350a6a4c487090235226d4c4830912123c6d44d4f9aae079c6a7504d8a5a157a57bc3c715ed25ce57b83c912e52f3e5e781e71799028e1af80a2a097374c09b503f8a8e40fa6aec4890341347e6ae81e71a3d412656f896d07aa2b92823c40b161d40e64ea83d3125940de06883829df740dc81c8af307922bea77ccef91df625ca394c7290a45411608d8ce296732ce41e689909317262c4c65023872a408c1cc4ec985ca0b8c1944e078566381c7648ef0a08713941aa83388d930b242ba827103fe1cdc35e86c902bf3f2c0af82929c8306142108e40a08301640d447438ce61d0a35cc6a90d7117563aa85d4816b380c05a503f81ae0e1a81ec4310c010c3602c830c9df7045477c8efb07aa2bba526c3cd149940ee1eb83cf14913bae08a8eea969b0054011809c932f07fc770490192022d344cb899a969b0f5c1e78b4c932f0f2c4cb50058a7a08427e3d0051f8d40e61ea83cf15d540de4b78971078e25da81ac40b083a2bb2258c493096140ce1108d72a02b361467182291ad1401680280e3132138f62aa901513252b5e09f813d15ad37e6215841716390cf6272833c811314f471e40878112021c0bc46278c4e40a42238df8a063034c14c820ca05f139c0ef4ed383fe3b4a816c09302f1262e1e5898aa05724cc071895a9df73bec57f4a0784e6281a814c4e703b91ace09e855501c60904359814ea04f0174089502589f213ec541471188d611bc28d43ed88860fb42dd87109fbf0a9c7ef82a8a04705240ef41538852054a71bc13d056638da810c4dd0a011cd60cc819d04c91c4638887349dc33c2415d813d1dc112c625884d49f8b137428145198a323f12681cd03071a33f280fc2e905ca0eea80ec19d05d2151c23c501b89a616ba80ccb0715ea155453a5017965a155454150158aa2154c4ab41538bb219fc0a950138aae183a808c0dd02ad403e15e862b0aa6403627e842b02ae19fc2ef426b8042006c0594111822209aa805d00d201626fa806c0db01ba2a3a805c0df13d5402630f86250b4d401e13e85a89dab08a411e8d168aef0b141094253859615dc76a8252a00b045406d8fc6a0072c0c1ea8af09c931084724500181f23f2a724c17f056e39227ffc3ff07f2051c61a4ffd894e257a7fdc03905e93fe66368c6106863192186c4af06193fde1a1873c9feb1cec6ee8158834f00e4645415b822209a20acc4af034d055e0ab815b02b12b1605f876092032d7c4d083cd16a1) (ReplayFast.packedGroup 6 0x11b41e983d10f8e226442c87ff80fa3b22141c65105061ffc3f84c779b3a0e346cd4c7390d60f144324c439886221c1e687c498870f141e487ce90fb0cac64b482f85ca0b9c174882e90770f243f7482f9b620ebc6d742838ffe0a0a410c3c7110d0a0e41786510506208444a83d11105208617182e705d2208444d90d910ce224c441885906c6320c43a482185862084441482f8ca20a0c41787ff11320a1c71a482180520b8c00b8821107603cc67747ff8ffe21f2601c2e305d2228e3648c85071e323243ec2830f7120ee014801705d220ea417c651050620cc417483b90420e340798cf0906720cc4468887218a42243e24833878a0f2445490890f9d20be23a846508e211b44418899112a0f4c84487c690430b8c1748391074636623ffc02508e20ba43ff83af184207940ef8c428fff009423882e5183a07940ef8c408f730b941748c73075e31da3c5d0cf0f1600a400f8025002e1efa3c5c3d510c90f0e17282e9219e43341e187b910760f54419465185ca0ba41de817705ce407c312836102e2188420080f7219e0f0c014801f004a005c32886bb0f961ee43e182cb0fa61ecc3df878b0a2204fc195817d01561be235dc2e505d20ef40bb82e7203e18941b081710c42100486790cd0052005c1ea88a310fa03b43ff886f01ba0cac602465185ca0ba41de817105ce407c3108401219e43341e18833111a1f1444282cb087e1fbc3d0817b027e2044328428388060b9417382e9055e43cc41082830786407c1de90cd219e18840b88401106622343e2888515f61aec33e87ef027e3b9a141c82121e611d4014846521ce220c417888d180615bc77087c519b208441418dfa99b33364688823d1a253b8660190f310421e840c087ef1122100c17382e901b63b8421c8d7b9d022122601d0f31106208487382e505d235ec3e287ef01b6301c1d78c029af717dc2fe90f3105e22344418475005235ec6898211050635f62bf85aa9af717fc879882f111a220c41090e710ca11d401482e305ce3f9411e823319b243a47fc482fa1e6220c41090e705c60b9c2c683cf0796215c3e288871af620bc2ff90d906c6221443288731fca0cac11e8c049af7119423a856d0052344c79082109a270b941748d7d075e35ea688c2e505d2344c1d78d1099b30b941748cdb075e336287ac0a91d9d37ee0828dfa90432084879c02905c6005c17490f301e61d9a879c47508ca427a878c1750c5143be2bf8264816b055c0be80b4a1db00343788332a1d711d4232856ea1d30a0c10850e78052005c07950e58a26202a395c72b00e1438e310861b0b550f961f28f3aa08312bc82050e18b52437e3108602a1bb02a40c280b8a1b70614540ca81089d436621890d2a1af427484d50d5830a14926a3c0f905961a04773483f85ce0ba441f8e8110b5320e1958c829a2b351c68a821d1a45316662c8caaa1a70b9c1748702a1a343442148423110d43463f7841b0ff11bde73986f70e3d054e071855702a53a7686887511d394346055866501713b262698ec8a19f0b94174810707793b2e76585269a6b062469a50cd8afa407a641cc97071a320a865c12d0b59142e17282e70a1614441b08872a1930b8c1738c8710c9431e0128017013d20460548810a18b0f5c1e690c5111a15f444150c385ca0ba407c80fb218543161e6901f1105430e41983c311053f967f28c269a3712642814221844208e484d4221844233141118cb48443088411d8d1aa18317cc2f3862888bb0d4c22e50bf84f639524f3c407084210644f34783884605fc3c144dd89ba137c31450bd8a7615ba85dd00b126a038c4ae50b98c6e16ba85bc0d71be136a611883a31eb134de312861f0b5d2bfe6d48aff1a7211f469b50b58ac6159423c4d038c7e340a50bc26f142d42ce8598cef074233d2859c3a3074a366a336c63b0cd942c66c3838f1b1541762fe905c9a0f0e8c1d08d06a15f0e3465150ad83be076c27582a8a1573cac2d64cfb99f60e946d550a99982088468b4f4f890212a47a750a79a4a164469450a58ee237da020c2fb00820be2851c57d077d41be27d84210a49081e297821d040d04462c481109e8b01447a24f99897e06d46fb81ac963f0064008807e89db025c27681de8d13150c1c34559a0de1b82262c09106ae0cea1facf991ec50df6235846309a90bde1fa8b1e80170ebc25382dd0b220e3c29682f70016002418586e10c8a193c3a2873b0d1213142ac42f78a5a129c24283af0b220df437e86fb0c8e1d5c17b50a1893e15ba7b5cf6b0d1d427e2fe856ea13b089c11c823d19a9426e84d8225046e35e284dccf5043e3382790c189020a09fc79050018afe4002328c0f90ca22bea84cc17d1d41425e16085530bbd055609e82bb02a9422631f9088a0d71184237856e94c3125479944498892298210ac54104293df63168f7ca0cb109c71b4993934a10ac49b429987720c5a0aec299042902f601e906a816f02dc0ae80bc92cf259c4c742938c260a4a4b3c8bf125e25144b3898d1f8610844be4967928a22fc4979065132205f41438e3518923a7c4b38665058a1d443ad8992a0cb25f445f898f125e18c40be84fb1d422512719c5c31c6540b627e81f0a02f152477f4f2588be11ac2b74da1857e38a2394c7291cd1039615a80e49a93076c047902c9a0709f4652c57f0b5d)))) (q (q (ReplayFast.packedGroup 6 0x1ed4075850b04da09f440280f903fe0a4c128450b833a06648778805100609bc0ff80db19a505d61ea880e805306740cd87dd08ee119c4018029072a0a94153881b02d605cc0ba861b05820b6428585d50ade17760ce8197213634c22eac015050a3dd2285c7dd10060b040ce8027032e00542a9881905121ed407580db213a32e2014c8030fba0fec40a813f004e005415782c51036105c2da850b0f6a03ac77380db0cfa1ddc40d880308ee06740cb84670336203c2b78557005233140f385dc8a170b1440d88030fba11dc0138467002a203c2b780f301c6155c167819d19c206646648e55100a091467643fb829a0fea27fc4ff071a0e4467244ff99ce0e8c6c344758bbe18342ee44718952120c264446d87420e3c6cf438b873a0e6c1c58da288671044214841d16b10fee0ce819b0b9a0ab205ec40107f6170421d40af802e05dc05780b1026e02f409943f9892213fa1f6c1851d410f0e20e8e3686df2f3c5f042e98d7e1a2a173c63d20350b8e2bf826884f7061c13d82e285cb061c171c63b058a0b62164c0330e5507f66588c9f191902761648631013903b63189098813b14441f640299966332c1138cd0804b0b3c82b401f8baa1c8a00bc017219e007c1e1801f002e433c8668432803f0b941748017077a05b400f901f0c3a115486790cd0f9e20344544017802e00a40fe801f01da009469a8887013a0b8c455409d83fa007c07680251a6a221c3fc8029002e434c44e841101390b8e868809d81e60b8a012c89301da007c012801705ce0ba41b7846d0312115472783630c36027435883f90d9643241e3886e88db07f43ce889283fb224c1e283cb03fa2232171c01f05c60ba4232cd0119f20e446cf40ed8a161fc4238846d08ca11d43e3801f00520b8c00b82e9110603b406e8d0119f215ce1c58cf68a17007c70c8c4286df217c1e38856803f431c00f42bba1620e841c68d8e850705c4099401f803e0a0c1b782bb219e0f0c219c3d311350f0e86287c486df0f141e5888c8577220c1e888988507007c86681fd83fa1ffc3cc885883fb113423a846508e211b4621888307a61f1a00fc36f003e07f414183c310ca1ee415d90d9110a215c1b187cb10e50aee17382e9112210e415d8d7a878707f400f846508e22194337866885071fbc0fec01f078e11d40fe886f0cd23d9460141fd803e1a04141908908ea00a417182e91fa241743b3401f803e433c42c801f219e07f200fc01f219a224a0fec7a3112e0d8c3f8887510cd007e17282e705d2007c44187c5203e0ef41e190c30c4218940b88177059610041b087a1110a222c439886503022044285832b0df204fc3d9401f803e226435d87d6803f11d4014801f08ca0094238846d002e0f543e387bf0ca21ecc0fe857286df221c1b78895219a433c45483d50f9d0dbe2198887078e22a4621885d05c60ba4875836e8867221c62184330cd221aa38bc28b0bb110ce1e388a910ba0b8c17485f906df1d9c269871685070a0c3c5836f0f2a19a43d38c43110e0f1c45484330bf2300a219c1fd1cae20dc17382e908663a0442681ff10511e9e3ca878b0cd2119423884ff0bfe0f2c1b788328f3b20844544799878a215a3cac36f18e61e2a38bc2e305ca432c194436f86de1e2c34086b10cd221c414181fd0f3221b4872862d08721c5c22082e705d23a0442188650fce0b2409e85b7078e05f44378e571d9a20c238bc0a9101519a617182e505d219a43d687b1190919a617282e919460ebc649436f8f161a043ca828303fa43641b1836f0f160b8c17487c30cd221dc3d388728cd31e2c14182e305ce1f0c1958885180617f42fc87b91fca087c412436f888221b43cc88690fce219443190e502fa04fc1b783c7015621bc72b8831059603fc34186690a121d3438b8ec30c1a1e723ddc2c521111e7617182e51d951e5642a879d0f291ec61d78c808f5b0d0c3e1479d8f161f0c3ce82e305d2216c21c88570f4f0dbc6018c850bf20d0c857479d87c643643f287c302fa100c41f885710c20aec2db81551806336433e854906861ddc2ee46818d021ef41e488568d030d8c34087ba8d971e743f5887b0d9622023cec79d0f4e1eb43d8832b09ee20ba3cec79d0f970cac3e1c2e505ce0ba464783af192d1e763fa88a70f3a2282340c0fb0792110420182e705d22194445883b0f4221cc0be80ab0a221f0c4428e8121b2212444882c9027a1a040aa47c3827e0cac5c386f88f770d8c014801f004a005c17382e90f7e1f0c3e287bb21b21f2c1b7887c8f771f1400f8017005200943df87d305c60ba43ed86b109ee03b4127478b912643343dd878b10dd20361ea90c5110d1eee44987bb0f67433c3d986bb0fdd1eee449901f05ca0ba41de862505ce05dc1b081710c4210041e182cb01ee0a0c0fe857302f61aec4428873111604fc195850b0df202ac3d0479d9d4a205a365c79d1d4a20322b9c2e5203e189417382e9077a05dc1b081710c4210041e182cb0ae6433c866840300520b8c00b87d70f961f0c3e986310a220fb43dd82a9055e1b2c3ed85fd0f8a03b43b3489b87a21f5a449c89b0fe121d644988749137320c44a889b10b1336617182e9190a439c1c88c009137225c3d1886711260d8c43a489382fa14440558f7d0172226c32e90d90dea224c1958e729907220c23a846508e2) (ReplayFast.packedGroup 6 0x75c0aa809f00521e6c3d782c50f1a1e4c3c781d314261aac33e83c30f3d075e02b815503ae00a43c68ee50e4e1d343ad41d780ae055431a8029030a13e4750415583ae015c0aa88010c5a027c15780290c2213e43ad87e30e920fec3aa87f303fe3b8a0ebc02903ae015c0aa809f055e0b143fb87e30286080c3f941d78f1a055602b815503ae1e6c3d48793027a00a404f82af0c22074c3d78a130d4a1b0c14a85bb0f4a080e2188e1883af015c0aa8023002a026c0be8029015202e432e865f1c361a7c718846708e60a940eb8503013e0abc0ce8197033613ec716802518b6086463641d78052074c420415582aa075c0be802907f6027c1578e9f0cbe19dc10188a5105a3bc44474203858a027a0ebc09f058a1eba0aac05707f600a428990f50c5a027c15780290f4a16d420b84f91d65038633b905e815b3a2c74f405790f21e5445787ab0ff61e1c4158799109e04f40be8443005202a404f82af059a063405c8e7f0cba197c70d86c10dea19dc50980ad1e1214540aa814f03ae015c10184170856038432486eb1e751e660be802907f6227c09f841720be380c74f47958f561fec0be8879013e00a474f865d1c36284c0e982c5109d1e2e3088792826319bc098477d892615ba032c06900c91db669882291a1d054e2db81528cc70614331475387760f042c082108e6f3db4184472b8b82180a37cc17f20dd1b8e37190408def00bc7bf46cb896e3f2200bc01721691afe00b876c8d7b005c84746bb802e4202359c01720fd051e00b81468d63005c82c46a7802e412a28cc0170a311a2e00b8ebc8d03005c7134679802e3842086c017021919be00b8dd28057005c0154479802e11e2334cefd0c1d189e0f38c2a8bbb065c60b45d5858640321e1c17f078511b61ce846c84430abc11045b380d63e6214cc4bb05310576069815c80ab10fc02a43ed84e21aca158c4e70c4d094e2208252854f109c82942a58052074c40f414382863bba0bac4fb0ea5058e31a83ec81d701f40ba409f8562027c0ce819b02c60e543f180290046005404d81d3054d027e0118015013e026c1528028813f027c71a82b1033a066c0b18395004e065c01180150136313c60c828501d6207c1128bfe854b074c1524569843e331a0fac17f1c55027e2b4819d0336058c1ca80290046066400a81d30fc6212c158809f03ce026c3c98c2f015207d442786351c19027e1588023002a027c0cb8c18856306740cd8163072a0ac22b4c19d0336058c1ca8023002a026c15882a7833630f2152c19b056e30f2147c19d03320a0487741ff881e1fb20b1c1ff02c619bc3f0819708ce008c239819b002a140404d82c320ad058e0b181ff054a0a3c41542a582c611dc0ce819708ce008c239819b002a370c2b4863f05b205ac15285010136175482b428f8f1e38d44138fdb0fbd058e0ff8029059a0a1414386690a2618b42ee878f0c1e1edc0548575030219e4153881f0b6e16cc0b186190e6e1aa435e8e31051e2bea2d9c0290a2602a40c082a71d8e207a153c029059a06740cd83fb054e0a942d988228cf307fc16187de8bbb0a14143846708ee15a40ce8027032e00542ee80eb044117760ff8285050e119c23b8569033a009c0cb801501d617742a9909d0ffa1f5406d8cb88cd320ac3d58029015206740cd87d1115a0604072884f07f60a9444f87fb027610fc20b82c11a8d07fe33787af107a19a414281ff115d19a63348477033a065c23385691b8620b2337c19d033209e413282630c3a05b416c41ff8fb2060433488b1005202a433781ff10a119be31880290a260b340ce819b07f60a9c15288a50b6716cc09d843f0ef907fe3ec8669116200a40e98e310d4e1adc57d81ff105919a60ce80270332066c00a82870c7e422416c90ef0fb220b440080eb02d620f406d82a504de17546714153827a054a328c1871c990ac632882b1057a1f8a328c81f056e1f7a2eac5d5103e0ae441645d5857e0ac4428450b9986086c68c4175832e06640ba43cf8a2202ac767425186561bda122c5c10c0905d6145811189a6073a014c17502222014285819d0046066400a82870052026c6178c5f048a313a014c111100a17543da802904de200a014c197050e04444028029100e067440181ff04a234320bac8190baa05d43da411184f217543da819d0332044440990ef079e20622eac19d0332175485f88048bab175440145df8c5a13e42eb45d58bbe0a248448029100e07fc0ce819700460054128809b18290946128819d004611cc00a85d5046219a43288fb101363172334c19d0046066c0f38ccb1cf630e2328c19d0046337c73d8c5a8bab0674239819b1ae635647d885d48bbf142c1288029100e11dc0ce819703362064142880303fe09c46b98d691ab2343471d85d583ce35c2128c2510a1700a440382b1100509463ee88030a161ed41288819004e065c00a827501b603ac2ea85df059e32e22efc19d059e42722eac19d032e334c1138cb68a17094440c8029100e06740118199002a200c1428e55100a09c40ff829381363132128c19d032e200c128823d0452036c11a8d0d05121ed2128c8030052201c0ce8027032e066400a80f304a20a24800880503fe32d41198cd284a3203c4018029100e1ed4128817b20ca2022128c6750d8219e435b88030052201c09e8027002a)) (q (ReplayFast.packedGroup 6 0x1d4a415c27112790a7e275829e9053266c06d89fc904f033c3d648258b9a3faa411c63f0f191fbe00c87ee853f0a7c0ee48218a8630d240fd0a51be11e4e31f87928fd70c3c3f5481d80ca0c5240dc4b90d8d17de2f585f690333ffc1c04817849a2c4240acd291a1a08a465b47f79a4e1fdc67540299c0a00a22c2c4490b0a11e2409c95b04e62972408ca7512f209bc55645cb8b9611e2407c0ef030e1a923fac4690fe92036090811d17d5202e64c811d1795202664685931911201e2a1880581a230d22fbc5f70bb9200e64c8bd09003164463547ff980230341a18c048ffb281420d89fe8ff724541eb891086271b2c18945878b0e160c23c43c39dd60f0a3fcc4a9186513a627485dc8fef08946b847f588de162a3f9c59d0b4617723f8c4e308f11fbe01081128fdb04745fb47eb9c320da214ec29d02f11fa680590bb12cd1f9e2f485f50bb91f6e09087da8f5301a43d447e5811e02ca3f1caef206a2732103c59308fe081a3bfc6050c42130433c450789ba1dfc28347e185320ca23efce4b0426098a3eed0ab0e2d1f6e08e8be68fb341145f747d78a82097c26e8478817b02f421a45a98c42186c2d447d5808e375a3e9c11302f11f466c2823d19c51f3e1b083688f9b126c28147cb8dc611e23e4c23d18fd1a8e02884a90d451f1e11a8d308f8b12e40d647c3819600aa3dfc49f21791ed63da87bf1172038c45a47bf81ba037c46547b5917e23c406d88ce82133e8c10781090f691ef633c86008f73183c503893a8f6f051c1fe47b585c609a425984d4891b12347c847b3a0e20f623d8c70907b11ebe04a80910d151eb62a082108547307464981e71881052615181e2828b05240a2802a8f5716ac2bc82108f530ee475c47a7812a0cfa3d2c2c509da3dca3d1c10502f11db686b876d19711e8619a85c921060d823cfc39b07b51e7631c843108a91e6e2a8842908e91e660c4810702650f962478ffa80cf019c0318178877f122c732410b86820f92078c3bf1c86042c0784787807a1e1a3cbc5c3058a18123cac09302f11e4e2bf90068f233fc457184fd16091e3e24c906b0a011e362be85ae8f170b1453344459686159a032c44500c91b2e22286ca8f13111480c4787888a3dd226ec44509b91a2622286888eff11148604753888a352210ac44504290a4622282908e67111481b4731888a1f22043c445010d150e22285428dc7111483046c7888a3702361c44520cd1a962228fce8d1711146fa4681888a3f322a0c4450a81034622280d08cfb11143454663888a1dfa25cc4450971167e222859e8cc311143404649888a3782314c4451b8d031e22280c68bbb11143144179888a05e21c4c4450a860e222ddc5ff0a0914ce35885aa8a2b18f483b447d87a62a4a23bc3d1078e2a4a225ca8d07962a22217c03112bd105e4b983c507a625c2209c4cd08f1102e4ad83c512b10fee2968e7c87d311ac2b643e780623c1471080311ef50f0e46188c10796231a1dec03d01e50ec61d78e00872737cc01b8f8a854b3e042478e911ff50a564f4829393ca0f2c4f6428f81561444742424d9c3e25fc1e98b0c848f102c2118b2082ab055420e904682ab276420289d4829b11bc231850281ef03dc4a283d7148903de1e883d3129900a63a9810b0779008e2c882ed0daa1b443a286470db900760a685cd1ee60aa42768e051d01005600e878f02aa007401482cd013e0674011819903360054054882d058a0a9440f87df013604f40be824d18722dec1678169187603dc12382631039093601481d3013e0abc35586c7040707e430a8e9482ab0554101801d1055080e101801d0fbd080e743802882ab027c15780290f2e1eac28984130f4a0fec3c540eb982e31bc1138c4c803b027c1678023002a026c00e815518de008c00a809b02aa03ac2ee41ff847a334a0ebc57d0b5505560118015013606740cb81550466063610e8c1482ab00740ce8c5d003a065c10c8b4d185103ae0ce8023002a089c149401d88ce11dc00e856c80af38542be8f18804f18d4293401d804e00741b5402788ee119c2b781d701d6134c00e828f013e11dc0ce8027032e119c00a85f101e2379414382c50b5e15f461a8155072613fc10c823100ae0e6c66b4155805222243cf884718921fb202bc029032e066413681cf00da055413788390f22015c41a415580521e243e887cd00af02a4331401d80ae0d8c04f847708ce007484f8d34803b11cc04f8fb1003a065c0cc801500fe06340e7859b03ae2d340aa41d7813e11dc233909e831b0b3c04f415588ee119c2b7801508ce015c31e8de90896027c2f2862906aa321c4294057805205540ff8057030a2a7a02bc05703ae07fc14a8e6b06a206340aa81ff030a015c31a80291536113c1f383e9030a00a40548635087a144c1668f071cfe19741d88e1b0e6207ec12686e2831b07fc02b81d7052a39ac0aa8185005202a431a851304061aac3a88e3103f63c5429384a908fa06341e18f3b0dda1ba454d871d0c8e113c21783d109910f0e1a28fc2831b00a405485130d5607ec1a880591c6239ac04286350ea23c5416f818c849710847e1418d8052144c31a87510a4e11f426c86ab03f610f4166819d032e008c0c680150df2079c04d8661182a14cc1258732852b027c014887f058a1fa46248844840706147cd802883ff) (q (ReplayFast.packedGroup 6 0x19e431d8e350386096241bc14d0a0a088439a82790422083c01080d31dea392a3efc2791c9a05ac0b681af0fbd091631c8431048910466308f59182d1016202841115190c4642e8c7884b309641948311114a162a3e8c60f12be20da3e3c39720991cd639a8afb0fa21f1c65c47d1845e08b466247358fa21cd4694823b196d2c364ff841516ad27e618d8360880f108420389f895f708c4115823319e92b060dc805f80be06b24f6c9ed20292ab61948363062d2a7e0dc815a915b0c8c4564a978f0a2a4e02486a494f70c840e7486d9bf221b252ec3d1078e2c623e7c7cf06d52936465842111e915162a29031103525360c48f108b030c641e040f18b0203c23e7c3190f9d23be2408ebe80c3018418e899490db2c9c20a8b58906320c4477886d129923be418903b149922e630788f507ae22e204ec8e711de23a447b88ed013a23ca4a3c6150a491ff63fe841d08522d8a436c3cb07ae251a076c60f141e26f454c80ed11e91db63b68c7688db150c236440da166088453742a7962a21b4586415582aa103415349f7850206b248ec3d512910a861ad832884b32474194425784ae096415090f102f102762ba809c914f0d8c45349578b9618bc31a8b64923b137482885dc906b3efc48e446d897a0fc441a846c906f20dc4ab47898c1e26ec4788a0d01da2a3a150c17905422162106c20d0f12083c441835d0e2111b62a18cbe87170e2c23644119516101c53c440594ba29ec2028a7c854f055415384108b0b18742c2446d88da369c1c68db2881b1044206842713ed103e500840f13ed0c4618883288b0b1884312858494bb10642068a9686230c441b44a17859a42523d3c5111ef911e627083570f4d052636584788127024c0a44a078d7610024fdc5950b2e32ba4f6c9ed046a087466a49ed99ea086c6bc49e78cf2180a4f2cadf15ca0f1c5704795811e1e524bfc82509da3a024b9c013104125c600d80b3110524761ab8178923308e46c54223844608ec669490f80663d3a455c17d1185215e0c2817f1169211668f8d888e27211445588568703150c1c04477921e11dc48c83c71241105e20b871288ef0f441e2891c8897183c23b844a92bf183c1e883d512b525662fc8504925f16547a842e9925e38d213bc27705d2068249ec89d0c9124be2dd8e18922b0edc40248f991060842468c04b0d491ea63d483609183004407948b183361982457c2d3053e17723c2c16f0f0922b673081348897112c30748a9915233941d28d8a8b0f1a0423c42658b0e0992455c1e903d6342a454c3a1074633b2427c4e709d61922424c84f18d921164248d268ab7156c63647b185a60b4414f8f49205237342ee82610539158636a85910f61156e4228c1688b3158422c855a9003200463748a79cb60ca2452c30f06d1228624c814d0ad9227e045902e8cc316842cd8660913b14e42f1877c8cc31984371877c8557034c15547d18fa2347242cc883042510ce219841b10b115ce1128d7488cb3404232839f0ae5226e24184a911f10a9e15389e8913327c41e489328ec7304c3b1481781c6037c496424d849a205a44bc22718a1225669d838f1a651db61d0838f1b310886110876c849b093458c83c91305224e4388d2c9123051c20047bf8b5a15f40a590b90f7d223e10987110e61223631e8ca4911714641b0488998d231841a08c64910f33a469282251add140624c84dd0bc21402442d0051107034c0678178910313a419f487f92de29bc06d89cc90bf18ec42f487d8e221b8a274c4e509d11c4e389896e88fb0f2423e487b89d6139c3f94873847a3c9a2d3c5050c6e21cc2d348798c7a169a43bc6370c090786073908d03c121d64f489e5079a24ba439c4990bda1374281487190e208dc10f8cdc90e335dc1128cf290c7307c60d83411845054e15a8152815f05bc05742478842091a3d0c2c3205915162a288628b9718c42e547978a2e1e8238dc63b0f2d1abe01c8f0485330c8c38d406980d20a6202ac6af00a9202e16f90ec801711fc00543ed85660fb21c1c62b212d035606a83828e6b08dc11c8cec84cf099c39a810c8333202c0cc826290df32fc20047a78f4e05e2436c3cb162121ae304872b0869039652a8a1514a6283c0728a1a896711bc27584b30bb921a65ec834317c109062268ef70481219e06886888483090420d841d13c1007e317801f089d21962be90b88b0b16142ee48638536083a04ac095067521863718eac90bf17042ee46b38c421aca42ec1e518891f4e01080950fa51e9e0a387a68fa7198c3e9441182aa2c74588841113b505564f3815490b700e460b404380861a9242cc40513f5125e25484970b61215e6ad8d1d03ce360a42ac469062d214e01c8f4e90a3079c62347638ec6415a427cc3b03d2317a426c45f1cc5212e1d0825d84663d62089c25d022521266b181e51b0500ae337802b018e04ca423c4eb03b921160f58c5e8fdf076c3f78752908731b460b81e718752106083858a907f2b942a98ae6896712cc2c5483d83022342405c58704cd200e40588029077012c780483981263f9a41bc3d715190e4e1d58392905709bc56047b98f7220ac13a8a16905720ac4a6483587661772419c4910a0520c64a4903b14a5172e319862b16c1171e15685c70b9520be312861f0b5520b685b8df68d6713bc359429d853a) (ReplayFast.packedGroup 6 0x2c62017c02f16b20d0c0508c88805f00bc6f68ebb17d900be5c38f8516b200bc6f68cc0805f2e1c5e584a3005e1c6c69e402f970e3cd45e584a31a96118c23d80c11a8200bc29783851a2d00be03684b71a960e941d7826d00a60c0c01784d705be116c2c783851daa345c0ca80bf0ed61d8433586710c8a1a1c321875d095e12ac196855f060e174412943859d26035c1c285810421116e4b983a51daa345c2ae80bf1cbd0ebe09a85ad028e2642060cd4b074a00bc060806d096e0ebc22d86551ec52f2e6df8b879bda30925acc0a1193528e60e081348a8305cc2a0493d89023dc248ac0331e891f7626987dc8e3f05b438f432b8c720caa458c31d14711036312840c8fcb0b14719478f82fe1e3a031c0630fc901561d580548cc3124c3304109892604223eec28b0fb91c7e0bb89148b83124c458434f927a38e2195c5c120790546055813f0656054433a86f50e1e0d3c30a871e96531e540ef4ad9851616b2268c04b1bb1104e2688412958301dc346486f92b221ba333c1d3056e3bb2013c0bb0cce009a04dc02d013636ea553c1e71ac92a2e70583ef08de3ddc1c34a3986a63f823ccc1c70f311d062cb81210e81279e0508c0e9317126c79942a5847a0a92305ce3506d509ce56c8273154d16e630585b0828316e4102814092e700a41c248f9839604d21c8c3910462086466b838d19b519f600a867d0d4d1eae34b87aa8a8305c414e43b98772177212bc54104ad21ae61b81eb185d218e27087cc90b33ed439a47eb8c7e09f46be47bd8c6e21aa2c2c9731bc90eee2c283ba8f6f05bc0bb8132877f0eac1df47a9859e073a38dc3191d25194e0508c5c8013002434741a989521b9432286530d221cec0d481a104e211c2371c88100421a22111c223206633b2369c35306511aee04f86370996133c4f3461d845624a2300c5630d7d17a630e90de8b0f17bc2f186e30b0d179e1f484a10f9511e623484611d6e1ef2233c60108ce11e22d4c8f1141a2a2c547814314c9127636982f488f316a430044678b7e16f435f440d82ee1ea203bc467093601dc2ce82870d7601dc13c82d5059e119c24d859d093a126423184610a0a138c2f380ef041e3f7c110840d14c60adc4dc4467850a01de174836b05d201da1ffcc69195608cc61143b78a22144c51c42a196c63b3c4ff4147a14e165c2ca8d4a80ef141424c84910b5a028424d849d08c6117c4378369013a1c6c16888f900ee0ca415087eb06a621644314077893212442d6849d063a01dc03d814702aa1f44104802918b1051e2f4846708c6051c3db83ff06ae0d5423c8805076e1f9a431c5ad0cd216b462c8dc510c6222410c8b2891f301f47048ac1039d101e203898a8d77386477c425784ae23e21c8c39107461aea1c8cd33072232ea1fdce051e1a3b7a170c2e107f50fc61dd85dd07e2219a5abc4e11a350aae77482aa969b2fe460681e717ed22ae78e88aa968701cc71f40b387423d6202dc05b016505460be8150965b06fc3b14b2998a20d0462a425b8bba096c3e247c997fe1f2460c44b797da046c66040a3896e028a58ccb191b691b163628ff2961b1ad459684f91651101e2038b0c964330dc2548cac87670ecc25d853f0b152c765478a9109ee29e244aca7514e613dc53646238c3e188c30146138c26166243dc5c30c72180a365c5ad217215ba2d1c49f0b4621ec3e546058c0a225218ac6cb06290df61be8eac90d321a45ea4b199a8a079c6b34afb893e0bf24f8c46f1d310fa622f83e892af14f406948839106255a2b9c5731a55255e47c87110f5924be11a8f6091273fe40fe892f1fc921c643890a9112525461fb809490ab006442a493b925207f411c8fe4925331d463e45018c42186c28048ab9ce2073a39cc47f0e71214661288511959229628986f8880f1134203898a8f1f05ec45545e18302285a014c3c1005116760e380150392229424c878f0bda1784494859d0ac6052419449299142229248cc48105d9229614388a491730f344fa414989ba0522452c2cf01390c460aa831090df17fc04e41319c7e1e1404c405f9ea6017a03ac07502611aee1c68cbc8813091c20444c18bba130435d486d90da2a3454e842514f921b64368a7908362a0a436c419083e2a4242ec63d0b5d215e1e883c713e1002632c800900e120de26985ac8fe308ac48c428f8c5a0a3a123c24710d91f8622689568fbf18f43c6466d858a19b23e1c19d0f851f5e0cd87f080ab00dc02a41098a7a042239bc6bb10dd1ace0be8e7885bb0b7439b44b38c4a1aca222c4e70965043e08787e0886706743eb440f89261112204c4090866103a3c4c2331afd1dfe31d877e86230c4461142aba05e1772107c2110556083a319ce8d1d3d18161d08d42804711fc1d0802287730ee40bc409d8a0a027412cc2850ca10276077809c848b3a9c542409d813a01f4076c2850269027612c860f0a0a18ec7b4814d09e200540768e350316091413c878909c6034c1ca86330c6220dc24d86790c0a100c1b1809d07aa1f7c494483781a60e541ea90b312520adc4a844e389c63a5c22388f9204518ce05087e91422389453440ed84b213c407641838306215a069c211041e034c72540ed8c1e03b431988b907ae24a44ae87dfa13224ea12cc5051ed2053441b849d1bb637b475a868d00261f7c0df8015093a))))) (q (q (q (ReplayFast.packedGroup 6 0xe41d0823b171e06545c58083172212140e68b7f0b2a08cc1bc86cf0daa1b6c3a2832f0aba14ac5c4437990820e8435741958072020c5c88841072e1cf41bc81950c9608cc36a8b7f133208ec5b381cd171d193e42085f317160e5c1bc864b0daa193c4cc8b668c9f21040e28b8f072e0de437e87070c53110421e898c8be703347e8430d88861104186459f873a21022b0c441087a16443d98f3e87b3020c420850717920e84220843d1fa61b3c36a86450e120e141ec8b730b2a07345d64307888611042b086e10b3e0c1c5dd459f888210f42c88f3f07b241cc5dc4561888210f4325870906f20f642c88bc489370e84420408390820284041849b08b216745bf8441087a01dc560850316f60e842ca84e107b22e2438286db20f1141e1d0823a8937126c04180a110820c641908561091a141a2b0c32106322e1424d8f37088611042b08f3f060f0c1c0298b708ac31b8436f87090dd641e42b08ac11755158624d8441087a16441ec83a51f4e1a345cb4507888210f45e08bb70b223cfc370870907b20e947d38b9a88b302845c1408388b239d4050884100ee020c5c183a1171a0d042488b8f085a26641f28b67038a2dda216c43f087a1b3c36a86db0e3a41e44d6842c8923110421e859107b23e7448c40839082028473a845901062e0c5c2807709160e8424890790d1a2dea248c44308821ba436d864f0d9e00060008306810714b403b8fc508b2020c73a80a110822dd4236849117620e3c1bc86ff0dd641e43468ba8892314b403b8fc510820284041845916ea11b428384bb17161b241bc84910dfe173c3758f6720f21f5c5bd452d8be61412248c8410742028429683790c961bec36a875713321ce44a244598c5202845c440839cea18a40508083108108ee220843d0ac1020e2488b8317120eac01b847f01061c743a283ab0a0a173c4478b8d0b762e0411d859108b11246220843d074a2e245c7849110661a347e284df0d5a2dec2cf858d20f22dfc376811d0e120f724d6cb7b0b9e3c4a4c6c59107b125c66ff8f3e8ac315847e9452b8a563e0a4a2cb8f03962d9a482c63d03ad223e21f843d068210b2420c0a117250e16221844120d10cbe1a1832e83bb07741c2875308d211bc08288408f4f409453f84fd154100be0178cac8f1b165c42144ff8e660e041aec35d06cd01d6007801900e90e461c884fe84a3288c3d38a41111e18fc128894509a60f3451e82870f19236e15e84f48f4f09444a288db031624143d38a47141a26b451780db1c321e742018151147d1e9e48288db015609444a28181145e1e9c5214905946a0d8c511425184a2288a306c6bf1c890446144807d0fba0442128ca4311b62414520818906c628bc51a80ab0a2209445238ecf1359094628888db015613ec3ce89ad147e38343068250920b223c4828a4712e2134c3514971920a291c44784d3111e15ec338807d15b21f741458565127b017c0e749059486236c7ed89ac911f290c4478945120a03dc5204905944624141b18a34920b236c0c08a450c6202ac2888175145d223e5218a450c62288c46d888f145e0d8c51a80ab0a2226b4475c17d02e9223e52081871446291403e82851c260f2c51e4853931a42444f4483984162752292c4f90a49205e4358c10902b0864119865283ff20540ff89e7044a194a0ffc22703fd1f5636680311ed51dae15e80db0c251d864e88acf160624246248a288e2324145788acb139a312451145438e22150a3aecccd044a3562177c2ef18591c6e10c823119b91c5611989e68dc7223c01089708d7323ac53989b914c6312450446a3851642e21cac0d30729001e00880068ce700f46ef46719a0606e4800466b850a19ac4aa892d057a0a14077820b09e919ae14282870ce2183c33589de8ce319c41ea8a788ce30f5414289d50cd703bc15e80db09eb0b3c30944af81c6279a03cc13500f200aa185c0292119099e077820b0f8215ac4f3420b841625f440b89548417036c06e8a788403004c105826683230e841d189e682b30e347ac40ff895e016401c8191090e0b6c7eb88531d823d5436784f503ce19146ee86870e2a0c2c0ac9041142609c410080ff0d723f2a32ccff5127918a603b848c8c2702845ff45d780963e822e8cc29196207ac63f44b7896e32c210bc22b042e08b465a45b980e604ba0cdc19b0bad094620a82508b4712a42dc4009847a00222c7c5e30bde12e22c0c5931f2507a60f481eb03ca333a0f4ccc303d232ca2afc0a10ec512de0f48c4a89570efc36c86731589128e1f780e6889f1f84227448d89c2140a244c3ef20861b8a22dc6d709f63f5216ec4d705b90ebe02880330d4613ec0374385a05222ba196cfc109f218b467f425389da1d4c4239029081a17720fdc51303f5066e3068612818303045c3419589121bec3ab81948183067c01a84f109da214201ac4f116b20d0c017819f0182028464481eb10a231ec01a8c0b1d762f7c0188489033631ac1188d5d0d1e196412982fb05f2004423081de84a70c647ab8c908337066c1298caf1bc617f471c80111e4a40bc2d14253806a302c75d8bdf047a046c1d28008806b3aec5ef8b390096399c7308319195e118464884471072014c7878c6b01de04ac3144009806a12340048f1e832b13f482640c196b20d141a18da509e200bc0cf8ca70faa) (ReplayFast.packedGroup 6 0xabc2898fc10e921d544e58e19106e100c80b428382d60a0a153c2a714ba2c6c1e28b24861b03740718952860f037406f89b8860b061c0828fb8801311fc00442dd8c3e189426e883285033c8c2d6425797c22f340f58bd284771654658405b86ae016a108c2310e2907361308178832b06243d14109a0521cc401081da819f137441985a6803714f42fe80d704ae006c33981090aee386416880cf105a04cc1044109838e006e167853d01ae3ab4084801b0652095c2b684a1033a17f42f885fb08f2073c12f90510329035e12b856501ae006a084c01b0a7a127c06b823b0421035e29e856d0afe0a040e686ca8037035c00d82c51a0609f40dc8108803717f42fd80d71c0a14f4796801b0aca08440098de90d2e11940d1829701423de41b7896f02362d3200dc0d70aca17f42f285fb0a7a08440098de91e5a068c2f8801b1c0a3f8c8518315052e0fec34b8d3f014211941518fb30fc6328206bc0d704af0b1479640d78bfa17c406b8af71a7e3bea06bc589032a0f046f887710bfa14f406b83870a520d7c2f285f10626006419e423b8026378a0e6c4d31d59071623e840a800300042f041bd8002285a0ddc0011cfd06ce000868282d300040b441b1800218620cac5f10bca17720a5c64910c103d631b846680bb017476e40e99b22348c1138d6c81ab095c110408389261f2a027c493096a3d1a023cfc51ed21404324905a8003028400040178b421df444e8681002d000e1dd814b1eb90006023808316ea00047338b828003000404180ef16e900062218441087a04540018b8d0736013c5c280010f3e115c1828704809f000c5c6839b022a020c5ba8441087a1e7c38687090cb61b543578b77009e2e3c48c874f068e0d045b38b9117121ebc22e404f8736013c0d981bf16ce2de448a8b7e809f06540e2803916ed000e21f8441009e2e3c24080d50e0a1c2436d86fb0daa03a45c5838d05e6000c1bd40e981062dd4023853b1f062e24197907917222dec24c85f91e2503560278b8f01aa2e14023808316ea04542218441087a0f6c1ef838d0b1a165c5c58b7f1d1214ec78b83b502563e0c7b283f30ad62e245c8817908620d0c1ad8b0a809f03545c28115008e110421e8493063612d4027870d07be163426a404f81aa2e1408a869101ea2d9c01986910cb60c6c0238071009e01444ca8b79069e06cc0dd8b8116ee03a45bf40f581aa2e140418b75008e04b403081c516fe0d3c5bb8b8101d308ac7c040d5822a03a45b380d50e0a19141868f3f16f206f45c740d581062dd408a80e916ce04b45bf8129007a0c0c0238015088210f41ed83df071a16342cb8b8b171e3a2429d80cd01aa124c76b87011f063d9433e808f096503a601983f50709020e07a8b8d0886110421e839f01d22e0c01b8083171e120417982dd0daa2e1438483db02362d9c18e8adf15d20d041a98b88810703d45c6839f03620c9c18d80828363072c07a8b8d073e0364220843d16ce046c5778aeb129a25ba0cac04709260c7c0e28b8916ee0d040ca83e5085a2e42074c0f5171a0e7c07440f5808e03d45c190871e7229846f6831916ce36e45c78b851e7e046c1fa40f58746011c0748b83006e06c45b3823b170a03d45c885f9039a0b745c741cd89320c9c81081cc85bb25c47ee40f5890e06545c480f5064e0bcc4b88b8e81eb10fc21e8aed15de0fbc1fb80f51f1908ee5c18061088610f411d8b91032a2e24458835309762cbc152c2f708a2177211dc959008d073620783f909be19220d8c0e91706110421e811b07b61c2436a86af0e9e2ddc0e18b8e81d3011c8438f390632020e5b3823b1709011e42080e9008e020c5ba8ded14c23aec5bb8b8f16ce41d4347870b074a18a2041c0e9008e020c5b383231671020e02380e91e862e3c42080831722121459c83190b222e147c98c310709011e07480831082110c0238de71f0a073475d82fb1bda379418c847b20f62da484281b10b220e945d18b9d172a2e64545818f00623ff425380531736153c16e41cd9f0a03a46f3804710823aec17d8ded06320a940e68b710ac22db2152cba10ac22e620e6c23b02362eec5d281cd20fa41d211dc441087a046c2ac8384839b110421e859107b906c61b6838f060d03a642080e9036207341ce8bb2839b126c0d8c1b101d21164019823b1f0a03a422c81b1006621041bc808310822e7c0e68ba2836303a4041884103622e0c5da8bb316d60a941a28f5b175d0d161a2906c854b06c4074859f176506c642083a1036203a41528b6f072e3e145cf4397810603a45e38037032a3d6c5df42a5810621041cb8037039a2dcc2488bc907b22ef418f81c517862e9c1a082a48923210401b8506872f06c404183971f0a2e8a1cbc84109160d1c1cb871d0daa0bb20d8c84101d2020c5c88b8d16ce0d1c1d385d304761c6401c86450db62ddc1978b8903622de41868b8509220c7c5c741cd891607321cbc3470ba508ee420848b01062e445c681cd868e12742e940018886110421e83db0e0a1c2432286d5000103a6050808310822e445c180e916ea00dc1d58195171208ec5c781cd09462dec1bc8b67038a079c5bb43798756110421e899902363e7a0e6c84117062dd401b8dd51715065619786e71fed03a63278b771082110421e83a1032a2d9c4cc86d50e1203a41ed41959082)) (q (ReplayFast.packedGroup 6 0xc4e29f871e861b09bc1594301832e179a0a8c41502a10bde04887d285eb124c2c3425f8f5a097c180421d843a08d465a421b93ce194c10d81fe85c30b3c634418d859e03ae0758815031a30a2070ce9b1dca0584070872283eb392470b81f485670b844c182b313120c7c1708983056626244c288bd1b422552177c2c302fe108c27c85250c2a1e0a05fc0bf02850b860a1896d056626244c2836312f60f3c45e41fb828603bc0fd42b3917a0b84159898285c319ac0a188bd130a38d416289651892250a159c185130a0acc4c3863112862a6c28980a9028639a47068c4908060b82159c98505660a1c45e8143128631244b282c50c150ace159896505de0bd41a3866c85df050c4aa80ef04160bbc15e861285df050c10580ef12fa17f417b42b385660bba17bc1430142302420e8e1913050bd61778965058a22f417789650b86260c4c287bd10ee13c420190d50a26250a177c143130625f420e8985056e39b445e42b3868e0acc19589810286418c4aa897d0286381c3f589608567050c4aa80ef04160acc30982ed8bfa3862170c4f10fca259214dc63b0cda3ac430140bf81de02fa14cc0b30cb9093608d834084931e3442842438ea6084a0f2ca6103ca21742bc85ad1c324284114c5fd1c69079653081e50b5a399c191813506320d7c126421386de210c08c8b4c83f7082c1a041e59e5e421c2d641d586a60d944a882f708a61144032831283470e8c1a041a1868208dc6c1419d846208ac30941498a2619743328e1b0ea207ec0d281cf0986149a095ce550b063a62092cd0719fa0e946d640f3824a04ac0bc40c9861a3e1c60d405d8246017203fc07f0d160324079410b88be11ac2bd86ca81d3132c33040d18a76206205fc20b0c2502ce70d86c1040502261b680e8810b02845e840718bba39142e085aa80ab150c1c3403384d60342014c33910aa0cea004c0011582156a000c00100120e142824009800230ec0048c61006631bc2458c69074e01dc2468c651112021426d805500e21b3c36a87450db60cc4044810b07c606744e080cb18ce305c2a38e2303ca317c2b882130052162414d82d30291022662680891f1203aa044cc6118de122c78d8801038602ca038c2ed18c1015626d808518d231bc6308b7d068237cc36786d90daa1b6c3a2833102160f8c633903f189a02fc1148055072500ce0048c6112b21264634848d111200cc60b81c11e560d041d48bd11e56200c0d782ee806712642468c6509b602144ac8009111231a463081e5091e00e462f839b05ea1b3c36d833102160f8c6338f17068200cc1dc8c4c806700e4247839b05ea1b643488225034100262828033182e079462f85fb0066305c4c5829918d62f4463780b1001220ec1a04033816208fa000c843000237b46304001908600040e08bd080030f6c636848705b630ec26c8193108600cc0448bfd1e5631bc0d78c2d095201441d7824307be0f641bf8c4d03aa14bc12486871d8a1954061800100e102261ed803318da121c16d8c3b0326210c42482e118de068c0d78013185a01440448c4d017e0f7c1bf81d50c861b3c1ee43df8066121c34a8ddd0dae0f7639d82f109f63c0a121c4870b62125c22d86948113006c04490050b1a090c2d142e187b630ec6368843077e1b3c1ee8c4d05c206bc61643dd845212aa1edc843038631aa1ecc84309e6090c0d785b118590b866ee84a90b620b841218e0518cd0ed61da8998876718941d98360878731ec1e0ccad03d6309201fc03f009204d20fcc5130152374474581f8877314f400d856e8013046c1d28008876b1b6432d8914873f163c42641b383661aa40fc439d830e0c143db8884872f0c1c43f4385819e0dee1b585ff1c690de62b5901313cd0db613688151a290d7e3df8328845b08bc11689e6854b0d8c15240b3982e02cc630434f88561e8470786a0812b0bdc04a9055098a0ee21a1d00b01de184a029c23d0422014a180c5dd05361cc206ac0d50e69096e11b823913cd02c66f6904f10c601dc067834706020da43e7904f0a0a3da43e684df063202c412d8473029a0a6419087a9050e15b43bf425b93ee096c2f685f501390c061908299060229ec0d28f690a0a413c4318077019e0d1c27883690f9e05cc0b787851c5e1b1c72682d31a06341421985fb078619a4418890118b214c43188406819f0d1c4ac834300ee14b4067857d106e140c2708fc50a5a16743e7858502e602f21a3c505068e17fc70c43479c6a38641438342868b01f471f434390de1412013c185004d059e3138c3680a70d0c1908323063236545f880531bda34a2029c34102363634029819f0dee1f5432a81ff0c8a059c4b98d8e86873a4c637434181422ff20ccd01d03310cf62ab89e68107166c2748082861b00cc01c8bcc860f0c1c186892a865f0c8c53d431f883625f2101c13d03a6080a0a1c1430b1a0cbc18f892c865f050c1ea89d48287050c81c832f0516277a197c1432072277c33889df0c7e061c4e5831580fa134c0888e3f1c8a206a0a1c9dd13be276c0c5831513c20a1c4668e3513560abc0a1406985160d9c03e82e70e2e134c41b8e5d1cce01a41944143858a1e744e3814313b10c7e4ef89cb050a061c03e8e1313ae0f1c4ea419b8c5a0c7c3b2819b0b321dd430b851e863f18b43a587730a410c561438e351356) (q (ReplayFast.packedGroup 6 0x134c0e581c9068a005424984cd1c2a3a243c28047030e393431d86791c7234fc1fe804302aa0dfa0c1c1c90bb105a6080829480073cc4001413f8142095a07dc275105503a60f486128177005430080e90a2e0d9a03cc0d700f2079443a807901ae259c0c181d703ca03ec07780bb01b63eba05dc1bd050e09441a0896701761aac09f83cd156609bc54440bb8152199409080ba827f1fac289863f095a069417190ef02da0b641dc84cf1a0503ee07789670c7e06f44f48a8d01b60a1c1a0826f156a094428980a901f612b471881a505c605b416c81d315a60b147678b4481f72a3407789e912ce036c143834104de2ad412880a9059a15fc59a80fb0d5605a409e813f15a62cf4100841709a61e4c7b78f0d1d021e9421d41e581ae07941338aee83cb07c40f2807901de259c133876b14dd07960de81d7055e01e40f282c504823f6c1338af4848327bc1208e2883cb03bc0f281f184ce27320f2c1e504fa207a0f2c96703ca06f431a82af027a390404b41e594ca2a9406d826f050e0d020ebc251119e035c48881bd114a025a06bc0d700f2259c0de81d70f6a06040f8862d03ca27341b189e3012e07ee2888e9c83cb06f403c896701ae075c0f881e50f6907c64f780db1521075e03c80ef01ae259c143834103ae2a441378ab90afe0b9c57a41e5853209420ebc07901de035c0de84f90a0a028460640d7850e025c03c80ef037a028406b87b509f60ba460640d792ce062c04b8e4d055e0b140eb817b014203bc12880a90172197432f8e1b0d3e38c40e884fb1d1e07c40008a650432084411880d717f5075e46789c903023a3c128407980f207940fd807903ca422414481870c7e075c4f741e580f2233c4f48185037a18d41288513015205d404b407983ca0a240c381bd0ce201e41868315067206b4088836a8673132c2bd86a2862b1dbc19c430da1120abc5a28917048239b203cc251211234d40508403051200bc33881e5055e01e406c81570cf6142418687bb0bfa10c42d48ed903190c3648b817d1d3d07968448289030e18fc0f281d783ae094214ccea5012d075e0de84f91a6a100c33882af0a261d6c18a832d0e9216d43aa84750a92075c2d68f0b039615e409a87850ae22014388897f15d907960de82510a26079487a891083cb0bbc0dec1e5037a0a6469a80a108060a2c4f58a8f057a244c0be82511d3e197c33b807901b2055a14cca8f037a07944c78299061a09bc55b857f05ce2bc214cc28703c906f61c48b4903ca06f41338af0837b0a644c78b3701f627ac489817d04a206f409e813f15aa2cfc3d282c521150a6614c89ea83cb27ac0f28b470b9e244c0be838904a23a7c32f8755151e386420186c507050e264f5891301c22d020f2cb49168e27ac14c89eb151e0af44c780ef0fd2079214cca8f057a244c0be8259058a094414c8ad486f3107c3c043378c5e107c540430d81de1fa41a0426789a60a1c411423f89523b02069c23f0b3a141414388a101a508fe11f8e7481a709e4142836b031606fc167814d09c6034c1ca80ef04421ae211fc0b10b3908762e7837883071e3c0c1883c841b18dc35d90e083f734d40c48637051242243dd802f014226ec2fe8fa5041a03aa0f2c275047d025e589809716220c3448680a10cd600040e882511c623a2c86e4097861a2b7c0fd84d301420a1c681802f03ca087404b841083f70c34133866b03f5099e133863902862b7c1b181891a7e2434584879d080602ac587813f0d660abc12c426782860c34362850504ce15ac3e082851b2d0c36589830d121a094419b825902860b146248ad0866f0944289890d01522c5c7678142861b0cdc58a8389155e0c3453c438995be134c6814337856609d453c4097828607ec41c80ef11b5023e047809706c10c1625b8c7e85bb3cf471f881c85072a9c6cb40478926011c16e84d31ebe17b4430425387ea0ec210ac18d1b95038621180e0832f0f5457a409389d6024a080c85713fe0f144fa40998b8a17243064079826a3aec71a8187060a386432082e9005e04d40e58099058a17641b382830cc600543db80790266040438084390b9a0cdc2008f6f032d02662ec8367026a0a0c33180150f6e01e4157813302021c041298099066e0d541c48215087217f475d81ff0ece16a21d4cf8f18510e9e75d81c11a9a36b46588f8513ce36a40e38d9687471f6c3ec40c1818232b21cdc5ad0c1d08fe27a8340844710ac707421d8c7e061c18a421b83922a7a0ffc1ff043608cc10e40559026183a01fc22313d900be017803f00aa203c0e0878480ab28e4017c0ef1c6a0ba4050818b0c8211540e081c3005e08fc02a85ad032e0b141cd87611152064440441978b5a1e446db812515e501560cb85fd1c7241ac25086b10b5d00ce0198054812b0b1c71a402f9bda0d8c0e181c10316190422a8e3501420ba40cf8329074616b41d3802f012a0fbc3b3839a874f070405088030565082e1058142874721f482e4095812a00a21cdc80312cd0e4e5fb823518510a6605482991d3d065671f8785032900be0fe87ff1ff224bc017438587aa094203ac01500e90dfe6118ca903ce31121b6cedb1ced04ae095826886cb127c456435f8d8e2d0c0d64207985e081c6274339820616e2198c47f0b01088e11682228657023c0ed42018042080218fc16b0a81) (ReplayFast.packedGroup 6 0x71602785fd211207920b5ce4d1c6205ac757404f8ac615940e286250bfa013c14386ca838b178c3f985fd1c6a422431b85dd0afa01e40e282bd05210f6631a83ae852322641e283d3126105c60b5817102e604cc1488e3e86db04141b6402581a600921eac48b0f8d0de631783788777006c4ab43b981a62cb202dc09100b50ece1d38bf4876302c444943ab90b207fa1bdc0cb0f550d0e08a83428353120c0d440b3856e02ca03fc03d00fd005e00b8eac868f2d341d5827a864b201c13588208623034c1bd42e995820002116c8ef094e1fe2058c0b100e105363b3809681a30d1c03840b181a60ba204ec673026501c628280b101a60dac41b80d1014201c403bc1550c1d01c6068836b00ee3f1405880d31ed220dc04e87e7091a0534038836902aa08b42038cab07fe31a411a8f89181108b60698703064a14a43b8817102e6063411683b282ab27ec40040d181a602c4038836b00ee3f1441b8369091a27e40b98e2f014203440e1815507fd034630784051956165463440b186d61264346800301a614145ab8959029a140405085fb1142219405880d11ffe0c44795846500f10ebe3b4816121b50e96077876a8733080419443958ff622fa01cc039184d0e360c3828500fa384a032caad00ca0ca21c4c21f19ad005600a8532802f005400b40f5802a03d21c1c0150825051600a814486ff00544484365802a13021a2c015140d0cf600a87368057005401540af802a02ba19cc0150d7d0c9600a86bc861b00543584307802a1a9a180c0150a31043600a810c85ff005433742fd82362f32141c2831a51082627d809682f705ec48240cf841238d471c8e1881771fdc05d80ce85cf0e3475442e181422f4a13dc3a9196109060718af483cb03bc0f24203883a094202bc05704822c120bdc0030fbd015e02b897505c2273c0bd82e7037a38d415782c515c629cc56690650cea386c3608907144e02a4101405784f60b8431e82e7037a34d40c482012112015c0508241160a10c42fe84ff114509064e7890702fa090451342e195fa06f417e8afd04f60b9c0de8057078a2be202bc63f00ad09ee4e78b0305ce06f417083011c6a0abc8018975120e05f453982711556289c05482ff04f62b3457180b30cea419217fcb0314e606f44e780e3160a403c57142e1960606f417f89cf16060b9c0de8e3515c629cc2138555014231bc71c82e086032c0c0de82ff87a22bf217ec3d312e90b9e16789cf14e60af417342f59d6e15ac1cc81e285cf29cc0de80e30c260a1407742998006073a14ac1eb19150a260508c7a83bb061c0ee4281852e042213ec01b0ad5099675b830084833a7c32f8677037a0b0c214815701c629ca0d9c2cd036508b60d7826284370f4412841ab88d606ac2b842178b66396a107c3a107c1014e029834084030a2c10784d30401083e10083650b59080610085ad15f6127c17f81348403125417e8135064a0a020f8c19117e60e945f441e9832233ea00fc947003d07961cb861283c303bc1a080bd817a214a0ebc1e11251074e28885131475060e309811b04ad05a6446857f00063c2a0b3c035195903ee0b38c1081bf012c6ef408381063b72067c50b1a4d02ee118821919bd027e06f833c810704a401e812d002a1ebc1ab802a80ab015471a8083013e033c7688fab009637b43e180ba819f020c04f8ded00aa38d4041873512bd020e02a8e35030e182c041807d1c261e147048a9311a2112c0b48dc3057a38143b6409f81de027a05dcdc312bd027e04190b3115208b402a8e3512bd020e2ec860a80e3033c1b540558b5a013e14384d30c15010e3b380788007010c00186410105000e0c18043002a01c402784930005011e23785390a7a3f7a021c01500e2013c0e4849300860b147268e3502d605bc1b490931c9614f4276888a808701c4027809f0bfa38641b480432052023c0ed4043813e17f470c81c9008601c40e180470176072c05080551085027e0e48071009e005471a836b1d6e027a02ac7b914be22ec05480550c6a052486e405580aa03ec4998c4912d1060e0388043041102ee0e4849300e206e400a8ef31d6e099204fc0710086124c209853b07760822041c0710926159c207836310f901c603881c30396134c02381c9092602ec04f880d010601e470c8e35210e17f41dc856f0a760e443d340bb808603ba04fc1c9017502661b78121108501c6038844d0107134c1b5407180e2028404184d306cd020e26580470b42010c00a82b314c2026464383550105026602180ef0bfa298415984d3008e072421c80990c920d543ff830712dd01c603881c91c6901c626581c3008e166c2d081c9013e1c4c2ad889f00e1027e2698043013e086c20b409f808624cc4cd809f0996070c24988c30306267c2b186010cf201e407780bd12b6213c10782170c25060e7438948804f144c0548026817b40ac06e80df137902ee12680848087070c0e488f9008602f40c180bb0961060e02180bd03061ab42df8648830702f4021801505ea393c1b540bd8396010c0dc840f20021a5c265859b0b4207243c28e3f002a124c0c3860b018e0b1c2e388c10555010e19080430306072426981cb1c2a3a240c38345099a011c00a84931ca213b450380bd03a6386415341d39c72194421c40bd990e38e405e845105b1010e269856b0306)))) (q (q (ReplayFast.packedGroup 6 0x3f444340ff819e00dc0e58d60819f019c0de84fb025a0d0401b806700da00d47ac822503ce07ac068831d036e04dc06780ff1abe35ac07e8d80819f04dc6a78d5501fa354201bc06d006a04b41a0803700ce07040688d27090e0bcc36786d10c8a191c03e81b70396342469284a9193a16340a3831d1a4238041d680ce826f30b407f8c6280cf01b4033812d80fa03ba091c14505590476507894904de2852089c3410b2a279a086c84304622d32081cf4b0f5103d610481bc81e303d44bc80f1160228ac1428e35055e19040588a75020622cc2b5802f014209ec140818c8207242c05480f1160203d44bc89d302fa34d420180b90cbe19dc120815681eb03d4136811501e22c0453a881104ea05a458340f582060a1c07a41038a0a1e440508c6c81eb065c58340f1889a0daa074c0a10bde17f400b80c104ca17e4276876281830d54821843106d102fe4d183d716c902be0868262815b087c329409d868a0cf42378198812300b409a408d80320084048811302f1019e0d1803480bf108402f4065852a306a031c06300ce07343e2405b81d20474389404998c200045608c6d03a231ac02b851d009206942ad84f90f620b144e9890b145605f405681f68093015c5608c6d182e063c42d8c6b09020bac16d8c2d095201247fc8c6505e208fc7aa84d70ab613e436786870a9631bc1b582ed15cd01266358c2d00ae2b046368c171e82318c27d80fe806b00d4024808500b60284174405b98c2057c42240498382021201acebb0109002e046800b006a3d0c04180d11f0a399c6588115018206fc61380311e9a0c646494035837e07247c2800b01060344645808d089a04540b3803503fa16444cc8f9d041d00d604180d1025a3e1400583291fca0d8c6458c870312016c1458e390ad60fa4494879d062e3c5c6518df102b21a5c10f8c5a8017020c7c280d10016072401a81fd00923f941458c871c7207ac4944049825a062402484a10be62a4c145856d02e60fa40788064806b03440e48167025a0ca46438451089a04542c8803507c21c24383873f0eb213f436e403582ce16442a48c8711460e842369009037e3f9413f860f1c0a225a005cf4301060c6401a82011cce3e147308ded08c2002c64a8c1d0b22037c307822718a5002e6f6818900160ea422388d0801737b42c8800b09a2037c3078c57044e3082046c0831f0a04b406888691cce2f8c5f0831906422f5c5ef800b09a22f6a041c285005b0d9c0418fd901b206243c281371c7e0654081802d028602740578f1d017e18f469a837b080629b45548ae7120605f44cb8ac9000620bc8718361055202340e1818c817f29b4261805715522b9c572883f058209c43c8819a815f027401681430106065471f8189026e0d9c7ec809713ca18f41bd85af1c8a103402b8ae7120629b4316817d02a62b2427682ac813b00b40c480830f0a031c0ca8e3f1fb21e747278b391b7a2a4c7ca80bf019a027405740cd802e16b205fc0af002e0df2057c8a3012d00b60c480830f0a031c7ec80cd040200b43ce80171b7a3e544518078805b06240418fd9019a18f405f82010f0a031c0588dbd0d4a2a4c01680f515fe015c057879119262f843a08cac81eb033431e80f508de118c001801481eb062404180cd1a6a10e47ec863d017e0d9c65f87970671033659c818901061e1406381951c7e3f6406686390f3a393c6de86a51526004407a83b106fa027207ac8810fea0cfa066ce1908a206240418785018e02c40ca836700ae00bc71a82af1c7202841d883550f5a02bc05882150c1e225411d40af89f631b204ec1cf073e1b1a041c0f50d163e1409680b1010634d4727836706ae02bc59c856b190e0e2c04b40838162062401e80f50d16198c09681cb03823e1459c83bd019a0d9c041809d06ae3fe47f281670b2e042c722801706fe10e2085ce390c3a183a04ec5ad06ae0ec2041c0f50d1607040c4812d024602741b3835b077a033459c80b11f0a025c041810b0576181440a8a6c821710e401080170bfa0bd43b140f5825a05c2041c68b01060d9c30d80af08a20ff2041c68b06ba062433181c103961e741b38083015e10043108e450a0a15ac25281b706c902fe16e84b5097616ba03ac4cb0af616ba02fc41d012d016e0c4876f00e9013e00780191da20624183404d802e03d2022c347098d00a600b802901a617a435d8fba8053005c058820c802f000c02285650052340c00b8287021624f200bc287009a011400b8e19026a219420b404d81de013431086a2809b00a402280ef05160a6400b8d3500e21dbc31b86070036395c3e240298aca376c00b807900260134024804f0afa00a2027c637037e16ba022c04f038e0112027c003038e3ce42b185650d9615fc00b80b114d60c344328e4500f218dc027807d01de0b1416887ef09de016c4038464809f219400b807906d634d40778f7900533dbc23240178ac600a40278017050e34da027c02909ce01142fe80a1077101160018d368053178c32486370d8615940e285dd0af6017c2fc81c50bc61fcc32486370bba15f40f2804f0bfa0a646f68045065202fc3698369086200a205fc9290fba02fa0f2c5650bc618dc2ee830d0afa1b0c0e2804f0bfa3aec2fc807d03ca3aec05f8369014224a4218845305ee0cea0f2c363086a02fc05083351251) (ReplayFast.packedGroup 6 0x11601284f9008a06140248e691c524354394801f0e462a6c15c850f0a1a11fc34f86f314160de419b8dcf0696029400282df00be07b421785511eb1017e0c981d90d361a6436b872f0a9a0bca024c5cf10d9011601282ef1195010601282af00820114177804911f621b47364049809223b4162804911d201140208025149a07d2027c60f07a223c2024c02500820abc022805f1cd901160208025008a2842009c0ef0025011647b80a902fe038474f8aa10cba0b140598a68808326fc465804513860b144db80411d1e269a022c2af004a173c465886d1c5101060128185119500ce1e88096804b2a640128a9d09f218b447a89bd02fa3a845074025941e23d4012826d137a05f454c8e9f1d1e1974533878b1c36170c0b540258066009454c88f5050a0a1c4ad860f141e06043188ea080672a6427d8a7c804b00cc01288f5141e02a4020895b03022a6405c865d1c363e14021ce3103a20002020c9bd153223d45078513015231247678a6705ca2a72019c03514e100b67688edc804b0d0404281350236256a010cf2b0531006601a8084802b184447440138fd20874550400f850e00bc005c641050e062c70c8e350b1a002405085bb02d201d400580130b5e39140e785ad020614dc3e2881b06be003c00c815d01de378c04d832915fe1e444018049184e02ec13b4013850e38640b48e350b7605ec0048a6100063c2c2bc8013197e38140ff87a7024a01e2009ce19050e190400184d306ce002c267801514c205ec0218009009e10e44558796801738640048287031619040e585ad0b5e14dc85081691c6a16ec0bd80d7004a0d8c0098f6f0015004e00980211ef20bfc0168132804b035c70c8009050e16b432085af0a6e428469b818b02d238d42dd817b064a01a4077824f0f4e0e44442826b0f59002e2d683bd200a093c1c888948013386400480d10621002670c80250142114c02280090bfa01dc046800b004731b46588c271096322a005c009011a38642fe8045004a028421885cf01de020c0038363067607240058cad1962008c6454009808a0094050803300820304733800315fe00240778fa9022a002c09f81b5184e31f461b8143057a195a004c0411c32009405080c100060f0c7338639086201840228009184e31f46518c8b04560b9a060c025014201043b1887b000e076a01cc039034e34e2022c0451c3203d401280a10862114c31c85eb0bfa01dc04688a31f2a12f422480c1020e0ac413d83a1098d03060778024811b00940778e19004a3aec229804b000e0b3c183407781de06fc0e08a96808b386401284310c720114030c4bd1e2e16f43014045805203d401280a100821d8c02280071d6e077a022ce19004a02843b1845310f6228c19588d0808306fc01740339c320094050843108a6039c26281370ec6031c0418e46804b3864019822900ee0104019834100c2386401281cb14c2011405886390ece07c424480a10ffe04841594077806601840208e19004a072c5308045016210c422986390c4218940a587670626219c34484c51eee1ffc07e4061806600940e5804500c1010601281cb008a00cc020806192ce02844014041804a298402080030ecd01060128a61008a1fa410580b1008213ec0924041802e3ca2019c1c9004b01140128397008a38640588025006602841b384530c7201dc0308efb00821ffc07481d501820d5c1f882cf0bd1010670c843105f2010417d846300260e1c6034061802e145401280a101ae38642298639086213fc00b806080ef00940228097056601dc00b851507922b8203bc045004a4122019c045004a0e5c06680330c1e0d0470c8e35005e02842fe821117ed00ce0228025072e38641148112804b009471a80251c3217f4066836308a618e401782c5014201dc37181fe804b19ac0198045004a02c409b80a1016224a43ff81670fd213ec0df8c27191608dc3a1402580660a1c1b180451c3210c422982af0bfa028407680c1054a2544349833b098a02340bc810f03820092076c0b103fa1ffc0b3859101fd00ce167866b06320d8c70c8ded1d760114058843108a618e405081b51b7600cc076861317ee049e0f58c0c81db02c43f4813f09f6205c08d8ca304a6324a030c9e7071e301a022c06100fa01843cc8e1906ce01840e581c104b201142fb85fd08a618e40768133019a041420688271eb607fc03b40ed9c3209642fe80611d7610c431c804507021d9c0e5845315b2049c050809706ce072c0e08ebb0bee17f40a6883508d211bc13f858a80c3051412c4045808a07040df8134808b03b470c80c10c4a09642fe80b108a602840a281cb00c221e476b8147056205340228096829b02c43ff81fd1fca21cc0b341479c3209642fe843108a605dc0938733076205320a2c2cf026904de70c80e9018217a415240ed9d7603b2096c08301dd03fe7e3860e81fb03bc159866d0386090a067c42b00cf088c3a887771cdd00de0e08037006a019c050839280cf070401b8147073500de01a8037064608442ca859703d23d646d54037806a08441cd403580ce01b401a80370d5e1b44323812d0682070406880cf0396364c07e81a1017608f41d981b70036355c238858d0ad503f601b806700da3d6401a40cf819e03f40e58c6a81fb033c0368035006e019c09681eb038203fc0e58f590512)) (q (ReplayFast.packedGroup 6 0x199c5ad4077858a00a203ac27902b5019e16783a5002501960058298807f00fc009406381620192010c00b0041013e0048ef88097080c736404786d6003c484800901e21e4402b89d1009e2b92015ca5b140a2b7462489248017011c0048505011a15240da81af008e002c03b807900c604b2005c0470316019c0db81b5035e02840058099037201d40128083062a1e14098804b0055019e0db80a1035e019c0468549036a011c0dc88510b2616b404c809112ed02360d780a1011a02c413d8089008d02360da81af008e00240508077001e38d415780130ad60852044c009001e15aa031c0470c82062c71a829f063e206c7908fab05560d8c0314083835e011c05088a701323f640124075835e02840db85d900e901de0238e35052e1ec203ac213004901960328c7080d738240774047808e01d403587b1052e085c7a582d106b60d6414e8261115d01ae0d7804706d60c641b4830f00160c6c18e84bf00d601c4050806710a209b404c8597004a01dc33881ac80ef09b403882a71fca0ec40858c8680eb011c03880a1035e06d47a581b70ab6095c7048082808f01c4050800b06d20d340da81b9036e06bc03a808d008e0b44169829f063e0b1414b84b91036004c6fb8077075638247d581df05561184130809d081210dc0444077814201c41b4834d001606d40dc81b7035e01d4046804705a20b4c18f829f10360b1403b8d370ad501de1b086c31eba111a023c00b036a01dc0238361011e05cc0b78447215a393416c84610c7e3eda023c00b011a01dc02380a1035e06d42ad81b7027e187c18082d9093e061c0128119002603bc3ff876b028501de05081af036a156c2e88013045e08cc60c407586de0a8c000885100ee095403a827a811b002c814832b06c1021e0f3875d010b079c10c82311995020e090802480f307fc009406980be0b5c16a80d50025002e03481af00f20da4004800b0ad501e60d78069016206dc27680a100ce0d3403b8353054501de00180b106de214425382550dca191432d873b1eae2d347338aff0192004c26482751ec501a60d780a1016213b40dc885100d2019c136827b0ec60b4c0db836f002603ac065825f0356139428d80a3069a0a8c12a807598620cc2034c1b9036e02c4276885100ce09b41b782130b5a04d40028dc880cf06d44214037839600da030c2d1010d017e39a8012804b0acc002c005004a266c03089a3037a106449a8fef00520abc002801d00c2268c162896b027a017c3594061803a0014012899b030a0cdc02fc0a91295009600280091346003c4d0862b126a06f42a887e90ba9001600284fb0142009403880bd01de3032027c62d08560b0c0334025800a013c00e8009001e24dc4c980250586088c3bb8eff20262642027c4fb0c620074002804f126642644a4404f801218c400e804f127242644a7404f92ce0024282858d014215442b58cb080930afc0094025934a00244ce400589f6007401284211fb639b415e8004804b00740b18926803b007400488c9116a0acc00788c700261ed4807401d916a231446182b30df2144c45b40158026002400782850ad603bc00a801d12ce38f4257401d802a0a14077800f001215ac0be801301b6279c2aa85531f5a22cc31883630f8207ec5984015850a03bc00780090ad603fc4f388b306c609e40098009001e15ac07780ff13ce00540be87c1003a2d2c5b28b33158e109c0558151059603e47558b5d0376197432f813d0dea19dc56e83c906a240445aa8303055e0c2a00ec0d3043a06f405084f71819005661f89668027004c0de8013004a01241b18a850a2200540558009163a003c307801d0c5638344dd4049802629ba00ec01d00270094007860f002a0024009863100920d8c02789c315062a1c0be81fa809f004c02784f7004a003c80980090a0a15ac0508cb0809f00940248363002600540a183cf14ed0126012800f0c1e004c3188015001226e40be8a09112a3a82009c025009202840078009002615ac307815503960f1c70a8a9480930094004800f050a004a022c0a118f90076012800915210056012800f0c1e005447b8025001223ec469851309f23f043a480451195005630782af002a0b344694015804a38d447b800911f618b413c88d311ce144c3ad80150aea1d3400e81b10b6a23ca022c7550f3623c2020ce450006438a019c3c503790096020860f004a00cc1e881bc808300cc020802921122a844ae89bf05860d0a019c041009200a4307804509f600cc0124049a04a0116024886d008200a43e880410092100c02280250052183c1e8807114d623c4225877b0489011602080450052183c01283d114dd011602280f0809300940248e69030a2a6c0278a0a8093011402080490049013e0128045000a0104024c8fb0052013a002c635030a39a486a87290f021c9439087230e5a2a6c30b86150a22143c28690db0d821c3c34f86f302c2059405280a7000a0d241a582df090201a403083eb0666202c37886ef00921a14102814100be14d2030c2df00c20ccc40586db0dde1b3c342837505e501a60c7819303d901861bb86cf05e60dcc1b8864c80bf120416f805f0d22012436681ed03260a34006806106661bb436d87450d9e0f541df80c480c30fac1bb875707a9017e378875f06660f541f540498d3a1a440ec86cd03d9) (q (ReplayFast.packedGroup 6 0x9c05b865f0d3e00dc5b082c301420c8c18e832702722c8c61b8c27195a00e46458c9303de10ac03e889b0cb207cc41480b4806f0da403680b70cca1d44013801b06d602841a681c1001601c4191831d064e04e42918c37184e2c8401c8c9300b20c240d481c718d9009e036801b06d605f405b80e10a121c9c013844f083a00141eb8b4a804f0dac03e836b003601c42698d030b1a07041338015000a009c7bb8dfd009a409c030402780da02dc32e8e1b01c20c8c18e8027079a2d4a013c1c100da002c1258e311f86009c0e8841d045a131a019c135007d006e00d836b00e218ec3368033038200dc301805b1f0a211c3b1405b8382071c02f403780e219b4167803700260b3c16881c10c763e1401e818d05023b640418fa08067006c038866d06d605f401982af059e004c41b8015000e045406d8e9f0cbe19dc0a781570806394c7de885f01de044c56b4033803601c431d836b0016180c2df85bd0066016c2af863b0c06188c336829b0656024c03480f31f55016e1c181ce806700cc0df8651004900ce00d863b00e2180c3368033037e070c144811500160e8c7c28f97108e0c1410388488067006c0e180710c12100c31d86030bd21cac014866d06d6002c15b81bf05b205b400a884704d20244019827302aa3f0c03c401b86d6006c0df8f2b0bb20704050803f9006009200dc03f059e0dac0058003039e00d40508071007e006c2fe87e505a2016c195807d00261e1c01280db0fda08645fd405b8026002c00181cf00fa001c06d80ef169900fe050803e809b057c0e38f8500b500fe1b5803f009704540034049833a156a01fc36b0006002c01f81cf00ce001a01fc17d00da01c43b181d1002e00540fc8fee80673e147bb8e59007d001e0028025050a0b94009807d1c120a140c385d90f0a3e140108ed9152603aa002c025000a01348444005800e0e34002803313fa280c1e589f28067001c1c6804900662d941e58b5280670e34025803316a1012e1c680e10796246a024c07d050a001c2ec80211f0a00140388b5f02aa29840e181390045001e00280150a26001c0248a0112462d8c054817d0b9605d4593404981420054289807d050a1764010804912422d3c150404989f201c46db8a610386008a003c005002a001c1c684771fb604041494007871a001c0c28a9b1cd201243fe8b4a80930f2c1e88b3a800f247c1e58924800b001400580a105660a1403e802f065e0a6400380458162002c000827b01f60dbc1da84c6800f0a1471a802f001601f43d485d91e420e34320800f088a001c0ef40158092012c022801502860d8c46c8a3102fa0a3c51640498092011400a8005802602840c58641000a0a14790807d06c638d40178785055e0224441821480970054007800914b2239452d809b0c62144405589b511d628ca024c045002a003c004804914b2239452d863103020d8c5198a3b03a63a72024c115002a004c007800904a215ac077809e808b011c1c28015001203c402380150026154c058800f001209442b583c700ae250451284f9050a0e9c70a401f8236006200ac01f008a005402482c50b1a012c04a8047129e099c059404b80920254025801f055e0114493894b1d060072026c4d30ce21f7403e81030731012e04e8044803f007c022825107a6009200fc0450096422400f404b802a011402480c100ee422431a88e5136a253c128841d01ba0eba024c0450436012a022c251009a011405e808d0096096448e404580920134528807109f20112026c251002a294415782c5135e2954009842901c6155c0ab867f1dfd012e529804b0099023652a804d8436028a00ac0a5011a00540268285030e096404a81dd012e020e009800b1caa04141b6812b003604bc7bb81c10105025e00a8009011a02940268095012e237c52989af02fa004c50a83ed04a1025e10d804a812b002c2c680a6809b0024058801d1296252449380f7056e39b414384030099005600a80a5012a00744a58949129e3f6c4934095802a002c04a80470222028c5294095802a023410d809914aa237c52889af02fa13e404b8778802b029404a8285003a005449340a5818a029405c80bd070a296a062c0b90012029405e838514a5024642480191f0a024205ec58d001e0a1c05e8a5481830a1c2c68a59017b005c41b80468173045407b858d008e0a1c26980cd04ce0294059c3cd149d029604e808d0572029405985b7022a02e42c68287008e134c13388371a0629242a48a150bbe1dcc35b8013023a3b4a05cc5cf014a02e4529903b103e039205cc27901c902ce528801f0b1a011c13383cd1495029604680b3014a0d8c02b40a5801e295c31588e10302029451b82511462109427e8eab1bde176a059c08d014a16dc1c2800f008e38642018363076e0cb2052c2b5002502364d480a51442287446a8049011a2862052c0a5143e002410d8a1a814b1634052893f0016029e0888046814b003c04e8a1a8147007c52d404b94ae03dc051825913660abc025401f803e028e47183cb07ae235c46e838d003902761e98250803f02744d989b1030a09442a8841b09f2007a04ec21b1fb6295a04dc00914560d8c51d40998c6218ac52c409788520942048c1210499023e2c6804680a70844029408d8c5a13dc0674083816209ec5a68235108501e65018adb14ae) (ReplayFast.packedGroup 6 0xb1001a00ac0008009000e00447c28005005e000a002c02b000a0002004c02b002e004a000c0b100020024007802f014200b2000c02b0002002c01a8007022a00440108837004e2482005c02b00960004009801d04de00640098001003a09bc01583cd001622ec13388fc80170004005815b002a3baa00cc0011242005447f401784ea001a000c001001200ac00b800f161a00bc0508013000e09d400140158052340a000c001005600160098007022a0f5c13a81e0800300ac025802b0026001c002826f00223e1400189c108c200047d581de800b00ac003801b001600144ff89c502b622e2002c02b000e001401482671a06033455e83cd15850016015800b0026173c00a800f005e005c5868553003209d40024019806a0a6400c4017814200bc0588016802b173c0158015003e00c47f4401f8b9e00ac0188015004a00ac058801f038200cc0118021106e3fb2019c0130386009427e8fef106e00cc795826f002100ce6818ab0803f0054015800b003e073c0148fee803f00940058013039600d4137801f120201d44b1401f84ce340c55d83cd157d005600a84f90b9e00ac05880050302007c0e080231f0a1d6c70e87470242386c021401f805613e42e78005030202c400f81211c3900ae1b5800901e238642018e35055e00bc023802b002900c608a8004805b2c3400b402b80ae02c43ad84f90e92007c3aa85951dfd00a62c68032804f0f4c1ca4023901a0042001c003182d007e0018d268033000c69440178006309a008c01f068100360df800d059e00441428029009d0046009800d059e03c40018791057e34ba006c1c7014206fc142800701de000c17e8bf68007004c006802300063e1400c8021002d000e008819f03fe000c0154023801a00640cf84c3006d005e0088040801b004c00c80d3039206d400b82cf001a0b84016821f1f0a009a006c0d3002600440cf803b001a21c41448f8507810036069819f15fe00c400a80130022063c0118f8500c621ac3b182db00a20744013821f03ae243c164806f1fae144c08f811701521b640d9813b018642b4040800c804f004401381eb18b5009e0088c4e8047004c01180510142004c008802701a600640cf876309da00e44948183059100e60088237007100ee7338f3501a6004c0088019033e421c0038183023600e610f8bfa8047004401182370ad1008e0088022805b004400c82e1046e087c5f24017802600440cf8017059e08847c28214802f004411c80ac8023028400b802d002600445308019033e0b4416782d30f5215140298e090bad005e29e80112142005c551402d8022037c009819f04b61f22008c03b00223e1401c8e050d2e228a008c03b005a004c008803d0a7a00e47f182d5050e3adc2b58b29077500f612d90b2807700b4069819f0026004401d803d047200e434b8f850ba100f601d802d039206d400980d30022067c14482791f0a1a5c03187630ba221ac2768591095224ec477403b805a06d400980d3007608dc0508126807700b406980110032067c17086130142046c03183e710d500e613c802d805a00440cf803b0d2e004c0588039014201542e8825d0ab500ee016801900d500e63f887891b3500b6008819f00be00640cf806480230b3c0168ddf002200e414b89f103c500e601c80a1000600640cf80448073067c00c80378016073a019c4d3008d00b61678019033e019405082cf006600b40c88f58805b006409a802d0b4a0092016cbd50033071c00c4027833e009a00cc02d00fa004c016806d003200dc0ce8deb005a01b400c8013006e067411582190ce6313a01bc02d00fa00e401b8013005a01b400c81b7000e09d41378673102a022401d88bb0036271201dc03d1f5602ba01cc02d00da00640098211006e03440cf807b0072375c13e8085017500e6016806d0032004c1698231043203440cf810d05022fea01bc02d00fa03bc050802d002601b400c8231043203440cf810d17f60a5c31f8108805b00b47c281c70162004c0cf803b1bfa022c01b839d010e02ea01bc013033e08441a0823d050500b60e3860b007e00dc0cf802d0252072c02e81c70162012402382490f2a00e2024c037007a071c6ef80130083067c075403f806e06dc02e81c700820b8c01681cb019a16b434b9089058e00f4039807f024641ac2234037838e067c0588013009200dc04780b10026067c01f839d017604340ee82e50f2100fe058819f011e004c58f8037021a00e6169828103be076c18f90931eb900de009803384220d0411e8c6e8057067c38d88868047008c3094027804e08dc2b940278712184a011c2251aa5006e01181c300460dac0508037004e006c0be801501523a7c28981bf0cba3b3c00280331c36045406c80211f2e38c401c883702aa0744412802a80470dac0508037004e006c005807102fa008c0e782cf0ec6074431980148047134c0018a6100e200540548e9f0392052401187e1027100e600d8071048e10dc1ec8139195100de050802700360dac038803701c22cac210803908762f7201cc0e1165600e401f800507ae326435a8021106d00fe0708287050a02fa01cc00502420f5c636828716c900de013801b001601c45b0813916460b0c5f08c371d46088c1a7842b00a21ddc23a8f0f059e31b2013c01b06d6002c038806d0382))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21314 : (runProg 6 (evenMask 217) (s21314,get4 s21314 0) p21314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h22 h36 h44 h78 h84 h86 h88 h90 h96 h102 h104 h106
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s21314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4186 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1239,(R Z5189 u78 78),Z1239,Z1239⟩,⟨Z2347,(R Z6891 u6 6),Z2347,Z2347⟩,Z3224⟩,⟨⟨Z194,Z4648,Z194,Z194⟩,⟨(R u84 Z1429 84),(R (R Z5557 u90 90) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2544 49),(R Z6992 u6 6),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3462⟩,⟨⟨(R u79 Z539 79),(R Z4836 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5785 u36 36),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7159,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3703⟩,⟨⟨(R u15 Z763 15),(R Z5024 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2130 u106 106),(R Z6059 u6 6),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),Z7634,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4396 u90 90) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1294,(R Z5453 u87 87),Z1294,Z1294⟩,⟨Z2363,(R Z6911 u6 6),Z2363,Z2363⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R Z4700 u120 120),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1492,(R (R Z5585 u90 90) u120 120),Z1492,Z1492⟩,⟨(R u113 Z2576 113),(R Z7023 u6 6),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3533⟩,⟨⟨(R u44 Z585 44),(R Z4899 u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u104 Z1856 104),(R Z5810 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2881 u24 24),Z7229,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3758⟩,⟨⟨(R Z888 u20 20),(R Z5054 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u44 Z2150 44),Z6159,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3108,Z7757,Z3108,Z3108⟩,(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4478 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1311,(R (R Z5490 u87 87) u106 106),Z1311,Z1311⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6937 u6 6),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u1 Z415 1),(R Z4745 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1519,Z5648,Z1519,Z1519⟩,⟨Z2645,Z7050,Z2645,Z2645⟩,Z3589⟩,⟨⟨(R u15 Z630 15),(R (R Z4956 u36 36) u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1929,(R (R Z5847 u106 106) u120 120),Z1929,Z1929⟩,⟨(R u113 Z2953 113),Z7280,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3799⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5113 u78 78) u90 90),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z2240 u108 108),Z6619,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3153 127),(R Z4088 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4588 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1387,(R Z5519 u90 90),Z1387,Z1387⟩,⟨(R u113 Z2526 113),(R Z6972 u6 6),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3394⟩,⟨⟨Z476,(R (R (R Z4810 u72 72) u87 87) u120 120),Z476,Z476⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5755 u36 36) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),Z7106,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3647⟩,⟨⟨(R u15 Z732 15),(R Z4982 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2029,(R Z5870 u120 120),Z2029,Z2029⟩,⟨Z2991,Z7431,Z2991,Z2991⟩,Z3854⟩,⟨⟨(R Z1074 u86 86),(R (R Z5164 u78 78) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z6729 u6 6),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,Z3208,(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4334 u87 87) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1260,(R (R (R Z5421 u36 36) u87 87) u90 90),Z1260,Z1260⟩,⟨Z2351,(R Z6897 u6 6),Z2351,Z2351⟩,Z3228⟩,⟨⟨(R u65 Z225 65),(R (R Z4662 u106 106) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1439 96),(R (R Z5566 u90 90) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2548 49),(R Z6998 u6 6),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3467⟩,⟨⟨(R u79 Z550 79),(R (R Z4866 u36 36) u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1788 u36 36),(R (R Z5789 u102 102) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7176,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,Z3729⟩,⟨⟨(R u79 Z791 79),(R Z5028 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2135,(R Z6071 u6 6),Z2135,Z2135⟩,⟨(R u127 Z3063 127),Z7650,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4408 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1298,(R (R Z5471 u36 36) u87 87),Z1298,Z1298⟩,⟨Z2367,(R Z6916 u6 6),Z2367,Z2367⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u15 Z308 15),Z4716,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1496 u95 95),(R (R Z5608 u36 36) u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2598 49),(R Z7032 u6 6),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3540⟩,⟨⟨Z602,(R (R Z4907 u78 78) u90 90),Z602,Z602⟩,⟨(R Z1868 u108 108),(R (R Z5814 u102 102) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7237,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3762⟩,⟨⟨(R Z941 u20 20),(R (R Z5090 u78 78) u87 87),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2154,Z6311,Z2154,Z2154⟩,⟨Z3119,Z7766,Z3119,Z3119⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4488 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1355,(R Z5495 u87 87),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6944 u6 6),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3321⟩,⟨⟨(R u65 Z437 65),(R Z4750 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5663 u36 36) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7067,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3596⟩,⟨⟨(R u79 Z658 79),(R Z4962 u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1948 u6 6) u40 40),(R (R Z5851 u106 106) u120 120),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨Z2965,Z7290,Z2965,Z2965⟩,Z3827⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5131 u78 78) u106 106),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u44 Z2246 44),Z6703,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3164 127),Z4100⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4604 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1392 u95 95),(R (R Z5529 u90 90) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2530 113),(R Z6978 u6 6),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3410⟩,⟨⟨Z484,(R (R Z4814 u72 72) u90 90),Z484,Z484⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5761 u36 36) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z7115,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3663⟩,⟨⟨(R u15 Z741 15),Z4998,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),Z5959,(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z3013 u90 90),Z7567,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3866⟩,⟨⟨(R u22 Z1085 22),(R (R Z5174 u78 78) u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2304,Z6738,Z2304,Z2304⟩,Z3212,(R Z4158 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4344 u87 87) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1285 u90 90),(R (R (R Z5428 u87 87) u90 90) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2355,(R Z6901 u6 6),Z2355,Z2355⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z233 65),(R Z4672 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1469,(R (R Z5571 u90 90) u106 106),Z1469,Z1469⟩,⟨(R u113 Z2568 113),(R Z7006 u6 6),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3496⟩,⟨⟨(R u79 Z557 79),(R (R Z4885 u72 72) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1797,(R (R Z5798 u102 102) u106 106),Z1797,Z1797⟩,⟨(R u63 Z2814 63),Z7218,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5040 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z2140 44),(R Z6095 u6 6),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3085 44),Z7684,(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4436 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1302,(R (R (R Z5478 u87 87) u102 102) u120 120),Z1302,Z1302⟩,⟨Z2377,(R Z6922 u6 6),Z2377,Z2377⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z344 79),Z4730,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u22 Z1505 22),(R (R Z5622 u102 102) u120 120),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2621 113),(R Z7036 u6 6),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3563⟩,⟨⟨(R Z613 u108 108),(R Z4915 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1896,(R Z5822 u106 106),Z1896,Z1896⟩,⟨(R u49 Z2927 49),Z7247,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3767⟩,⟨⟨(R u84 Z999 84),(R (R (R Z5099 u78 78) u87 87) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 Z2198 44),Z6547,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3123 u108 108),Z7806,(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4510,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1364,(R (R Z5503 u87 87) u120 120),Z1364,Z1364⟩,⟨(R u104 Z2494 104),(R Z6961 u6 6),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3327⟩,⟨⟨(R u65 Z447 65),(R (R Z4764 u72 72) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z5673 u102 102) u106 106),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u84 Z2689 84),Z7081,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3633⟩,⟨⟨(R Z693 u6 6),(R Z4967 u90 90),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z2002 u40 40),(R Z5860 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2977,Z7320,Z2977,Z2977⟩,Z3831⟩,⟨⟨Z1023,(R (R Z5155 u36 36) u78 78),Z1023,Z1023⟩,⟨(R u44 Z2254 44),(R Z6719 u6 6),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3182,(R Z4110 u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4620 u102 102),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1398,(R (R Z5547 u36 36) u90 90),Z1398,Z1398⟩,⟨(R u113 Z2535 113),(R Z6982 u6 6),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3418⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R (R Z4819 u72 72) u90 90) u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1735 u36 36),(R (R (R Z5771 u36 36) u106 106) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2753,Z7122,Z2753,Z2753⟩,Z3670⟩,⟨⟨(R u79 Z747 79),(R Z5015 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2089,Z6019,Z2089,Z2089⟩,⟨(R (R Z3017 u90 90) u106 106),Z7576,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3875⟩,⟨⟨(R (R u22 (R Z1102 u6 6) 22) u24 24),(R Z5179 u78 78),(R (R u22 (R Z1102 u6 6) 22) u24 24),(R (R u22 (R Z1102 u6 6) 22) u24 24)⟩,⟨Z2327,Z6828,Z2327,Z2327⟩,Z3216,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4362 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1290,(R (R Z5445 u87 87) u102 102),Z1290,Z1290⟩,⟨Z2359,(R Z6906 u6 6),Z2359,Z2359⟩,(R u63 Z3247 63)⟩,⟨⟨Z244,Z4688,Z244,Z244⟩,⟨Z1479,(R (R Z5581 u90 90) u120 120),Z1479,Z1479⟩,⟨(R u113 Z2572 113),(R Z7012 u6 6),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3521⟩,⟨⟨Z579,(R Z4890 u72 72),Z579,Z579⟩,⟨(R u104 Z1845 104),(R Z5803 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2849 127),Z7225,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3742⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5045,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2145,Z6135,Z2145,Z2145⟩,⟨Z3093,Z7691,Z3093,Z3093⟩,(R (R Z4016 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4458 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1306,(R Z5486 u87 87),Z1306,Z1306⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),(R Z6933 u6 6),(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R (R Z4737 u72 72) u90 90),(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨(R u22 Z1509 22),(R Z5637 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2633 113),Z7042,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3577⟩,⟨⟨(R Z617 u108 108),(R Z4920 u78 78),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1918 u102 102),(R Z5841 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2943 113),Z7255,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3774⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5105 u36 36) u78 78) u90 90),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2235,Z6579,Z2235,Z2235⟩,(R u63 Z3137 63),Z4072⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4568 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1371,(R (R Z5507 u87 87) u120 120),Z1371,Z1371⟩,⟨(R u49 Z2511 49),(R Z6967 u6 6),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3357⟩,⟨⟨Z459,(R (R (R Z4804 u72 72) u87 87) u102 102),Z459,Z459⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5703,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2707 49),Z7098,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3641⟩,⟨⟨(R Z697 u6 6),(R Z4973 u90 90),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u104 Z2009 104),Z5865,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2986,Z7411,Z2986,Z2986⟩,Z3843⟩,⟨⟨Z1049,(R (R Z5160 u78 78) u102 102),Z1049,Z1049⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6723 u6 6),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,Z3200,Z4118⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4638 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R (R Z5552 u90 90) u102 102) u106 106),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u113 Z2540 113),(R Z6988 u6 6),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3454⟩,⟨⟨(R u15 Z518 15),(R (R Z4824 u72 72) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5776 u36 36) u120 120),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u22 Z2768 22),Z7133,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3688⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5020 u36 36),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2104,(R Z6039 u6 6),Z2104,Z2104⟩,⟨(R u127 Z3045 127),Z7587,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3879⟩,⟨⟨(R Z1153 u24 24),(R Z5185 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2342,(R Z6886 u6 6),Z2342,Z2342⟩,Z3220,(R Z4176 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4314 u87 87) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1241,(R (R Z5190 u78 78) u120 120),Z1241,Z1241⟩,⟨Z2348,(R Z6892 u6 6),Z2348,Z2348⟩,Z3225⟩,⟨⟨(R u1 Z206 1),(R Z4652 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1430,(R (R Z5558 u90 90) u102 102),Z1430,Z1430⟩,⟨(R u49 Z2545 49),(R Z6993 u6 6),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3463⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4859 u36 36) u72 72) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1765,(R (R Z5786 u36 36) u120 120),Z1765,Z1765⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7161,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z3706⟩,⟨⟨(R u15 Z765 15),(R Z5025 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2131 u106 106),(R Z6063 u6 6),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),Z7641,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4402 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1295,(R (R (R Z5466 u36 36) u87 87) u106 106),Z1295,Z1295⟩,⟨Z2364,(R Z6913 u6 6),Z2364,Z2364⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),Z4704,(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1493,(R Z5586 u90 90),Z1493,Z1493⟩,⟨(R u113 Z2577 113),(R Z7025 u6 6),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3536⟩,⟨⟨Z593,(R Z4900 u72 72),Z593,Z593⟩,⟨(R u104 Z1857 104),(R (R Z5811 u102 102) u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7234,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3759⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5055 u120 120),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u44 Z2151 44),Z6163,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3110,Z7758,Z3110,Z3110⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4480 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1341,(R (R (R Z5491 u87 87) u106 106) u120 120),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6940 u6 6),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3317⟩,⟨⟨(R u1 Z423 1),(R Z4747 u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u22 Z1520 22),Z5649,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2647,Z7051,Z2647,Z2647⟩,Z3591⟩,⟨⟨(R u15 Z634 15),(R (R Z4957 u87 87) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1930,(R Z5848 u106 106),Z1930,Z1930⟩,⟨(R u113 Z2955 113),Z7282,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3800⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),(R (R Z5114 u78 78) u90 90),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2241,Z6623,Z2241,Z2241⟩,(R u127 Z3154 127),Z4092⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4592 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1388 u95 95),(R (R Z5522 u36 36) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2527 113),(R Z6973 u6 6),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3395⟩,⟨⟨Z478,(R (R Z4811 u72 72) u87 87),Z478,Z478⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5758 u36 36) u102 102) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),Z7107,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3649⟩,⟨⟨(R u15 Z734 15),(R Z4988 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z2061 104),Z5871,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2992,Z7432,Z2992,Z2992⟩,Z3858⟩,⟨⟨(R Z1075 u87 87),(R (R Z5165 u78 78) u106 106),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2295,(R Z6730 u6 6),Z2295,Z2295⟩,Z3209,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4336 u87 87) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1273,(R (R (R Z5422 u87 87) u90 90) u102 102),Z1273,Z1273⟩,⟨Z2352,(R Z6898 u6 6),Z2352,Z2352⟩,Z3229⟩,⟨⟨(R u65 Z226 65),(R (R Z4664 u106 106) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1440 84),(R (R Z5567 u90 90) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2549 49),(R Z6999 u6 6),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3489⟩,⟨⟨(R u79 Z551 79),(R (R Z4867 u36 36) u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1789 u36 36),(R Z5792 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2806,Z7190,Z2806,Z2806⟩,Z3730⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5036 u106 106),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u44 Z2137 44),(R Z6079 u6 6),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3068,Z7651,Z3068,Z3068⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4410 u90 90) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1299,(R (R Z5472 u36 36) u87 87),Z1299,Z1299⟩,⟨Z2368,(R Z6917 u6 6),Z2368,Z2368⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z309 15),Z4720,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1497 u95 95),(R (R Z5614 u36 36) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2606 49),(R Z7033 u6 6),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3542⟩,⟨⟨Z603,(R (R Z4911 u36 36) u78 78),Z603,Z603⟩,⟨Z1873,(R (R Z5815 u102 102) u120 120),Z1873,Z1873⟩,⟨Z2912,Z7238,Z2912,Z2912⟩,Z3763⟩,⟨⟨(R u84 Z952 84),(R (R (R Z5093 u78 78) u87 87) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2156,Z6339,Z2156,Z2156⟩,⟨(R Z3120 u108 108),Z7767,(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4498,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1356,(R (R Z5496 u87 87) u120 120),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6945 u6 6),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4754 u72 72) u78 78) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5665 u36 36) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2682 84),Z7069,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3613⟩,⟨⟨(R u79 Z659 79),(R (R Z4963 u87 87) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1950 u6 6) u40 40),(R Z5852 u106 106),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨Z2969,Z7291,Z2969,Z2969⟩,Z3828⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z5148 u36 36) u78 78) u102 102),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u44 Z2248 44),(R Z6713 u6 6),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3165 127),Z4104⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4608 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1393 u95 95),(R Z5530 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2531 113),(R Z6979 u6 6),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3412⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (R Z4816 u36 36) u72 72) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1712,(R (R Z5768 u36 36) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z7116,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3665⟩,⟨⟨(R u79 Z742 79),(R Z4999 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),Z5991,(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7569,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3868⟩,⟨⟨(R u22 Z1094 22),(R (R (R Z5175 u78 78) u106 106) u120 120),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2318,Z6746,Z2318,Z2318⟩,Z3213,(R Z4160 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4346 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1286 u90 90),(R (R Z5429 u87 87) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2356,(R Z6902 u6 6),Z2356,Z2356⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z237 65),Z4676,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1470,(R Z5573 u90 90),Z1470,Z1470⟩,⟨(R u113 Z2569 113),(R Z7007 u6 6),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3498⟩,⟨⟨Z562,(R (R (R Z4886 u72 72) u106 106) u120 120),Z562,Z562⟩,⟨Z1814,(R (R (R Z5799 u102 102) u106 106) u120 120),Z1814,Z1814⟩,⟨(R u63 Z2815 63),Z7221,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3737⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5041 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2141,(R Z6099 u6 6),Z2141,Z2141⟩,⟨Z3086,Z7685,Z3086,Z3086⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4444 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1303,(R (R Z5480 u87 87) u102 102),Z1303,Z1303⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6923 u6 6),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4732,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1506,(R Z5632 u106 106),Z1506,Z1506⟩,⟨(R u113 Z2622 113),Z7038,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3566⟩,⟨⟨(R Z614 u108 108),(R Z4917 u78 78),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1897,Z5837,Z1897,Z1897⟩,⟨(R u49 Z2930 49),Z7251,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3769⟩,⟨⟨(R u84 Z1000 84),(R (R Z5100 u78 78) u87 87),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2229,Z6555,Z2229,Z2229⟩,⟨Z3124,Z7839,Z3124,Z3124⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4554 u36 36) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1366,(R Z5504 u87 87),Z1366,Z1366⟩,⟨(R u104 Z2495 104),(R Z6962 u6 6),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3328⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4799 u72 72) u87 87) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5689 u106 106),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u84 Z2693 84),Z7095,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3635⟩,⟨⟨Z694,(R (R Z4969 u36 36) u90 90),Z694,Z694⟩,⟨(R u104 Z2004 104),(R Z5861 u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2978,Z7321,Z2978,Z2978⟩,Z3832⟩,⟨⟨(R u22 Z1025 22),(R (R Z5156 u36 36) u78 78),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u44 Z2255 44),(R Z6720 u6 6),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3194,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4624 u106 106),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1404,(R (R (R Z5548 u36 36) u90 90) u120 120),Z1404,Z1404⟩,⟨(R u113 Z2536 113),(R Z6983 u6 6),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3420⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R (R Z4821 u72 72) u90 90),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R Z1736 u36 36),(R (R Z5772 u36 36) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2755,Z7125,Z2755,Z2755⟩,Z3672⟩,⟨⟨(R u79 Z748 79),(R Z5017 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2090,Z6023,Z2090,Z2090⟩,⟨Z3018,Z7577,Z3018,Z3018⟩,Z3876⟩,⟨⟨Z1141,(R (R Z5180 u78 78) u120 120),Z1141,Z1141⟩,⟨Z2328,Z6847,Z2328,Z2328⟩,Z3217,(R Z4170 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4366 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1291,(R Z5450 u87 87),Z1291,Z1291⟩,⟨Z2360,(R Z6907 u6 6),Z2360,Z2360⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z4692,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1480,(R Z5582 u90 90),Z1480,Z1480⟩,⟨(R u113 Z2573 113),(R Z7013 u6 6),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3524⟩,⟨⟨(R u44 Z580 44),(R (R Z4891 u72 72) u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u104 Z1850 104),(R Z5805 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7226,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3745⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5051 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2147 44),Z6139,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3099,Z7696,Z3099,Z3099⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4464,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1307,(R Z5487 u87 87),Z1307,Z1307⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R Z6934 u6 6),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4738 u72 72),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1510,(R Z5640 u120 120),Z1510,Z1510⟩,⟨(R u113 Z2634 113),Z7043,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3578⟩,⟨⟨Z618,(R (R Z4952 u87 87) u90 90),Z618,Z618⟩,⟨(R Z1919 u102 102),(R Z5842 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2946 113),Z7256,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3793⟩,⟨⟨(R u84 Z1005 84),(R (R (R Z5108 u78 78) u90 90) u106 106),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2236 u108 108),Z6591,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3140 63),Z4076⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4572 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1376,(R Z5508 u87 87),Z1376,Z1376⟩,⟨(R u49 Z2515 49),(R Z6969 u6 6),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3359⟩,⟨⟨Z471,(R (R (R Z4806 u72 72) u87 87) u106 106),Z471,Z471⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5705 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),Z7101,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3642⟩,⟨⟨(R u15 Z726 15),(R Z4975 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2010 104),(R Z5866 u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2988,Z7423,Z2988,Z2988⟩,Z3847⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R (R Z5161 u78 78) u102 102),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6725 u6 6),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,Z3201,Z4120⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4640 u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u96 Z1426 96),(R (R Z5554 u90 90) u102 102),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2541,(R Z6989 u6 6),Z2541,Z2541⟩,Z3455⟩,⟨⟨(R u15 Z519 15),(R (R Z4825 u72 72) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5777 u36 36),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u22 Z2769 22),Z7134,(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3697⟩,⟨⟨(R u15 Z759 15),(R Z5021 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2105,(R Z6043 u6 6),Z2105,Z2105⟩,⟨(R u127 Z3049 127),Z7604,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3880⟩,⟨⟨(R Z1154 u24 24),(R Z5186 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2343,(R Z6888 u6 6),Z2343,Z2343⟩,Z3221,(R (R Z4178 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4318 u87 87),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1254,(R Z5192 u78 78),Z1254,Z1254⟩,⟨Z2349,(R Z6893 u6 6),Z2349,Z2349⟩,Z3226⟩,⟨⟨(R u1 Z213 1),(R Z4656 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R Z5559 u90 90) u106 106),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u49 Z2546 49),(R Z6995 u6 6),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3464⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4861 u36 36) u72 72) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1786 u36 36),(R (R Z5787 u36 36) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7162,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,Z3725⟩,⟨⟨(R u15 Z767 15),(R (R Z5026 u102 102) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2133 u106 106),(R Z6067 u6 6),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),Z7642,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4404 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1296,(R (R Z5467 u36 36) u87 87),Z1296,Z1296⟩,⟨Z2365,(R Z6914 u6 6),Z2365,Z2365⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z302 15),Z4706,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1494 u95 95),(R Z5591 u106 106),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2593,(R Z7026 u6 6),Z2593,Z2593⟩,Z3538⟩,⟨⟨Z594,(R Z4903 u72 72),Z594,Z594⟩,⟨Z1860,(R Z5812 u102 102),Z1860,Z1860⟩,⟨(R (R Z2883 u24 24) u40 40),Z7235,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3760⟩,⟨⟨Z917,Z5056,Z917,Z917⟩,⟨(R u44 Z2152 44),Z6199,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3115,Z7763,Z3115,Z3115⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4482,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1343,(R (R Z5492 u87 87) u106 106),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6942 u6 6),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3318⟩,⟨⟨Z429,(R (R Z4748 u72 72) u120 120),Z429,Z429⟩,⟨(R u96 Z1530 96),(R Z5650 u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2668 u36 36),Z7052,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3593⟩,⟨⟨(R u79 Z656 79),(R (R Z4959 u87 87) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1932,(R Z5849 u106 106),Z1932,Z1932⟩,⟨(R u113 Z2956 113),Z7287,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩,⟨⟨(R u84 Z1012 84),(R Z5125 u78 78),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u44 Z2243 44),Z6663,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u127 Z3162 127),(R Z4096 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4596 u102 102) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1389 u95 95),(R (R Z5525 u90 90) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2528 113),(R Z6974 u6 6),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3397⟩,⟨⟨Z481,(R (R Z4812 u72 72) u87 87),Z481,Z481⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5759 u36 36) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),Z7108,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3651⟩,⟨⟨(R u15 Z735 15),(R Z4993 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5872 u120 120),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨Z3002,Z7433,Z3002,Z3002⟩,Z3860⟩,⟨⟨(R u22 Z1081 22),(R (R Z5172 u78 78) u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2300,Z6735,Z2300,Z2300⟩,Z3210,(R (R Z4152 u36 36) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4340 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z5424 u87 87) u90 90) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2353,(R Z6899 u6 6),Z2353,Z2353⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z227 65),(R Z4668 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1452,(R (R Z5568 u90 90) u106 106),Z1452,Z1452⟩,⟨(R u49 Z2550 49),(R Z7000 u6 6),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3493⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4869 u72 72) u102 102) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1791,(R (R Z5796 u102 102) u106 106),Z1791,Z1791⟩,⟨(R u63 Z2808 63),Z7215,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3732⟩,⟨⟨Z811,(R Z5038 u106 106),Z811,Z811⟩,⟨(R u44 Z2138 44),(R Z6087 u6 6),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3071,Z7659,Z3071,Z3071⟩,(R (R Z3978 u72 72) u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4418 u90 90),Z35,Z35⟩,⟨Z1300,(R (R Z5473 u87 87) u102 102),Z1300,Z1300⟩,⟨Z2369,(R Z6920 u6 6),Z2369,Z2369⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z320 15),(R Z4722 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1499 u95 95),(R Z5616 u36 36),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2609 49),(R Z7034 u6 6),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3553⟩,⟨⟨Z605,(R (R Z4912 u78 78) u102 102),Z605,Z605⟩,⟨Z1875,(R Z5816 u102 102),Z1875,Z1875⟩,⟨(R u49 Z2920 49),Z7245,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3764⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5095 u78 78) u87 87) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2189,Z6487,Z2189,Z2189⟩,⟨(R Z3121 u108 108),Z7768,(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R Z4040 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4500,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1361,(R Z5497 u87 87),Z1361,Z1361⟩,⟨Z2454,(R Z6959 u6 6),Z2454,Z2454⟩,Z3325⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4759 u72 72) u78 78) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5669 u36 36) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2683 84),Z7070,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3620⟩,⟨⟨(R u79 Z660 79),(R Z4964 u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1977,(R Z5857 u120 120),Z1977,Z1977⟩,⟨Z2971,Z7292,Z2971,Z2971⟩,Z3829⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z5150 u36 36) u78 78) u106 106),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u44 Z2249 44),(R Z6714 u6 6),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3166 127),Z4106⟩⟩,⟨⟨⟨Z141,(R (R Z4612 u102 102) u120 120),Z141,Z141⟩,⟨Z1394,(R (R (R Z5542 u36 36) u90 90) u102 102),Z1394,Z1394⟩,⟨(R u113 Z2532 113),(R Z6980 u6 6),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3413⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R (R Z4817 u72 72) u90 90) u102 102),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R Z1733 u36 36),(R (R Z5769 u36 36) u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2745 113),Z7117,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3666⟩,⟨⟨(R u79 Z743 79),(R (R Z5012 u36 36) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2083,Z5995,Z2083,Z2083⟩,⟨(R (R Z3015 u90 90) u106 106),Z7574,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3873⟩,⟨⟨(R (R u22 (R Z1099 u6 6) 22) u24 24),(R (R Z5176 u78 78) u106 106),(R (R u22 (R Z1099 u6 6) 22) u24 24),(R (R u22 (R Z1099 u6 6) 22) u24 24)⟩,⟨Z2319,Z6761,Z2319,Z2319⟩,Z3214,(R (R Z4162 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4350 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1287,(R Z5439 u87 87),Z1287,Z1287⟩,⟨Z2357,(R Z6904 u6 6),Z2357,Z2357⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z238 65),Z4680,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1471,(R (R Z5574 u90 90) u120 120),Z1471,Z1471⟩,⟨(R u113 Z2570 113),(R Z7008 u6 6),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3505⟩,⟨⟨Z565,(R (R Z4887 u72 72) u106 106),Z565,Z565⟩,⟨Z1815,(R (R Z5800 u102 102) u106 106),Z1815,Z1815⟩,⟨(R u63 Z2826 63),Z7223,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5043,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2143,Z6103,Z2143,Z2143⟩,⟨(R u44 Z3087 44),Z7686,(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R (R Z4012 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4454,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1304,(R (R Z5481 u87 87) u106 106),Z1304,Z1304⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),(R Z6929 u6 6),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R (R Z4733 u72 72) u78 78),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1507,(R Z5634 u106 106),Z1507,Z1507⟩,⟨(R u113 Z2623 113),Z7040,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3572⟩,⟨⟨(R Z615 u108 108),(R (R Z4918 u78 78) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1911,(R Z5839 u106 106),Z1911,Z1911⟩,⟨Z2935,Z7253,Z2935,Z2935⟩,Z3771⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5101 u78 78) u87 87),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2230,Z6563,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z7849,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4062 u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4556 u36 36) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1369,(R Z5505 u87 87),Z1369,Z1369⟩,⟨(R Z2503 u108 108),(R Z6963 u6 6),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3351⟩,⟨⟨(R u65 Z450 65),(R (R Z4801 u72 72) u87 87),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5690 u106 106) u120 120),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R Z2694 u120 120),Z7096,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3637⟩,⟨⟨(R Z695 u6 6),(R (R Z4970 u90 90) u102 102),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u104 Z2006 104),Z5862,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2981,Z7332,Z2981,Z2981⟩,Z3837⟩,⟨⟨(R u22 Z1026 22),(R (R (R Z5158 u78 78) u102 102) u106 106),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u44 Z2258 44),(R Z6721 u6 6),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3198,Z4114⟩⟩,⟨⟨⟨Z176,Z4628,Z176,Z176⟩,⟨Z1410,(R (R Z5550 u36 36) u90 90),Z1410,Z1410⟩,⟨(R u113 Z2537 113),(R Z6984 u6 6),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3451⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),(R (R Z4822 u72 72) u90 90),(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨Z1737,(R (R Z5773 u36 36) u106 106),Z1737,Z1737⟩,⟨(R u22 Z2757 22),Z7127,(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3680⟩,⟨⟨(R u79 Z750 79),(R (R Z5018 u36 36) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2093,(R Z6031 u6 6),Z2093,Z2093⟩,⟨(R u63 Z3025 63),Z7578,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3877⟩,⟨⟨Z1142,(R Z5181 u78 78),Z1142,Z1142⟩,⟨Z2329,Z6883,Z2329,Z2329⟩,Z3218,(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4370 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1292,(R (R Z5451 u87 87) u120 120),Z1292,Z1292⟩,⟨Z2361,(R Z6908 u6 6),Z2361,Z2361⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4696,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1481,(R Z5583 u90 90),Z1481,Z1481⟩,⟨(R u113 Z2574 113),(R Z7014 u6 6),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3525⟩,⟨⟨(R u44 Z581 44),(R Z4892 u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u104 Z1851 104),(R Z5807 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2860,Z7227,Z2860,Z2860⟩,Z3746⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5052,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z2148 44),Z6147,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3101,Z7722,Z3101,Z3101⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4466,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1308,(R (R Z5488 u87 87) u106 106),Z1308,Z1308⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6935 u6 6),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R (R Z4742 u72 72) u102 102),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨(R u22 Z1517 22),Z5642,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2635 113),Z7047,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3579⟩,⟨⟨(R u15 Z621 15),(R Z4953 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1920 u102 102),(R Z5843 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2947 113),Z7262,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3794⟩,⟨⟨(R u84 Z1006 84),(R (R Z5111 u78 78) u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2237 u108 108),Z6595,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3151 127),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4576 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1377,(R Z5517 u90 90),Z1377,Z1377⟩,⟨(R u49 Z2524 49),(R Z6970 u6 6),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3392⟩,⟨⟨Z472,(R (R Z4807 u72 72) u87 87),Z472,Z472⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5707,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),Z7104,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3644⟩,⟨⟨(R u15 Z728 15),(R (R Z4976 u90 90) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2013 104),Z5868,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2989,Z7424,Z2989,Z2989⟩,Z3848⟩,⟨⟨(R (R Z1071 u86 86) u87 87),(R (R (R Z5162 u78 78) u102 102) u120 120),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u44 Z2265 44),(R Z6727 u6 6),(R u44 Z2265 44),(R u44 Z2265 44)⟩,Z3202,(R (R Z4130 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4644,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u96 Z1427 96),(R (R Z5555 u90 90) u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2542 49),(R Z6990 u6 6),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3456⟩,⟨⟨(R u15 Z524 15),(R Z4832 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1761 u102 102),(R (R Z5783 u36 36) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u22 Z2773 22),Z7135,(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3699⟩,⟨⟨(R u15 Z760 15),(R (R Z5022 u102 102) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2107,(R Z6053 u6 6),Z2107,Z2107⟩,⟨(R u127 Z3050 127),Z7622,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3881⟩,⟨⟨Z1235,(R (R Z5187 u78 78) u120 120),Z1235,Z1235⟩,⟨Z2344,(R Z6889 u6 6),Z2344,Z2344⟩,Z3222,(R Z4182 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4322 u87 87),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1259,(R (R Z5418 u87 87) u90 90),Z1259,Z1259⟩,⟨Z2350,(R Z6895 u6 6),Z2350,Z2350⟩,Z3227⟩,⟨⟨(R u65 Z221 65),(R Z4660 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5565 u90 90),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u49 Z2547 49),(R Z6997 u6 6),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3465⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4865 u36 36) u72 72) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1787 u36 36),(R Z5788 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7172,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3726⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5027 u102 102),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z2134 u106 106),(R Z6069 u6 6),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),Z7646,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3963 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4406 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1297,(R (R (R Z5470 u36 36) u87 87) u120 120),Z1297,Z1297⟩,⟨Z2366,(R Z6915 u6 6),Z2366,Z2366⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z305 15),Z4708,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1495 u95 95),Z5594,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2597 49),(R Z7031 u6 6),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3539⟩,⟨⟨Z599,(R (R Z4906 u78 78) u87 87),Z599,Z599⟩,⟨(R u104 Z1863 104),(R Z5813 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7236,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3761⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5088 u78 78) u87 87) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2153,Z6227,Z2153,Z2153⟩,⟨(R Z3118 u108 108),Z7765,(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4486 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1344,(R (R Z5493 u87 87) u106 106),Z1344,Z1344⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6943 u6 6),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3320⟩,⟨⟨(R u65 Z434 65),(R Z4749 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z5652,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7055,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3595⟩,⟨⟨(R u79 Z657 79),(R Z4960 u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1941,(R (R Z5850 u106 106) u120 120),Z1941,Z1941⟩,⟨(R u113 Z2958 113),Z7289,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3826⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5129 u78 78) u102 102),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u44 Z2245 44),Z6695,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3163 127),Z4098⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4600 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1390 u95 95),(R Z5528 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2529 113),(R Z6976 u6 6),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3399⟩,⟨⟨Z483,(R (R Z4813 u72 72) u90 90),Z483,Z483⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5760 u36 36) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z7112,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3661⟩,⟨⟨(R u15 Z737 15),(R Z4995 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R Z5955 u6 6),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z3012 u106 106),Z7483,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3861⟩,⟨⟨(R u22 Z1083 22),(R (R Z5173 u78 78) u106 106),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2303,Z6737,Z2303,Z2303⟩,Z3211,(R (R Z4156 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4342 u87 87) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1283 u90 90),(R (R Z5427 u87 87) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2354,(R Z6900 u6 6),Z2354,Z2354⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z232 65),(R Z4670 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1464,(R (R (R Z5569 u90 90) u106 106) u120 120),Z1464,Z1464⟩,⟨(R u49 Z2551 49),(R Z7001 u6 6),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3495⟩,⟨⟨(R u79 Z556 79),(R (R Z4883 u72 72) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1796,(R (R Z5797 u102 102) u106 106),Z1796,Z1796⟩,⟨(R u63 Z2811 63),Z7216,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5039 u106 106) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 Z2139 44),(R Z6091 u6 6),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3083 44),Z7677,(R u44 Z3083 44),(R u44 Z3083 44)⟩,(R (R Z3994 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4420 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1301,(R (R (R Z5474 u87 87) u102 102) u106 106),Z1301,Z1301⟩,⟨Z2373,(R Z6921 u6 6),Z2373,Z2373⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z341 79),(R Z4726 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1500,(R (R Z5618 u102 102) u106 106),Z1500,Z1500⟩,⟨(R u49 Z2610 49),(R Z7035 u6 6),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3561⟩,⟨⟨Z612,(R (R Z4914 u78 78) u106 106),Z612,Z612⟩,⟨Z1892,(R Z5819 u106 106),Z1892,Z1892⟩,⟨(R u49 Z2921 49),Z7246,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3765⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R (R Z5098 u78 78) u87 87),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u44 Z2191 44),Z6539,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3122 u108 108),Z7774,(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z4502 u120 120),Z88,Z88⟩,⟨Z1363,(R Z5498 u87 87),Z1363,Z1363⟩,⟨(R Z2478 u40 40),(R Z6960 u6 6),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3326⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4761 u72 72) u78 78) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5670 u36 36),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u84 Z2688 84),Z7080,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3632⟩,⟨⟨(R Z692 u6 6),(R Z4965 u87 87),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z2001 u40 40),Z5858,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2975,Z7295,Z2975,Z2975⟩,Z3830⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z5154 u36 36) u78 78) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u44 Z2252 44),(R Z6716 u6 6),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3177,Z4108⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4616 u102 102),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1397,(R (R (R Z5544 u36 36) u90 90) u106 106),Z1397,Z1397⟩,⟨(R u113 Z2534 113),(R Z6981 u6 6),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3417⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),(R (R Z4818 u72 72) u90 90),(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨(R Z1734 u36 36),(R (R Z5770 u36 36) u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2750,Z7118,Z2750,Z2750⟩,Z3668⟩,⟨⟨(R u79 Z744 79),(R (R Z5014 u36 36) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2084,Z6015,Z2084,Z2084⟩,⟨(R (R Z3016 u90 90) u106 106),Z7575,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3874⟩,⟨⟨(R (R u22 (R Z1100 u6 6) 22) u24 24),(R (R Z5177 u78 78) u106 106),(R (R u22 (R Z1100 u6 6) 22) u24 24),(R (R u22 (R Z1100 u6 6) 22) u24 24)⟩,⟨Z2326,Z6818,Z2326,Z2326⟩,Z3215,(R (R Z4164 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4352 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1289,(R Z5441 u87 87),Z1289,Z1289⟩,⟨Z2358,(R Z6905 u6 6),Z2358,Z2358⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z239 65),(R Z4684 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1478,(R Z5577 u90 90),Z1478,Z1478⟩,⟨(R u113 Z2571 113),(R Z7010 u6 6),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3506⟩,⟨⟨(R u44 Z574 44),(R (R Z4888 u72 72) u106 106),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1817,(R (R Z5801 u102 102) u106 106),Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z7224,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3741⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5044 u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2144,Z6111,Z2144,Z2144⟩,⟨(R u44 Z3091 44),Z7687,(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R (R Z4014 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4456,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1305,(R (R Z5485 u87 87) u120 120),Z1305,Z1305⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6930 u6 6),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R (R Z4736 u72 72) u87 87),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R u22 Z1508 22),(R (R Z5635 u106 106) u120 120),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2632 113),Z7041,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3575⟩,⟨⟨(R Z616 u108 108),(R Z4919 u78 78),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1912,(R (R Z5840 u106 106) u120 120),Z1912,Z1912⟩,⟨(R u113 Z2940 113),Z7254,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3773⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5103 u78 78) u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2231,Z6571,Z2231,Z2231⟩,⟨(R u63 Z3128 63),Z7852,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4066 u90 90)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4564 u36 36) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1370,(R (R Z5506 u87 87) u120 120),Z1370,Z1370⟩,⟨(R u49 Z2509 49),(R Z6965 u6 6),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3352⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5700,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2706 49),Z7097,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3639⟩,⟨⟨(R Z696 u6 6),(R (R Z4972 u90 90) u106 106),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u104 Z2007 104),Z5864,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2984,Z7341,Z2984,Z2984⟩,Z3842⟩,⟨⟨Z1037,(R (R Z5159 u78 78) u102 102),Z1037,Z1037⟩,⟨(R u44 Z2261 44),(R Z6722 u6 6),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3199,Z4116⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4632,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1420 u20 20) u32 32),(R (R Z5551 u90 90) u102 102),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u113 Z2538 113),(R Z6986 u6 6),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3452⟩,⟨⟨Z512,(R (R (R Z4823 u72 72) u90 90) u120 120),Z512,Z512⟩,⟨Z1754,(R Z5775 u36 36),Z1754,Z1754⟩,⟨Z2767,Z7131,Z2767,Z2767⟩,Z3682⟩,⟨⟨(R u79 Z751 79),(R Z5019 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2102,(R Z6035 u6 6),Z2102,Z2102⟩,⟨(R u63 Z3037 63),Z7585,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3878⟩,⟨⟨(R Z1151 u24 24),(R Z5183 u78 78),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2330,(R Z6884 u6 6),Z2330,Z2330⟩,Z3219,(R Z4174 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4374 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1293,(R Z5452 u87 87),Z1293,Z1293⟩,⟨Z2362,(R Z6909 u6 6),Z2362,Z2362⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4698 u120 120),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1482,(R (R Z5584 u90 90) u120 120),Z1482,Z1482⟩,⟨(R u113 Z2575 113),(R Z7015 u6 6),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3528⟩,⟨⟨(R u44 Z583 44),(R Z4893 u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1854,(R Z5809 u102 102),Z1854,Z1854⟩,⟨(R Z2880 u40 40),Z7228,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3756⟩,⟨⟨Z864,Z5053,Z864,Z864⟩,⟨(R u44 Z2149 44),Z6155,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3106,Z7755,Z3106,Z3106⟩,(R (R Z4022 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4476 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1310,(R (R Z5489 u87 87) u106 106),Z1310,Z1310⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6936 u6 6),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z4744 u72 72) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u22 Z1518 22),(R Z5647 u120 120),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2636 113),Z7049,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3582⟩,⟨⟨(R u15 Z622 15),(R Z4954 u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1922 u102 102),(R (R Z5844 u106 106) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2952 113),Z7279,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3797⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R (R (R Z5112 u78 78) u90 90) u120 120),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z2238 u108 108),Z6615,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3152 127),(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4584 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1382,(R (R Z5518 u90 90) u120 120),Z1382,Z1382⟩,⟨(R u113 Z2525 113),(R Z6971 u6 6),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3393⟩,⟨⟨Z475,(R (R Z4809 u72 72) u87 87),Z475,Z475⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5754 u36 36) u102 102) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),Z7105,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3645⟩,⟨⟨(R u15 Z731 15),(R Z4977 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2015,(R Z5869 u120 120),Z2015,Z2015⟩,⟨Z2990,Z7425,Z2990,Z2990⟩,Z3849⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R (R Z5163 u78 78) u102 102),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6728 u6 6),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,Z3203,(R (R Z4134 u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4646,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u84 Z1428 84),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2543 49),(R Z6991 u6 6),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3458⟩,⟨⟨(R u15 Z531 15),(R Z4834 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1762 u106 106),(R Z5784 u36 36),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7136,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3701⟩,⟨⟨(R u15 Z762 15),(R Z5023 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2108,(R Z6055 u6 6),Z2108,Z2108⟩,⟨(R u127 Z3051 127),Z7633,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3882⟩,⟨⟨Z1236,(R Z5188 u78 78),Z1236,Z1236⟩,⟨Z2345,(R Z6890 u6 6),Z2345,Z2345⟩,Z3223,(R Z4184 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21314 ok21314)
