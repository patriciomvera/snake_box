import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s29468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 57349) (lf 57349)) (node (lf 10773096719422698307588) (lf 783712100156669976) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 981897982089117834) (lf 963883575726948424) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 909818389160394790) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 9663963152) (lf 2885804043) (lf 2885804043)) (node (lf 96218878664843) (lf 113260167282716) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206032956583854226) (lf 12819136548) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 990895278289027120) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 13087752250) (lf 5570453523) (lf 5570453523)) (node (lf 3288703017) (lf 963862686750916648) (lf 3288703017) (lf 3288703017)) (node (lf 6510321749) (lf 74774039101448) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719037) (lf 103361341423676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86322065875085) (lf 1135030264486920288) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 7822347324439237607470) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 9932767252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424537))) (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553314) (lf 954857684640038936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100949364644900102929432590) (lf 1135026961187029064) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722499121) (lf 127554489745446) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86321394720907) (lf 1597464) (lf 86321394720907) (lf 86321394720907)) (node (lf 24741897609229) (lf 85769423749148) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 108863999959110) (lf 1761367) (lf 1761367)) (node (lf 1693419988264583272) (lf 120952453726256) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108525670547) (lf 107214598111286) (lf 117108525670547) (lf 117108525670547)) (node (lf 133603213598867) (lf 117659287601196) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103322218709) (lf 765688905688498188) (lf 139103322218709) (lf 139103322218709)) (node (lf 14093889000144529899614) (lf 14764703824) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 8117414157133615939732) (lf 6420223621556246741008) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916332482716) (lf 12483166266) (lf 103916332482716) (lf 103916332482716)) (node (lf 7047274535) (lf 765702099828031524) (lf 7047274535) (lf 7047274535)) (lf 3211559))) (node (node (node (lf 738671712145571973) (lf 3506545) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 26940786663461) (lf 15033171992) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192783) (lf 963886876006727764) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662547) (lf 8560090984400371990570) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723147) (lf 981891931620196380) (lf 5301723147) (lf 5301723147)) (node (lf 95119232770189) (lf 6420241649148895789096) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034138836) (lf 14765514844) (lf 15034138836) (lf 15034138836)) (node (lf 141303956185273) (lf 12617973820) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642887) (lf 113262784528456) (lf 14429642887) (lf 14429642887)) (node (lf 135802102669479) (lf 954857684640268332) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 111060070252556) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 108858899562566) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 7822203192758487072784) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 119860995244116) (lf 680003) (lf 680003)) (node (lf 66527500738633) (lf 101166076264484) (lf 66527500738633) (lf 66527500738633)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 123152819290136) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033618214931) (lf 1117015860944175200) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936101522781798484) (lf 101167015542832) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 26939175837705) (lf 963877534184423468) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403384971431) (lf 102265856147496) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675210) (lf 9127198728) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 134152767570000) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 1117005970372755534) (lf 12550643867) (lf 12550643867)) (node (lf 67624059232307) (lf 1008900882047959084) (lf 67624059232307) (lf 67624059232307)) (node (lf 942183) (lf 93468420816916) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 270353) (lf 1116971880478736400) (lf 270353) (lf 270353)) (node (lf 8486466157489704943750) (lf 837769593765707830) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 11006738468) (lf 1925227) (lf 1925227)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3539287) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 85769423388696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6241787979) (lf 981901273039798344) (lf 6241787979) (lf 6241787979)) (node (lf 7584210991) (lf 1098969576328527910) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 107212047974416) (lf 9597722763) (lf 9597722763)) (node (lf 129205167055019) (lf 10469900316) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995624981) (lf 105014769352746) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 13288128560) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 14228676692) (lf 14161191059) (lf 14161191059)) (node (lf 3288670225) (lf 1134999473396514856) (lf 3288670225) (lf 3288670225)) (node (lf 6510321693) (lf 81373255860236) (lf 6510321693) (lf 6510321693)) (node (lf 1153060609606975676) (lf 111063962566726) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 121506572230797) (lf 702640708586242064) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124077) (lf 9150593962542034059310) (lf 4094124077) (lf 4094124077)) (node (lf 7047258149) (lf 9932996628) (lf 7047258149) (lf 7047258149)) (lf 3490077))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 94565516541976) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071978770998051014) (lf 136347495825480) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111225344864161882050265136) (lf 1044926379995037734) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 95117487743109) (lf 117658683621400) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964941) (lf 8043735265026314502172) (lf 59926403964941) (lf 59926403964941)) (node (lf 16577650899) (lf 12819333180) (lf 16577650899) (lf 16577650899)) (node (lf 16712130805) (lf 990907372917112880) (lf 16712130805) (lf 16712130805))) (node (node (lf 116558702747794) (lf 981891933365026870) (lf 116558702747794) (lf 116558702747794)) (node (lf 1089973376418857106) (lf 136350985551916) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1135030266232520916) (lf 846753699786522636) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105535) (lf 120960372670546) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 6420241635954756255760) (lf 270359) (lf 270359)) (node (lf 138551150084252) (lf 14227767368) (lf 138551150084252) (lf 138551150084252)) (node (lf 16040927463) (lf 7305676355290286866468) (lf 16040927463) (lf 16040927463)) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3309941) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 100063074762776) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965257) (lf 9298140914424935563348) (lf 7583965257) (lf 7583965257)) (node (lf 16846315731) (lf 103365502009386) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 92369916395560) (lf 9731956871) (lf 9731956871)) (node (lf 103365704237220) (lf 8264916056523206393896) (lf 103365704237220) (lf 103365704237220)) (node (lf 16644833492) (lf 15571083368) (lf 16644833492) (lf 16644833492)) (node (lf 2056315) (lf 103366441926716) (lf 2056315) (lf 2056315))) (node (node (lf 10330320810210796666888) (lf 123156241842248) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7010591510958326464662) (lf 1135001672419442732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695248) (lf 9396125708) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1056889) (lf 1044946171204337738) (lf 1056889) (lf 1056889))) (node (node (lf 1826971) (lf 100065222246416) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 138552693194836) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820872) (lf 103365099356196) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3277117))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 828755251310133384) (lf 756690504137375772) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 102158438020456222074355730) (lf 1564767) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664576213) (lf 103366441533488) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849055752) (lf 1116987276527599660) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1071961176664260774) (lf 123156577386536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956382669815962) (lf 12349145096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 134152767570028) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 1008922877850550356) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 1135001672419770412) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 9932505108) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 15100813469) (lf 8043735258429244735504) (lf 15100813469) (lf 15100813469)) (node (lf 57729796874249) (lf 981884781841825846) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 909817291930681380) (lf 16040943819) (lf 16040943819)) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 92363808899096) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6241738765) (lf 981902372551442504) (lf 6241738765) (lf 6241738765)) (node (lf 16040943791) (lf 846777896155971622) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 1008895936393117712) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 837755297430192156) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16443416787) (lf 778288) (lf 16443416787) (lf 16443416787)) (node (lf 16577880247) (lf 14764703792) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 15033720928) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 7822203208151649861676) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 738667307924226060) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 13288439878) (lf 1056887) (lf 1056887))) (node (node (lf 103914654638221) (lf 954842291477086224) (lf 103914654638221) (lf 103914654638221)) (node (lf 4094009373) (lf 116560447045686) (lf 4094009373) (lf 4094009373)) (node (lf 16443580645) (lf 990873288056635412) (lf 16443580645) (lf 16443580645)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 95662343831576) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 8043744299713359953998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 846770192460939306) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 138551552344088) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538393350157) (lf 9298113862040845713436) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804116164807) (lf 14966898758) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130745) (lf 127550597431344) (lf 16712130745) (lf 16712130745))) (node (node (lf 1237015) (lf 1135014320695902262) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 7822239236948668891180) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135028616763703452) (lf 1044912086343614476) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023663) (lf 134155183489116) (lf 2023663) (lf 2023663))) (node (node (lf 778267) (lf 7600833256674315042832) (lf 778267) (lf 778267)) (node (lf 175925887369248) (lf 917576) (lf 175925887369248) (lf 175925887369248)) (node (lf 16040911047) (lf 101166076002340) (lf 16040911047) (lf 16040911047)) (lf 3211569))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 123151745351704) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583965201) (lf 1135023662652325972) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 127554758180906) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 11543273516) (lf 13892706443) (lf 13892706443)) (node (lf 1433647) (lf 6862972514117985091624) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 16375513183) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 1507408) (lf 8255135803) (lf 8255135803))) (node (node (lf 1261025489527668744) (lf 138549404860488) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653868811560468630) (lf 9150512896649229615148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450596896) (lf 1044912086612508684) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050873) (lf 1044950569250865232) (lf 17249050873) (lf 17249050873))) (node (node (lf 8191210140627507527822) (lf 123154966773776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217785703672605851654) (lf 136354072559706) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 8560136017098110894116) (lf 136904835915945) (lf 136904835915945)) (lf 3440961))) (node (node (node (lf 92918464454791) (lf 3441023) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044936279962452104) (lf 774704902646890524) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 133605361361107) (lf 12818939916) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 12348686384) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 720655664502898824) (lf 11678277678) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 26941189365801) (lf 819747498674798632) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725987057755) (lf 108860778528776) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 120958896275516) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537319477269) (lf 1135023667417153620) (lf 33537319477269) (lf 33537319477269)) (node (lf 138001394393259) (lf 116559910174766) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 801722102901522452) (lf 1990887) (lf 1990887)) (lf 3490065)) (node (node (lf 319523) (lf 9150548910053085855760) (lf 319523) (lf 319523)) (node (lf 6107553867) (lf 954865381221662778) (lf 6107553867) (lf 6107553867)) (node (lf 15772246187) (lf 1098968476817162276) (lf 15772246187) (lf 15772246187)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 819749693805658136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315529741) (lf 1135024762163740744) (lf 7315529741) (lf 7315529741)) (node (lf 1076488969238724782) (lf 103365233573926) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1155085) (lf 1116999919636250640) (lf 1155085) (lf 1155085)) (node (lf 33538393350187) (lf 954848888547246108) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832803989) (lf 11946156082) (lf 14832803989) (lf 14832803989)) (node (lf 9150697582724241866934) (lf 108857020432432) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46730922074131) (lf 16644333688) (lf 46730922074131) (lf 46730922074131)) (node (lf 11289920815357025861650) (lf 102266124582956) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709890977949) (lf 7305649320498383061004) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 127556905664586) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730837) (lf 702640711539064848) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916399599773) (lf 138550679928886) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892455) (lf 6936723459416915230756) (lf 1892455) (lf 1892455)) (lf 3260709))) (node (node (node (lf 11074084997) (lf 3408241) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 95665028186136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465169) (lf 9150566958536455831630) (lf 5436465169) (lf 5436465169)) (node (lf 8255332403) (lf 945849385739485226) (lf 8255332403) (lf 8255332403))) (node (node (lf 774704907479523460) (lf 878301993364799516) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 59927477723173) (lf 1008892085954936860) (lf 59927477723173) (lf 59927477723173)) (node (lf 16711868629) (lf 778320) (lf 16711868629) (lf 16711868629)) (node (lf 16712114409) (lf 990889780731052082) (lf 16712114409) (lf 16712114409))) (node (node (lf 5838921751) (lf 981891933633462330) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 9297978762848117375020) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 101164465881100) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 909835981749305414) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 774698308261478416) (lf 1319067) (lf 1319067)) (node (lf 175930450772000) (lf 13825343566) (lf 175930450772000) (lf 175930450772000)) (node (lf 15503777959) (lf 1044925280483147812) (lf 15503777959) (lf 15503777959)) (lf 3195187))) (node (node (node (lf 11208417415) (lf 3506553) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402149) (lf 981901273039798296) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192721) (lf 1008926170815397978) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867093) (lf 990885382684540970) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600842263877932630150) (lf 927836092177694764) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 25841409253391) (lf 8264925063722461151272) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733373595) (lf 738665112927502344) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 1507436) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 1008919577168183374) (lf 6107144219) (lf 6107144219)) (node (lf 16644513974) (lf 9298113870836938735660) (lf 16644513974) (lf 16644513974)) (node (lf 843877) (lf 91269397528596) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 1098999263142838352) (lf 3162371) (lf 3162371))) (node (node (lf 6509830173) (lf 963849490866438160) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575865442498) (lf 138553498501216) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 128108541542568) (lf 11006509092) (lf 128108541542568) (lf 128108541542568)) (lf 3547567))) (node (node (node (lf 92368171745412) (lf 107212047581200) (lf 92368171745412) (lf 92368171745412)) (node (lf 90068884532267570048622626) (lf 783712104586002460) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 133605092909203) (lf 12819005460) (lf 133605092909203) (lf 133605092909203)) (node (lf 1117027414004498644) (lf 12616958000) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 87970662154376) (lf 954870335063883822) (lf 87970662154376) (lf 87970662154376)) (node (lf 62125695688745) (lf 1008898681950765096) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133398294557) (lf 9127690248) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 8117459208518689669180) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569869) (lf 1117012567442522202) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001260109979) (lf 138550143057966) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 846758099175309332) (lf 1925315) (lf 1925315)) (lf 3293461)) (node (node (lf 1368227) (lf 1008885488885170192) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 9298113878533520130106) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194605) (lf 765703199339659302) (lf 7584194605) (lf 7584194605)) (lf 3162451))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 10773348923201055662114) (lf 10469212184) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1053955576127045770) (lf 1008919572671742024) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211051) (lf 91264834207782) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033287691) (lf 10939924496) (lf 5033287691) (lf 5033287691)) (node (lf 129204361732267) (lf 116558702215196) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206034056095482002) (lf 11006631972) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 1044938474622779440) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 1597512) (lf 10134659219) (lf 10134659219)) (node (lf 26941055115281) (lf 981877085260431400) (lf 26941055115281) (lf 26941055115281)) (node (lf 68725987057749) (lf 1044909887589253128) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224522429) (lf 8560280145480326545468) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386186389) (lf 136352529055856) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 927837188266770478) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 115458653700116) (lf 1876069) (lf 1876069)) (lf 3490073))) (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 963864884028997656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532717255) (lf 123152819290184) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129454063665) (lf 11140956198) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 95117487743115) (lf 107214597963800) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964965) (lf 1134992876326420508) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104422856248672278) (lf 12819300432) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693423836756623464) (lf 127550328799280) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 117108525670533) (lf 927848737836482614) (lf 117108525670533) (lf 117108525670533)) (node (lf 837769598262853778) (lf 119858310889516) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709890928797) (lf 6936741460621285212172) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105595) (lf 15570108496) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 92368640737296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138551150198956) (lf 136351925076026) (lf 138551150198956) (lf 138551150198956)) (node (lf 7449927719) (lf 828755800930730020) (lf 7449927719) (lf 7449927719)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3539313) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241189) (lf 917528) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412305) (lf 8265123246295321624660) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 846777896424407082) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723143) (lf 107212853608476) (lf 5301723143) (lf 5301723143)) (node (lf 103915460059277) (lf 94569274638376) (lf 103915460059277) (lf 103915460059277)) (node (lf 136354475983060) (lf 14764728412) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249018041) (lf 103366441697340) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429905047) (lf 116559171977288) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 1008900880974020652) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 9395896332) (lf 1827031) (lf 1827031)) (node (lf 1056893) (lf 9003056051943247773766) (lf 1056893) (lf 1056893))) (node (node (lf 1269911) (lf 8264925050528321617936) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 123159530176596) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 990893084097871908) (lf 66528037642313) (lf 66528037642313)) (lf 3506487))) (node (node (node (lf 40133852209159) (lf 3416479) (lf 40133852209159) (lf 40133852209159)) (node (lf 128105521160357) (lf 138546787516440) (lf 128105521160357) (lf 128105521160357)) (node (lf 102158438020456222141603906) (lf 1135030259722092640) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250566740) (lf 846774590507466800) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 44533509398537) (lf 981879287706239020) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403384971407) (lf 11274879016) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191345281055680184474) (lf 891787497708060680) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 120958627971164) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 1135020368882270286) (lf 14698127515) (lf 14698127515)) (node (lf 32439015923739) (lf 9150593961442522431532) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 765693307761541140) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211)) (node (node (lf 6509830161) (lf 8265069165716397735952) (lf 6509830161) (lf 6509830161)) (node (lf 57729796874311) (lf 1008906378532159542) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742795) (lf 134151425392676) (lf 7315742795) (lf 7315742795)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 1134992876326060056) (lf 95119098552453) (lf 95119098552453)) (node (lf 7315529803) (lf 1008922871206674504) (lf 7315529803) (lf 7315529803)) (node (lf 7449960527) (lf 97867675353126) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403029131) (lf 927831143100301328) (lf 10403029131) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 136349911810076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135158293) (lf 12819185706) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 13556596784) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (node (lf 7583703081) (lf 95669054717996) (lf 7583703081) (lf 7583703081)) (node (lf 68725987057693) (lf 666609716033650700) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606779068) (lf 13288210502) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 88521223348365) (lf 774698303697911824) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124061) (lf 1116988373153480750) (lf 4094124061) (lf 4094124061)) (node (lf 7852630117) (lf 134150351650836) (lf 7852630117) (lf 7852630117)) (lf 3522845))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 1116987273641295896) (lf 127005338443943) (lf 127005338443943)) (node (lf 999912930287337614) (lf 138546787516488) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991998988336) (lf 91266713518118) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 95118293082253) (lf 117660831105048) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538393350181) (lf 8265096193911231774748) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134423) (lf 12617244732) (lf 14430134423) (lf 14430134423)) (node (lf 136905775554745) (lf 1098993765584617520) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 116558232961156) (lf 1008906383028650038) (lf 116558232961156) (lf 116558232961156)) (node (lf 8929061901273685835922) (lf 138550008840236) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1008927827197329564) (lf 9395634188) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056439) (lf 127557442535506) (lf 2056439) (lf 2056439))) (node (node (lf 778273) (lf 94567664025616) (lf 778273) (lf 778273)) (node (lf 1564859) (lf 14362001480) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 765702101975515172) (lf 16577798375) (lf 16577798375)) (lf 3195179))) (node (node (node (lf 79187223900077411688054791) (lf 3342709) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 26940786647049) (lf 102262098051096) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436416017) (lf 1008922872280514644) (lf 5436416017) (lf 5436416017)) (node (lf 16846315699) (lf 846770195682263082) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 107213658914856) (lf 11745239183) (lf 11745239183)) (node (lf 95119165653132) (lf 774711502401011752) (lf 95119165653132) (lf 95119165653132)) (node (lf 1794139) (lf 1564780) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 1098981675520393276) (lf 8389615723) (lf 8389615723))) (node (node (lf 1261025489527685140) (lf 123158389325896) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653869361651925158) (lf 7896134299634698403884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944728738600452128) (lf 134149814779916) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8657969249) (lf 111057922818122) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 9664266256) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 123159664394326) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487820840) (lf 7453331372673524531236) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044936279962468516) (lf 756690506821730332) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 120410953392339) (lf 127556167467103) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028069) (lf 1507376) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 79724190736521) (lf 1116999921515298860) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 11275206696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810525) (lf 101164197216264) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 108864268189756) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 116555749425187) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 9298276000423524368428) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 81369229557780) (lf 1876163) (lf 1876163)) (lf 3293449)) (node (node (lf 15100813457) (lf 8265096187314162008080) (lf 15100813457) (lf 15100813457)) (node (lf 1477224663142154248) (lf 1008906379606097974) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040943787) (lf 990882084149657636) (lf 16040943787) (lf 16040943787)) (lf 3359055)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 1026915284316102818) (lf 92366493253656) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7315480589) (lf 1008923970718318664) (lf 7315480589) (lf 7315480589)) (node (lf 16040911055) (lf 12349390886) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 1008913528579162128) (lf 11476885643) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 7822257242551085383708) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916693) (lf 12818448432) (lf 14295916693) (lf 14295916693)) (node (lf 16577781975) (lf 15570108464) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 15033983072) (lf 14161436819) (lf 14161436819)) (node (lf 63225878470707) (lf 8264925065921484406828) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389369885) (lf 828752500785184780) (lf 8389369885) (lf 8389369885)) (node (lf 1056879) (lf 134153707094086) (lf 1056879) (lf 1056879))) (node (node (lf 121506840682637) (lf 981863889643962384) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389107757) (lf 117659958689846) (lf 8389107757) (lf 8389107757)) (node (lf 15638241445) (lf 1044916484390387732) (lf 15638241445) (lf 15638241445)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 927837185984806936) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465225) (lf 8265105228598277226574) (lf 5436465225) (lf 5436465225)) (node (lf 7852679251) (lf 11408900138) (lf 7852679251) (lf 7852679251))) (node (node (lf 774698310208405636) (lf 878296495806578716) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59927477755949) (lf 8265123215508996046876) (lf 59927477755949) (lf 59927477755949)) (node (lf 118211661586583) (lf 13557555274) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283625) (lf 8117414167024857743410) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691192343) (lf 107214866546746) (lf 3691192343) (lf 3691192343)) (node (lf 1396146124410372118) (lf 8264961094718503436332) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1135030266232471708) (lf 76973062094860) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023615) (lf 15570141288) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 7822194185559232315408) (lf 188431) (lf 188431)) (node (lf 175930450870320) (lf 16643981384) (lf 175930450870320) (lf 175930450870320)) (node (lf 16040911015) (lf 846766893926055972) (lf 16040911015) (lf 16040911015)) (lf 3244337))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 10920940892388331929608) (lf 7516782616) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 62128917192777) (lf 981902374027870294) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727597867123) (lf 11409391658) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 13087637548) (lf 11745222791) (lf 11745222791)) (node (lf 26941189349415) (lf 783718698971414568) (lf 26941189349415) (lf 26941189349415)) (node (lf 104576584825608357357895706) (lf 81372987424776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 14094368850) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 138551552344136) (lf 1269787) (lf 1269787)) (node (lf 136901614297257) (lf 8265096202707324796972) (lf 136901614297257) (lf 136901614297257)) (node (lf 17248821469) (lf 6272631656766815633428) (lf 17248821469) (lf 17248821469)) (node (lf 17249050849) (lf 115455969345616) (lf 17249050849) (lf 17249050849))) (node (node (lf 1318945) (lf 9664593936) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 138553095848026) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899561) (lf 846766897147379748) (lf 136904835899561) (lf 136904835899561)) (lf 3473729))) (node (node (node (lf 92918464454789) (lf 3506559) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 8264916049926136627228) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 9396019212) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513108) (lf 127555697705008) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 79724123619464) (lf 11677491246) (lf 79724123619464) (lf 79724123619464)) (node (lf 3288719405) (lf 837761894499958824) (lf 3288719405) (lf 3288719405)) (node (lf 53332555816989) (lf 9127460872) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 127555966140476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 1008923977362178134) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393243) (lf 123156980039726) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892547) (lf 8560090972305744085012) (lf 1892547) (lf 1892547)) (lf 3522833)) (node (node (lf 352291) (lf 9298122862643030704144) (lf 352291) (lf 352291)) (node (lf 58829979639883) (lf 102262098165818) (lf 58829979639883) (lf 58829979639883)) (node (lf 1126030764498567338) (lf 1044925280752042020) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490127)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 837764092583575576) (lf 1368103) (lf 1368103)) (node (lf 7315628045) (lf 1008926169741606984) (lf 7315628045) (lf 7315628045)) (node (lf 62129722695761) (lf 846767994779959334) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 24740957921293) (lf 1135014318145765392) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 963856087936204828) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443416725) (lf 1564856) (lf 16443416725) (lf 16443416725)) (node (lf 2039929) (lf 945864778902454320) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 16644595832) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816619585683) (lf 11543314476) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103053766869) (lf 738667310071709708) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007711) (lf 13556875338) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730829) (lf 7895909104260166680592) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021037) (lf 12482838586) (lf 139100906021037) (lf 139100906021037)) (node (lf 7449944167) (lf 91270471270436) (lf 7449944167) (lf 7449944167)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 12214255640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750412361) (lf 1008919573745631310) (lf 53331750412361) (lf 53331750412361)) (node (lf 7718199347) (lf 93465736511530) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 927848736091652124) (lf 1171471) (lf 1171471)) (node (lf 59926403915789) (lf 9298167905236374257692) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711950551) (lf 1826896) (lf 16711950551) (lf 16711950551)) (node (lf 136905641238713) (lf 1044932977064804402) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159251) (lf 1008908582051905594) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 837764093523214380) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 103363488743436) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 8560199086184591867974) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 9150359758868735950864) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 136353267253326) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 90167201628196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309875))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335497) (lf 1008922871206674456) (lf 101716168335497) (lf 101716168335497)) (node (lf 101553901350691461298454544) (lf 9298167939321234718810) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13724936103172250681444) (lf 1044928579018293290) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187857) (lf 927848737165393964) (lf 1187857) (lf 1187857)) (node (lf 61026049810471) (lf 783718701655769128) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003407855819) (lf 765686710691774472) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 16376070260) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 1008919579315667022) (lf 6107389979) (lf 6107389979)) (node (lf 16644513960) (lf 8043744281021662281772) (lf 16644513960) (lf 16644513960)) (node (lf 876645) (lf 747678907372978196) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 127550597431376) (lf 3187075) (lf 3187075))) (node (node (lf 2214797329) (lf 981863889644355600) (lf 2214797329) (lf 2214797329)) (node (lf 963883583311200390) (lf 16643981424) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117020816129425576) (lf 115459727441956) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162439))) (node (node (node (lf 92368641532038) (lf 878287698908119056) (lf 92368641532038) (lf 92368641532038)) (node (lf 90068884478223274941366282) (lf 100066027552796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206034056162730178) (lf 9932890132) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135041812513980628) (lf 891816085010481200) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1204243) (lf 107214061568046) (lf 1204243) (lf 1204243)) (node (lf 3288719377) (lf 92366493515816) (lf 3288719377) (lf 3288719377)) (node (lf 8389369947) (lf 134149546344456) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245757) (lf 909830486070214716) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127537679366701088780) (lf 1135026965952036954) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260044443) (lf 954858784151896110) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 8117414150532183326740) (lf 1925283) (lf 1925283)) (lf 3326229)) (node (node (lf 1400995) (lf 1116971880479064080) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 1008908578629353530) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389501029) (lf 801731996492890150) (lf 8389501029) (lf 8389501029)) (lf 3195219))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 85766739034136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173196812426) (lf 113257214492744) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211047) (lf 990883183661023270) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885902347) (lf 13087408144) (lf 2885902347) (lf 2885902347)) (node (lf 102815948431499) (lf 119857237147676) (lf 102815948431499) (lf 102815948431499)) (node (lf 1744981) (lf 12819152934) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 103361341259824) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (node (lf 3288702993) (lf 1008898683024703528) (lf 3288702993) (lf 3288702993)) (node (lf 53332555767837) (lf 1098953083654602760) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664395965) (lf 9003002003250161090620) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230805) (lf 138551552344176) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 954858786031042606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 120956211920916) (lf 7315726437) (lf 7315726437)) (lf 3375389))) (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 981879282806915096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 1117015860944044104) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991999184976) (lf 134151559610406) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 95118293049483) (lf 13086818328) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538124898317) (lf 8043708243428550230044) (lf 33538124898317) (lf 33538124898317)) (node (lf 12618104422856248573974) (lf 120959098355804) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1693423836756607080) (lf 7248412720) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 85771907383428) (lf 954870335600754742) (lf 85771907383428) (lf 85771907383428)) (node (lf 1089973376620322978) (lf 123156845821996) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 139103322218653) (lf 765688909715030028) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 884816) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 756683909751963664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138551150198940) (lf 138550948364346) (lf 138551150198940) (lf 138551150198940)) (node (lf 7986798631) (lf 6936741473815424745508) (lf 7986798631) (lf 7986798631)) (lf 3260711))) (node (node (node (lf 4764803079) (lf 3178869) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663433) (lf 16643981336) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434513) (lf 981901274516242516) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 12349423658) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 1135014318951071772) (lf 5301985295) (lf 5301985295)) (node (lf 103915460010125) (lf 774711499716657192) (lf 103915460010125) (lf 103915460010125)) (node (lf 16644751572) (lf 15570821224) (lf 16644751572) (lf 16644751572)) (node (lf 16712016057) (lf 990895284463304764) (lf 16712016057) (lf 16712016057))) (node (node (lf 963870385950048390) (lf 117660831105096) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968418983) (lf 94565516771372) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 120955675049996) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 1098987168515063878) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 783705507516235792) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 14227996756) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 1044936279626416164) (lf 66528037642281) (lf 66528037642281)) (lf 3522871))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447385737) (lf 6420223628153316507676) (lf 128104447385737) (lf 128104447385737)) (node (lf 102158438002440724053245970) (lf 1135043453861691504) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 11945787440) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849072140) (lf 1008900885470511148) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 131403384938639) (lf 116559507521576) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675162) (lf 74772159791112) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 1098999267706437724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 963886881576763476) (lf 12550627475) (lf 12550627475)) (node (lf 67623924949035) (lf 9298167914032467279916) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 101165002260500) (lf 1892581) (lf 1892581)) (lf 3490055)) (node (node (lf 794657) (lf 927820695592353808) (lf 794657) (lf 794657)) (node (lf 44535120453641) (lf 100063074910262) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742763) (lf 891802893421166628) (lf 7315742763) (lf 7315742763)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 783718697226534936) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436432397) (lf 116555749425224) (lf 5436432397) (lf 5436432397)) (node (lf 7449731119) (lf 801731998506172454) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 927848735286345744) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695816810658) (lf 138548935098396) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327672045589) (lf 11409285162) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 655408) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 14631067738) (lf 14161207443) (lf 14161207443)) (node (lf 7583703057) (lf 6862972516317008347180) (lf 7583703057) (lf 7583703057)) (node (lf 8389369941) (lf 6125057699778824273932) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054572732) (lf 115462009143366) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914654638229) (lf 9663873040) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107771) (lf 12214403126) (lf 8389107771) (lf 8389107771)) (node (lf 7315693605) (lf 8560181044298291658772) (lf 7315693605) (lf 7315693605)) (lf 3359007))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 100616656707719) (lf 1135001672419213336) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071978770998050958) (lf 8043735292514105196622) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 111225898279995991730552880) (lf 801734195516145706) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 95118293049477) (lf 119859854393368) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 954848890426392604) (lf 26941055082509) (lf 26941055082509)) (node (lf 16577650887) (lf 13289119814) (lf 16577650887) (lf 16577650887)) (node (lf 16712130793) (lf 120953527566384) (lf 16712130793) (lf 16712130793))) (node (node (lf 954848892909928580) (lf 1008913531129298998) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 819749695013699628) (lf 1499191) (lf 1499191)) (node (lf 9298167940976811344028) (lf 76971183046668) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056431) (lf 134154512400466) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 6715389541134645952528) (lf 221207) (lf 221207)) (node (lf 1564855) (lf 14630469704) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 8560054952304818077732) (lf 15638257863) (lf 15638257863)) (lf 3359023))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 117653516124184) (lf 57727649128485) (lf 57727649128485)) (node (lf 7584096337) (lf 9298167936022699835476) (lf 7584096337) (lf 7584096337)) (node (lf 16309182643) (lf 11409162282) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 11543085091) (lf 13892722831) (lf 13892722831)) (node (lf 103365704237196) (lf 95668786282536) (lf 103365704237196) (lf 103365704237196)) (node (lf 67626072694859) (lf 884831) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 13289062470) (lf 8389615707) (lf 8389615707))) (node (node (lf 1261021641035644936) (lf 10939662408) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925142) (lf 8265069181109560524844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695200) (lf 990868890010124300) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056881) (lf 1098989367538319434) (lf 1056881) (lf 1056881))) (node (node (lf 1564815) (lf 113259361976336) (lf 1564815) (lf 1564815)) (node (lf 56630687948871) (lf 14362214486) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807456308923179341512744) (lf 846766895268331556) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375425))) (node (node (node (lf 79791760605869320014209030) (lf 3383707) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044928033423917192) (lf 6420241642551826022428) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 133605092925651) (lf 12818907144) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028053) (lf 108863999754288) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88520417976457) (lf 1135001675037114412) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071961176664227982) (lf 136350717116456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555817045) (lf 103363220307976) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 111063291478076) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 116555749425219) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393267) (lf 102266258800686) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 945837291111579668) (lf 1876131) (lf 1876131)) (lf 3326217)) (node (node (lf 123156108116112) (lf 954842293356625936) (lf 123156108116112) (lf 123156108116112)) (node (lf 12101532530700077023240) (lf 1116992771199991862) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16846250187) (lf 1044925280483409956) (lf 16846250187) (lf 16846250187)) (lf 3408207)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 783720896249823256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7315628113) (lf 117655261069384) (lf 7315628113) (lf 7315628113)) (node (lf 16040911023) (lf 101166210482214) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 89619862257680) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 837755300114546716) (lf 1417261) (lf 1417261)) (node (lf 134704470319253) (lf 12818677808) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 884784) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1335408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289668611578869858322) (lf 783720900679024684) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709890978005) (lf 6936714439023520940044) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056863) (lf 13556645962) (lf 1056863) (lf 1056863))) (node (node (lf 103914386137229) (lf 79172353589264) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 123157516910646) (lf 8389107741) (lf 8389107741)) (node (lf 16443547813) (lf 81371108868116) (lf 16443547813) (lf 16443547813)) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 954858784151683096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6510223439) (lf 963883577471844430) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 891806189405732906) (lf 7852679219) (lf 7852679219))) (node (node (lf 774704907479523466) (lf 10940022812) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59926672416781) (lf 981870488190664732) (lf 59926672416781) (lf 59926672416781)) (node (lf 9076798001593970114710) (lf 13556768842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 11946033202) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838675991) (lf 927843788759089210) (lf 5838675991) (lf 5838675991)) (node (lf 1396180759362289686) (lf 819749697698054188) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1826911) (lf 12349177868) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 134155988795496) (lf 1958111) (lf 1958111))) (node (node (lf 778263) (lf 7895981161854204739600) (lf 778263) (lf 778263)) (node (lf 175930450870304) (lf 16912449608) (lf 175930450870304) (lf 175930450870304)) (node (lf 16577781959) (lf 11006246948) (lf 16577781959) (lf 16577781959)) (lf 3326257))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335525) (lf 981897974504865816) (lf 101716168335525) (lf 101716168335525)) (node (lf 53331750363153) (lf 1008923971792142422) (lf 53331750363153) (lf 53331750363153)) (node (lf 66528306159701) (lf 8560181056392919564330) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892706439) (lf 878301994438541356) (lf 13892706439) (lf 13892706439)) (node (lf 26941189349391) (lf 7822203205952626606120) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510733439179) (lf 6272631650169745866760) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 14765457500) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378251) (lf 954876383787122766) (lf 1946378251) (lf 1946378251)) (node (lf 12416630952) (lf 954857686519414828) (lf 12416630952) (lf 12416630952)) (node (lf 15101304993) (lf 90169885884436) (lf 15101304993) (lf 15101304993)) (node (lf 17249018081) (lf 1044956066809086032) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830105) (lf 136349106503696) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 15033303136) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355080093924) (lf 108862657576996) (lf 136355080093924) (lf 136355080093924)) (lf 3506497))) (node (node (node (lf 756683911430455428) (lf 3539327) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32438747488267) (lf 95667980976156) (lf 32438747488267) (lf 32438747488267)) (node (lf 133604958691475) (lf 990868890211549196) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135043461982863588) (lf 12348915760) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 87970662170764) (lf 13087653934) (lf 87970662170764) (lf 87970662170764)) (node (lf 26941189365777) (lf 927833887450136616) (lf 26941189365777) (lf 26941189365777)) (node (lf 6241869909) (lf 115457848393736) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672121417788) (lf 12617351228) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237020685) (lf 117660831318102) (lf 51129237020685) (lf 51129237020685)) (node (lf 102816351084699) (lf 11677859886) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 12349243412) (lf 1892515) (lf 1892515)) (lf 3178773)) (node (node (lf 417827) (lf 8265123208911926280208) (lf 417827) (lf 417827)) (node (lf 50033081278475) (lf 8265096210403906191418) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389501035) (lf 9003056033251550101540) (lf 8389501035) (lf 8389501035)) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 94562832187416) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523139655) (lf 119854284357704) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695729) (lf 11140726822) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946296333) (lf 94568939094040) (lf 1946296333) (lf 1946296333)) (node (lf 59926672416811) (lf 981870486714122268) (lf 59926672416811) (lf 59926672416811)) (node (lf 134705007206549) (lf 1507423) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710259515496) (lf 111056043720752) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182981044251920580612) (lf 16912769148) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 133603213631667) (lf 113261241024556) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733455517) (lf 8560027917512914272268) (lf 121510733455517) (lf 121510733455517)) (node (lf 974959) (lf 134153975529546) (lf 974959) (lf 974959))) (node (node (lf 6936696433977169445004) (lf 8043483056850111528976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021021) (lf 116560715481146) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986815079) (lf 747687703466000420) (lf 7986815079) (lf 7986815079)) (lf 3326245))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 589848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434569) (lf 1117005965339525198) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577896691) (lf 97867943788586) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 954870333855924252) (lf 3154255887) (lf 3154255887)) (node (lf 59927477723149) (lf 1116978477548830748) (lf 59927477723149) (lf 59927477723149)) (node (lf 16711950549) (lf 14094426194) (lf 16711950549) (lf 16711950549)) (node (lf 16712114361) (lf 97863783284786) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429642899) (lf 102265521045562) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669491) (lf 837764096207568940) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 846753701128798220) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 909835983628353606) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 95667175669776) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 138552290541646) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 846777896021753892) (lf 1908841) (lf 1908841)) (lf 3326259))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160359) (lf 116555749425176) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728595) (lf 1117012562409291866) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681428) (lf 93465736773674) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 26939175854089) (lf 954857689941966892) (lf 26939175854089) (lf 26939175854089)) (node (lf 11142328842871013457934) (lf 9297942731852075089960) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 120410684874907) (lf 101164196954120) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 127555697705040) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 113260637323342) (lf 10537361555) (lf 10537361555)) (node (lf 1531963) (lf 9150548925446248644652) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 747678909252026388) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 1099005860212703312) (lf 3219847) (lf 3219847))) (node (node (lf 270361) (lf 1008885487811231760) (lf 270361) (lf 270361)) (node (lf 1035941177349128326) (lf 16912449648) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093864) (lf 120957285662756) (lf 136355080093864) (lf 136355080093864)) (lf 3211591))) (node (node (node (lf 92368641532036) (lf 774708755769425936) (lf 92368641532036) (lf 92368641532036)) (node (lf 90068884532266470469812234) (lf 102265050841116) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8043744303020015894674) (lf 990873288258060308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461982748884) (lf 909830483788398640) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3422724115) (lf 1135014320159031342) (lf 3422724115) (lf 3422724115)) (node (lf 7583703087) (lf 927833889731887144) (lf 7583703087) (lf 7583703087)) (node (lf 6241869853) (lf 990866690986868744) (lf 6241869853) (lf 6241869853)) (node (lf 139105067049149) (lf 990895278289190972) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280084) (lf 123152819290147) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 95665028399150) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 108861583835156) (lf 1990851) (lf 1990851)) (lf 3375385)) (node (node (lf 1466531) (lf 1134986279256981520) (lf 1466531) (lf 1466531)) (node (lf 129206509461643) (lf 1135009369001164858) (lf 129206509461643) (lf 129206509461643)) (node (lf 8389500973) (lf 101166210220070) (lf 8389500973) (lf 8389500973)) (lf 3277139))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 90119) (lf 90119)) (node (lf 10773348921001831055364) (lf 1008892084880637976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 963886874261880904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 91266713255974) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 837759150552727568) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 123155772080156) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045651) (lf 11140849702) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 1098981670956531760) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 14228414548) (lf 12013707411) (lf 12013707411)) (node (lf 7583703085) (lf 1116985074618597416) (lf 7583703085) (lf 7583703085)) (node (lf 8389402717) (lf 666609713886167052) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606975708) (lf 1044938474891575356) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 103914386186381) (lf 1135043458626453624) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 1008901981559586862) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 127553281785876) (lf 7852597349) (lf 7852597349)) (lf 3391773))) (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 1008900880973791256) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717199) (lf 1135030259721961544) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991999184944) (lf 891803991053746214) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 86321394720901) (lf 113262784528408) (lf 86321394720901) (lf 86321394720901)) (node (lf 59927477723179) (lf 927827292662120476) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430134471) (lf 127555697705055) (lf 14430134471) (lf 14430134471)) (node (lf 136905775554793) (lf 134148203872304) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 954848892909928580) (lf 963877534855512118) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1089971177395601554) (lf 11543642156) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 139103053717661) (lf 101164465389580) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105583) (lf 16375513168) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 9297915697060171284496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1135011022429847708) (lf 13825065032) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 6912794663) (lf 93469494558756) (lf 6912794663) (lf 6912794663)) (lf 3424553))) (node (node (node (lf 2617434119) (lf 3277173) (lf 2617434119) (lf 2617434119)) (node (lf 57727649128487) (lf 16912449560) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510223433) (lf 9150566961834990714964) (lf 6510223433) (lf 6510223433)) (node (lf 16577880243) (lf 101166479147050) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 783718705078321192) (lf 9731956875) (lf 9731956875)) (node (lf 846771849111306380) (lf 7822194198753371848744) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16644833494) (lf 15570108511) (lf 16644833494) (lf 16644833494)) (node (lf 9445854497302812360888) (lf 1044938479991849020) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330320810210796666888) (lf 119859854393416) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 135801968320663) (lf 1116987273641525292) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 127552744914956) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 990902974870585418) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564827) (lf 9150368766067990708240) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 136353669906516) (lf 1728707) (lf 1728707)) (node (lf 62129453998121) (lf 101166076493860) (lf 62129453998121) (lf 62129453998121)) (lf 3359035))) (node (node (node (lf 40133852274697) (lf 3506557) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160329) (lf 92369446043676) (lf 128105521160329) (lf 128105521160329)) (node (lf 102158438020455122562727954) (lf 12819300447) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905641320661) (lf 97861903990832) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 82209907429036952849072136) (lf 94568939651116) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 855780147877691534) (lf 117659019165736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029609626) (lf 846777894142705672) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 127555697737832) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 981901280086278228) (lf 14698111123) (lf 14698111123)) (node (lf 11585104750433446215706) (lf 1116987273641852972) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925349) (lf 846758097833033748) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 10805813393) (lf 7896161305839299887120) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 954863184077553718) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 909817290051633188) (lf 7181262891) (lf 7181262891)) (lf 3424585)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 125905424130181) (lf 11274616856) (lf 125905424130181) (lf 125905424130181)) (node (lf 7315628107) (lf 1135023662652096584) (lf 7315628107) (lf 7315628107)) (node (lf 16040943823) (lf 8560090982201348735014) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 954870333050617872) (lf 13624254603) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 819740901605031964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832804051) (lf 1564720) (lf 14832804051) (lf 14832804051)) (node (lf 16577880279) (lf 14093533232) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 14631329882) (lf 12013756563) (lf 12013756563)) (node (lf 91882494582086001678942224) (lf 783720897994670124) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241820701) (lf 6272631652368769122316) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609204125884) (lf 127556637229126) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121506840682645) (lf 79169669234704) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860061) (lf 113261912113206) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 891794097328144404) (lf 7852564517) (lf 7852564517)) (lf 3490079))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 127005875314855) (lf 11677319192) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998018190) (lf 954876378217087054) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111225898279994892218925104) (lf 101166478655530) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6346382602072256233604) (lf 13087146008) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926672416805) (lf 9150539909450900865052) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430036119) (lf 13288333382) (lf 14430036119) (lf 14430036119)) (node (lf 136905775456441) (lf 1098999263142838320) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 116558702747780) (lf 107214598438966) (lf 116558702747780) (lf 116558702747780)) (node (lf 30239992635415) (lf 7600878308063751618604) (lf 30239992635415) (lf 30239992635415)) (node (lf 1135030266232520860) (lf 990868890009862156) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 14764834908) (lf 2056383) (lf 2056383))) (node (node (lf 221199) (lf 774698305577123856) (lf 221199) (lf 221199)) (node (lf 1564847) (lf 15033172040) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 765702103854563364) (lf 15638257831) (lf 15638257831)) (lf 3178801))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 119852807815192) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510223377) (lf 1117009263874408532) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 115460130095146) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 11544059948) (lf 11745222795) (lf 11745222795)) (node (lf 103365704188044) (lf 6715398561528040243240) (lf 103365704188044) (lf 103365704188044)) (node (lf 67626072629275) (lf 16376127604) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615675) (lf 13557497930) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261025489527685128) (lf 13087146056) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651826838) (lf 927836088755142700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471084095471648) (lf 76973062357004) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056865) (lf 990907372917112912) (lf 1056865) (lf 1056865))) (node (node (lf 1826959) (lf 116557896908816) (lf 1826959) (lf 1826959)) (node (lf 98531217821735768226848834) (lf 123159932829786) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751456828358694338600) (lf 8117414159328276348964) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408193))) (node (node (node (lf 79791760605869320014209028) (lf 3408255) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044936279962468488) (lf 94568469331996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118211795902611) (lf 9127583752) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641205973) (lf 111063023042608) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 720655664502898824) (lf 1135014320024813612) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8781505959233624260750) (lf 138549740404776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510321755) (lf 8117414143935113560072) (lf 6510321755) (lf 6510321755)) (node (lf 68726792364093) (lf 12617121852) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 116561319690324) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 11677532206) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 990873288056373268) (lf 1925351) (lf 1925351)) (lf 3457297)) (node (node (lf 303139) (lf 9150539902853831098384) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 1135007169977909302) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 90167201890340) (lf 16846250155) (lf 16846250155)) (lf 3440975)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 1026913085091496068) (lf 11543085080) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6241787917) (lf 1117010363385823304) (lf 6241787917) (lf 6241787917)) (node (lf 16040714415) (lf 1044936279760633894) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 107212048302096) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131685) (lf 927827290380369948) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443482325) (lf 12819251250) (lf 16443482325) (lf 16443482325)) (node (lf 16577650871) (lf 16375513136) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 1597552) (lf 1220629) (lf 1220629)) (node (lf 11289920813158002606098) (lf 100067101294636) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 139103322218715) (lf 90169349013516) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007735) (lf 120959835799626) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 85771570872336) (lf 121506572181645) (lf 121506572181645)) (node (lf 11658900734477227884572) (lf 12214730806) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 134155989721252) (lf 828753601907441700) (lf 134155989721252) (lf 134155989721252)) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707362447522) (lf 1008901980485435416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7583965263) (lf 8265123242996786741326) (lf 7583965263) (lf 7583965263)) (node (lf 7986896947) (lf 93463857463338) (lf 7986896947) (lf 7986896947))) (node (node (lf 774704907278172292) (lf 13087506460) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538124849165) (lf 9298140883638609985564) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101255893) (lf 1564752) (lf 15101255893) (lf 15101255893)) (node (lf 141303956283577) (lf 945853783786258482) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3691175943) (lf 927848738104918074) (lf 3691175943) (lf 3691175943)) (node (lf 1396180759362191382) (lf 9150404810258172526636) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 794719) (lf 101164465651724) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 16375513196) (lf 1958079) (lf 1958079))) (node (node (lf 10551960966120767406094) (lf 8264916043329066860560) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1441222253529661472) (lf 116562057658446) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16577781927) (lf 90165322580004) (lf 16577781927) (lf 16577781927)) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3473785) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 113257214492696) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843385361) (lf 1135024762163953750) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727597867109) (lf 891806191956049962) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892968591) (lf 837764099630121004) (lf 13892968591) (lf 13892968591)) (node (lf 61026184060967) (lf 7895990182247599030312) (lf 61026184060967) (lf 61026184060967)) (node (lf 138003542139083) (lf 90169080578056) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 15570763880) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 963883583041880142) (lf 3959660571) (lf 3959660571)) (node (lf 136351858475176) (lf 9150539918246993887276) (lf 136351858475176) (lf 136351858475176)) (node (lf 1153045214564941984) (lf 738671709997269012) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304157634784) (lf 120953527566416) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 270365) (lf 7822239221555506102288) (lf 270365) (lf 270365)) (node (lf 118211393151111) (lf 136354475212896) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425576) (lf 111061680865316) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522881))) (node (node (node (lf 79174032212100) (lf 1597475) (lf 79174032212100) (lf 79174032212100)) (node (lf 58827831894059) (lf 783712101901647900) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361377491) (lf 105012756578316) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863572) (lf 134152767569968) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 87970662170760) (lf 878304193596047406) (lf 87970662170760) (lf 87970662170760)) (node (lf 3288719401) (lf 954855485617012776) (lf 3288719401) (lf 3288719401)) (node (lf 68725718605909) (lf 127552476479496) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792886373586534460) (lf 134153036005436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569877) (lf 1135024766928781398) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260109995) (lf 136351119769646) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 103364025614356) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 1351843) (lf 981863891120898064) (lf 1351843) (lf 1351843)) (node (lf 58829979607051) (lf 9150539925943575281722) (lf 58829979607051) (lf 58829979607051)) (node (lf 8389533805) (lf 1098968476817391652) (lf 8389533805) (lf 8389533805)) (lf 3244369)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 927836086473162776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364644900102929465358) (lf 1117012562409111624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084186161) (lf 115459861659686) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 3020038157) (lf 107213926793240) (lf 3020038157) (lf 3020038157)) (node (lf 33538124898341) (lf 1008892084880998428) (lf 33538124898341) (lf 33538124898341)) (node (lf 1098999269653364884) (lf 1827000) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693423836756623476) (lf 115454224498736) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10182981046450943836164) (lf 16913031292) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 133602945163411) (lf 116559775957036) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103053766813) (lf 738667311950757900) (lf 139103053766813) (lf 139103053766813)) (node (lf 974943) (lf 14093533264) (lf 974943) (lf 974943))) (node (node (lf 8117288054694580748428) (lf 6346436645261274316816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100905906333) (lf 123157785346106) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047274567) (lf 747687705345048612) (lf 7047274567) (lf 7047274567)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 14227767320) (lf 1384489) (lf 1384489)) (node (lf 44535523123217) (lf 1135020364117442638) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846332147) (lf 801734197529428010) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 963877533110681628) (lf 5301739535) (lf 5301739535)) (node (lf 103915460059301) (lf 1134992876326748188) (lf 103915460059301) (lf 103915460059301)) (node (lf 136354475983060) (lf 14093639762) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249018089) (lf 1044932977333436466) (lf 17249018089) (lf 17249018089))) (node (node (lf 12282159239) (lf 1135014320964337722) (lf 12282159239) (lf 12282159239)) (node (lf 101717107859607) (lf 927836086473392172) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 846753703007846412) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 990900775847329862) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564833) (lf 783705504831881232) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 117661971955796) (lf 614467) (lf 614467)) (node (lf 66527500755017) (lf 12349374500) (lf 66527500755017) (lf 66527500755017)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 119854284357656) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618231379) (lf 1135026961187209306) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272316500) (lf 1044928579286925354) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 44531361898505) (lf 954870334929666092) (lf 44531361898505) (lf 44531361898505)) (node (lf 96218744414351) (lf 100066832859176) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407855771) (lf 846751500763267080) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 12348915792) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 113262784806990) (lf 10537361547) (lf 10537361547)) (node (lf 33539064487979) (lf 8265123224305089069100) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 765693303735009300) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 134148204101712) (lf 3285391) (lf 3285391))) (node (node (lf 6509830169) (lf 79172353982480) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575395639430) (lf 138555109113976) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080077480) (lf 127554355527716) (lf 136355080077480) (lf 136355080077480)) (lf 3227975))) (node (node (node (lf 2885787659) (lf 878297594512916496) (lf 2885787659) (lf 2885787659)) (node (lf 102816082665643) (lf 10469572636) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929188018558074372242) (lf 105014366699556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 103359462211632) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 13087719478) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688721) (lf 954855487496159272) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725718605853) (lf 1044909887320621064) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 1044938474622943292) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 123156241973344) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 1135002771931070510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 111060607123476) (lf 1990819) (lf 1990819)) (lf 3408153)) (node (node (lf 1351717) (lf 774704900767711256) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212802) (lf 954876376337989704) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824881924623630630956) (lf 11140464678) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3293523))))))
set_option maxRecDepth 524288 in
private def p29468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd32195c1fd06550c960fe8324865307f4194429383f60a4a1f0c3c307c10f761e183dc87b30f0c1ec43db87860f6a201c3c5080510161e2840489030f1c24044e98a8213a2272c54109c9138e2a084e289cf15042734f81878a3e022abc53f0aad41be1e1906e9a7f07ec69f50878b2a40827f2c1fd1fc93f3e1d68fce9f5b07e47d6508581ee015411c50838296420640c878190aa1e0283fc2e701a641f60658074a0f7140c82e50798ae219d23d3c8550f4d201e40f88068f8321543e0507780aa074283ac27f06f908de11a8237001a159410b506ba0d63892839c499025121263bc8848a0e31ce417281d0a0df01742dc83e0a0db034c06780289d0314dc3a7854c9a5f35bc74081731a5d3dde0b48f76a0d31d3c282811b20c24024834447f878e11fa835ce1f09163562834c1d70716055c0be4f2989163ca2795c48b1e55419e06381d08f171f643c5505d83ca4172268c15b0da2117c268506585120dfa6eecddb1aaa12246ee45518a6e1542831c81910a7215442950618a6e0764282854ca0bf1c94395870688ff1934089847ea0bb14dc3a7854d1fda0eda82dc3c50be216021c0c3ab07014166393870a9a23014411d45b78b6e16cc39c4bf784fe0dfa18bc1f5062d2abe557838b17ed0af615982bd1a21415e36c8380a0ab0f1c23f476b90261daa829c03700f141461a7813f00f1413e1e185ad07b941367898f1d083a3c9a825c1f90b5e08da1c1c3ab070541261d586d9070534fe2f880970521348e0f380ab01e90bb61d782ec843307dc2ca82189a4334846928d23053a34fa692cf6505323492690cd211a520a9c699504785d2411630a86110b0140be5ed8bd1205e2f7a820cd4520823522821c1f704aa0d3411e5041881e350281fc03f024910462088f2ea07b07dc1629036a077165433a477990261de281cc03d042140de01e8218a06b1af41ad477b8f961dea819c56f0ae21b92818c5670ad21b927c7c5b91f1d10b629f80cd085940be39f86cd0bee13ec37a862b10c2218c41c502d819603d23a1c74307691c3e05580a50e1e0154014502b9a5640a61628e78a04f00143c950258b263782811d0070ea21ce2360c1eb20091abe35786c10e71021e043827a8f6f216c3db40f98bf217dc5b240f381f206f4079502183ee00fc10b40f1819a03c280fd01f0b1e163479b501f9bc2162c6f1501d9e4a162c793501b8226120a80cc5930171405e1e1805701ae0f8280ac3391f1d404e0148f93063e0d32808c03d0171403e0478400a01b058c0af8400a017150c7ca802902ba07423d6c86d0f59402640b878790c61e1a3edc7db0fd5401e36a86d30b01401606580f6842b17a430c40b983ee085205ac0b5001e02e211cc1f90471400e04784029f1f07e47c750019e4a3fec78a4fff8bda100c1ff80210db616027fec6d70a3e1c2a7fdc4131a850be630482f90c593e8e2a280d71f453fe604784049fef1b6c23884e49feb147c1cf870c9fe73c9420d8d429fe3032c0794fef8a6e07947f5854f1fdb1f5440ec81f10393fae0f283b89fd300ec7d280289fcf15041d586e30e713f963268113064d069e31e85810d1219e20d2c1a50372069a7f1c589040d3f86102876980d61e5442e87689fbf066c05b4fdd852a02da3bec80310da1df27edc24f04093f66126829704093f5e374848d0cc13f561b781d0906321344184fd3832203b40574fd18dd619823afc75f108e19827e7c69702860d327e6c56d0ad20da41944fcb891603fc08f4fc98b1e08227e3c11f1f8b1e643bbc8350eed3f0e35386b30e713f0609a86811f7f053c3518fbd8f06207c42c4fbb893604a27dcc1bd03760bb4398834e9f6f04cc34183370d461efc436884e9f6b1b5c272412f8b26084a094c12f002204a203ec08d015d01ee03e800d00f53ece2ea8fb18d5a3ebe35f87389f530f147d44fad8b5e097419f805904753eae7d281249f5317c404b84029f4f1b841bf4fa5820a040c0e847a9853a000a3cfc1f704aa084206fc7a90f3d037606e80df1d193e8e30b842c9f430ebc30b82ec85d70ebc1754f6b8a8a185c218470f8302062c05281d102063daa386c70d0e461c3a7b5c1f9016200a40c0818b1ed53e160fe8f84905b151421647e390261f8a3edc86d106d1d6e3ad87da8f53216c415400590b61ea2001c0050006179413d47fd8ebe1ff23eec59f07a11d763ae882c8f731d743ee47a18f4221743dc4f9f90ba1e827cec5931e653e6e2c88de285cf0ebc17347ab8f4221743d54f9990b61e7a7cbc1f704311dbe41f876e9f2b04f40a080289f2704fc09d80289f231b5c0b184e49f1f017411d4f8d820e0c9a33ec07100e600a233bc67d0ad219da7c5cf891a420aec71d4f89855e0ab414b8d249b4334446dd82a91b413e1e31186211dcd3e160838643064d3e0e0dd81c303453e060af816308093dfe76784131db13df61e28eed08263bd27bdc1bd038a068a7bcc33906b108160f782049eef1ca4391828507053dd6394872302c20e0243fc87f11f60bec44b4f739ee6188430d8e829ee73a143118f0693c73dc44f18c23089e277a4f1c447089610cc4f14f7188923dbe2268437180521fe17e830d10fd3db602a8f6b80b207424e3c2fd061a271a7b4c255059d3d9e01d812c9ecb0af415982a71a413d8e15382b3057236827b0c1e50769) (ReplayFast.packedGroup 6 0x2fc21083e70c59436e01d80b0a15b0edc85680e4a1af1b7486b50d9819203da86bc16506420e1286ac0f5018e100c80050d380ce2eca17cd02f17be2a2c1c38bdb0e7e17dc17c872707520e9486a8b7704fe411c17589d501ae0c345dd860721a5435630482fd21a5411e065886784fe0baa17ccbdb07522f7c2fb902f15160e9417c89d5061a3a9217cc5f703d6155c17c8bbb019a03d41618ea505fa411a17cc1eb075617dc39f853f05f20e1c48d89190c0e219c8698bd105fa05b428a8b770d82032c03980f503a213140518f94a1a742e4868d08d0c55219e2fb873f0a26056436683f10dea219c26950cf82da139a434c6f50f171e2c43450cd83d6033407b50cb888e2eca864cbd703ca2f7c3a083870a0e431e2a788210fae1d0a862c15b09a5430e14982caa1830c0417b830916522ddc4ea90bf8196348a85ec051047142ee2d78238a167058c27350ab8c0e107a853c48b1e3d1cee2dc83de8c531b3426942f985f21c9c391873b17b62bb41c3862917ae11343ab830b0e0642cc54581e5213a0e741cf83b709de2ca43e98bd10bf220f40b1862b09ce181c30488439a7e2eec5bb80d705d518a65768bdb05f21d4c1858bdf0bee0e1c8178bb30b8e18a442187d7214e42ba817cead17b5219e3e588669d5b11245d9484182da1b8c2734839823605f217ccbdb15da0e1c5d9883906160be454590ab17ae1c4e292862f83d2155a17ccaed17b60c2c5d985c708920e1c3a690b90f9a1f4c3e3883d0c520be431685f916ee1c64300860716522eec1cd80d71746055c1b3827305d518a631787130c5120e65768bdb1766171c2248bdf0e7e17dc185862f1082207441c8bd70a0e152241ccbb315da2f6c22485c717be0c2c2fb873f0c5e20e442388430fae42ec545838703d242f437a87191d5a40ba85ec4eb0aad42ee5ed83872173075c85750b7a14a42d63ea881d0aa142ce1c390b183b2142484e50af8e9a0eda756c5191d5942b63b887d4a15707943a783b70faa20742238550a153032c17550a783ba2912852c74f076d428e01c8216a14319c4383509fa01205fa84ec74f076e3fb42a7509b8e9e42662a79097904242563eb83b4a12720f43165091806a423e04780b6a11b1f5c421508b80723f62844c1d50a42145c5e38bd1023605640a8817d0eff1e1c3bf41498366052283ac7830fa941c61e583eca0cb20843eb8f60a0a32074420504796ee410e30b82eaa02716bc6884fff858a40e240bc847102d3fee3ea8ff3903a3a027f1c03f1fb3164c10b4fd7809a013c0e84fd38ec21e327e4c1b7104d1dce072862b0ee6210a03ac01700e93ee601c821080fb01f405780cf05cd3496089864d06512fde006801902591c3e01d870e90eb0ebc8384873a08608e2438c3ad202521be1d6905090db0ebc823486b85623492431c58b1fad21867f98f2090bb0eac83a44d18a72134242dc3af20c910462098410857b0ae415e45e7875e2fda043c5e7010d21560df8fb88fbb0ef43ee484d80663f2241fc1ef1fc5207e2058ffa902700d47e94811878a3ffa3ecc5891fb10c560fa8314840307bc100427983e609e213ec1f304f909ee0f9827a8a9f14dc2a743cf877a0f3a1e9c3bd07a508960f88224844307c4110422383e2088a10fc1f1043d081e0f78206840707bc101420983de082218cc1f5063111961e0846487a30ef41e844638782118a234c3c108d1134e29c84d2883f14f420f47658fb21d923ebc7d90fad1f163ec87c48ee71f643b941b7903e06da025c81f00951e2640f87888fe7207c3f947cb903e20423b8c81f0ee11e0e40f878280171f2c00547b58f961ed23cec7cb0f391db63e5876c8f7b1f2c3de476190261d823ffc8130ffd20f641f883c8fe320fc3f847e9907e1fa2402c85510091f9e42a87e6908f218c430480d90c62032411c86d10451d8e4368762901721b4405480390da200a3f5c86d0fd51f1e43687c68f7f21b43df4835906a211a3e4c8350f911fde42687f68f6721343d947f590ba1fd23d8c85d0f611e4642d87908eb3216c3ac47f990b61fe2390c8750e4120a64378720904f21cc390482590e21c82411c86b0e41158e41285628f23208c2b1478f9052158a3c6c8270ac506de3c781b68ecb1e440db47638f1a06da025c7650095002e3b1800a8ec31d8400547598eb2002a251c53b0945129629d84a4884314f421044678782119a2a6c5370a99152629b85488a9714dc2a54e8183ca3a027dac5411f69416639690589a2307e4688505b83f6416a82bc3ab20ad40562dc9014a06f07dc81b503983ee40e27f5c74f1fd540361e2900ca01f0f14807501b8c9a406a7fcc3c51ff104be0fb812ea0070f148014ff78a823fda7d3c3ab1f4d3e4628f8f909f37164c7cd479f807e1e7a174c3af05d10bbe1d782ee842f07dc10b421183ee0842109c1f7042510c62a28430851707ec145428f83f60a3a146c1fb051913862a084e0880f0f142034401878a10021ffc3c507fd3e360fe8f8c8857151421544298a8a10a2217c545085d0d2e1d6834a869f0eb41a74351875a0d4223dc3c708f50e161d5838486ff0eac1bf437d87560df211dc1f9047508f60fc823c852307ec148432383fa0c8a193c1fd064d120e1e3848288fb0f1c23e423583f208d21efc3c307bd12d62a184b486930eb41a4434d875a)) (q (ReplayFast.packedGroup 6 0xa0c11585808d3b1a0434e51798d0204d425247f183c602fc3f88550a2ef05b437184e4902f1d0440b5175818e03240145173873641228b8c69506a145be27783f1086a3d1a8b6c68502720cda8b5c50b02fd45a609a868109450e3e0ea8513071d21a63ce878e871f0e3c43447c58aa2349c3e28820a2cf124425a4fe9811a07ec7f45165811a02da07cd16501f22d8284fc4ff09f231326dcc1d902b213cc698d09f0a99349e0998683066d347668e82bb056a36e268ecd31055e3472689d1671a4e0abc689516785760ad46d84eb19a720ab46e34d519be63ac41568d50a2cb03e42fe8c62a27b055c1c786cf2279458e0a184b4a2c3077c0a7515f8d021a7a8aec1332291456e82084111e2d4566088810d03a1455e283850909de2ada8aaca2d0bee28a28a9c5fd0bf2298a8a8c1d10262053a8a7c5070a12140455841498e9605228a6c00f2297005c03c51498e8e40be0ef902ea28f003400b80b6a28b0eac0b081d0a28714642ab514182c20e0a3bfc28f0c1e1dfa89fc61701ae10ba840c139210144161ce9104a14b0794852513d8f8e0d9a89dc44d086a30f289cc16120ad177e32186788bbb17742b285dea21f058488747738e96078c3b9512da25a059c19151378086089284bc617212d44d617381cb06a144ce033814ea25b3f948968324a26317bc148512f85fe18aa896c64b09c944ae01b8076869304ec1a4512985ce0a1c7c951159fae01da87cc31b20d91fc620f87f1103543c60ae8121033d43060838322902f153440b86f28907120c24f509da0da0bb284cc3c7078a138a84bc0d705d94206342833488ab115484c50439f4634fc5eb47ef8032049238cc7190fdd40260b381d090d3055c367886902fd1e2e3c586f29d5b0a041754bdb844e0ba4173873117b52f7e11382ed17b7072c1a74bd781ae410a576c061043616f413740dd81ba2f6a545c72f0e1529167d2812a93ab0eac87c491b806e3f5c0144919838a03da3bfc5f11059037675680dc82f7075408d81510efe05ea0a4c1d90236420483040dd93aa291474680dd01562a2a06ece8d148a430457689d503ce037448d891901e603d40398071038a3dec06380cd00520674090814909912f1e0b1851903452dde0f2909c9653041c0954a459d1a2914545cb29060e2f6a522cbdb13aa2f7c5458b7717ae07ac3a985570a422f1c0948a451747046c6c04b779d1a275417e8b7706162bb43a690971516075c284854f20122e8a84bc9d51d1a2a2c0eb80f317b61d3417e8b77205a07ac5eb85090a9e037418582fd212e2bb45bb838b019643c488a51278ace15dc33c50cf851e0a2c2f890ce97bf2a2c5ef839517be449c5ed5117850a445a893c0dd0bee3c0284bc1d7212d44964028818a2470edc0bf87890fa944862fc8ea48ee7181c05f8772a23f3a9415c8db693ab2754746830d17b544763968866a237200c40a85509ec31d3c7b051198462445e18d8028a22b0b9c12b82c6a22705740af867ca2231d341dc510f84fe41225d1c0cb01ba246c48c809917a22e8c823827f0e5a0b9c1c1822902ca4392886c0a720151bd60ab86f4a21701840a7510982ba057c01446f5871e1bd2883c133029d1fb640687eca20b0584824510382ba04840d051018aa242068408150a1ff1c94395870aa1fb1d4c87e4e6f87e239ba87ec6d90e1543ee1f8860d083d43e636e83810c8f191c39c50f78c1a0b7287ac03f1f2d43ce3ae8794a1e309fc5d150ef8ede0392876c5ef0525434e3708382a1931b5c28b870aa18f1e1c3e78742a15b089c174506584fe219c0e2904897a3055c1c5817e8edf1dbc3e983b8977720643f383ec90871cb41c146f58d9e0d9a0a4cbbb0a322f442008bb2828f41942a840e983ca1d3c2a8409f83c20c1404f90ac81bb2f6c7568149108607a429f8bdb070e03744ea80e90e9a0c1c17e8b2916ee0e7c1cc80ab075e032c5ef8ba301de17dc3678a4500c207743a187d10f9e1e0442386f509d613ec5e8816303a2067c09881468e33201425240e98292210c07487138ea61c4a074cbdb17be17dc75240dd97b60c345ed8149070e1c641cf8b290e9a078404f90af215a1f543b880dd01d11c6652290d30292210c0f0838717b642bc3e887d50ee22f7c2fb87d3107a1cfc315860717761f3c42387190dea13ac27d8bd102c614fc3048b77075e035c0f481d1148a04c43c080e90132067c0a3c117028d210e5ed8149070e2f5c3a590c721920e741cf8b2903ca0c1c857909d0fa613ac41e85f909de18ac5e886010c0e182436b81631086139a84cc1e300ce40be2a89081029d05268178bdb02922ca42fc8f24a1130b9c176861105212ece1f88f1485f31b441f884d282932f6c5d98449070e0524545909917ae0be43a981eb17b6155c2758e8d05fa2ddc360806121122912875c073015203ca874c3b520ea053a873cf93069d42665ed90c717b62a2c2849098a1bf031421050998e9a075c1c3909882932f6c54582f907362e8c0ab81d7070e275418690b90faa1e2486f814908ae2eca0a4ca8b061a42e43ea87710fa21e040eb8148a1bf13ac86f414995163a8452290d301d2039c0ba8148a1971b8c27450c788a62eca17cc2f917ae432c5ef82f917ae2a2c0ec850b0e820e1c86350e58152028c01450e387961a14870c1390949437e04e817ea1bb) (ReplayFast.packedGroup 6 0x1a8a903c30d240d483e2ca9036a41b0da41d0520b86a20d62424c8490cc143de06290f6a41300fc10c5051a0a2153a903c74d0c0e07842229205a1260ee2828d0510c59424e84987d2a407041c81f501b878e406a900c05307b547de25283e70d4547d655884f1155147ce371816d070547c60fc81f704d51cee02e873aa3a309448e851e78092088a8ead17709ca058c1d251cf86ba0e92270c6d709c1472e2b78238a26f17c420251238b0a47c4863d0f30409333e1cf82ce99831b0c39c4cbd8a52058c2994cad82c613a263cc4c90d16130263bc24f0c6604048e591ce91e7167c1f3804507a1218e3df87cd07691f2619c823a8f47168489b45cf8b3e0f9c2e7478f86720c9a3bcc5f7181918e634b9162872f0a140b4837c862b088c18787b30f450c4e01d812d036f007c05b4171909e1a8a08fc171090a320404183ab075a325c6388c79006603f464d81b7072e322c1898ccb054608243cd8779023e05bc18a8ccf074a19b41ac43158066020c64b80fd18e20e5c64582a304121e6c3bc811f023a07543cc88350f261edc1c386350cc2218c18a41b798f2326c0198ca9036e4804189c58d199506de6548c9718f203f40198485075a1e6c3cc8779106a047c0bb8cc1092e333c1ac858f0c6a479a0b8cc81010608d40b88c9718e231e41cb803301fa322c18981b723e60882269c01f01650d5e2c78635040e0c5c3db8792836f06dc11a422186ae1e4c103855d0ab20c5c3d0822086af3e643db84d28627320431c8c71072e322c0418c97006631a411a81f107560eb41d7833119361e3c3e48ccf0d7a23cc5b6835701ba0d94189823f0e92332c34f858d0bca213c10388230f26168c3c847c9846a0e5c64581f10916123465e8cc103361f2414a884d1996323c3c985e5048200147cc808704f632cc00391bd09aa088c2bb847b0b4e129c65647c987560e823c7c23518e20e5c8fa463998e218e41d78b708c730e5c64591f3046918de0eb9122872f0b0c8d9431586320d8c863817e843b040431d846682e332a464081bf038e05c40ce821d059e0eac16ccb19071629ba10ec2b918ed05c66408c7902e20a5414f91b3191505c60418c97046a0eac1d7817119160d7c8f98b6c82e303f4019872f0e5247548fb8cb3199617842b38577191e0efc2c692010f261e5c3ce87b71062087437387090bfe05c430e86b91989087611a81f1075e19ec66786350dd61e3c18b821d16f105c60198c690b1a0ae490087930f321e5c00287b70f9220c40b88c8b23ee17842b78c8f0bfe18742ea8cc482e303f411a835f0bca09e413e8319072e0c542ff82db05b2021431b86390e9a05c41978fc88013002418c5201846a081c1048241052a0a7c8d98c88a3ff1af433c51fb8d7a19da3dec3190f7a1e3a2b0c7490771134e1108561062d020e04184d3190146c68d883a089a747ec1d583ad06460c942b48577075e007c1498ccb09a608d4397872918e2322c81e87091952323c16986eb16f1476e7cc822281070c44041858f23b547f600b80b2a38300d48e051f98022007c05851b78ad215c42ea483f87560e8c05583a489a70eac1d691ac810747e441f91b7046a31a465e8c79006647ec0418207036f090464740838c66122c07f83c1046a07c43c9879b0f321fe43bc883508ca119c7e5811d0cbe198434081350d9a13fc0ac81d50e7a1a8c7e0885900861f2c0db87590106134a7e8c48b0c663f428fdc31123b547e61d583ad218147de1d583af23b120fe8db8cbd078208d42d0824303e20eac1d683af06464304192801f18f218c42bb8033052620fc64587930f22179466551f5991647ce1698c8ea3e3167c30d83e30b9947be31185cc990b167c2e6423781fe047211acc85046e08d28f6c195016d47ae35c85d4a3d3036c05851e78d36197a11bc3ad075e412c12e8c9a846b321411a91e7046d1f8e3f1878c846f07e41d683af046d479e12a8c9aa3cb26ac17d8b0aa3870eac1d683af051a470c1454235846a33142c48c80846b08d464251e382021d628f0cfbd0295477e2bb8674a38f003400c812a846b471c6568cc51902332c2cf823518da0f9c127802f040e1e543ae85cd0c3a323a8eec325064615c400c823ca3b70eac1d68ccf235a325a8ecc08d0525475e0cd82c8846b08d412d8c9aa3ab0eac1d791d38be2025c14951d18c3a17328e5d1cb08c9473e017883ea39b09548104fc581fa3f123eec7930eb61f728e5c7ff0f35472631d8790a38f0eb41d791c58b72017411e51c38ade005c11e51c180ee46fe00b80b0879f167c1e751bd89aa3fe28ddc4a72373014c1ef465b8f3220d432d51b787560eb4089864d065546d641885fea3670eac1d7919ea363066c38351af85f62dd28d6c643064946ae546838b174946a65bc82fd17b9469e00f812aa34b164433c51a38d7a0d627b3c1971ecd468653e838d1519467e046828a9f8b04747e2883ea33b1a6c1ac43d387ce167c02283d2a337129c2d683dea33318ec0808464a32f2dbc8cac2fd1761125624a9193821204aa8c8c2090cbe463e41a8798a31b18d432f518b8072165410b4235875a0ebc0288234a25f182489751898d9e208a8c3c38d173546162b883dd2301460e0fd81f905d1460623c84b48c8f192c3234ead805241b4756517f83d6155a8bec6690ce241128bdc2eb05da))) (q (q (ReplayFast.packedGroup 6 0x1cd494680cb24ba023405b8191228a3e4c1ac52bd861a26aa954c2fd161537262b485670e6e1cb41d183a902c2064493480a1051e2b0e955838490372b0c6e4881a9beb485c2a84dd18bee2caa6e4cdc90b2216546e882b3164e37242c885951be93e6e2b385650e6e4ab40779269019618626fac6211bd937c624b84c89b9b1af42644dc98e5a1c9c3848dcd1b920acc6f88b690dd63e6c6fa4df18e5a1c9c3848dcd1b9237c437592a8a5771a0c35152a985662caa6f8c6211be137266e68dc89ebb014c827499f861a0c2c4cf4dcd8b2637341598ef29b9b1cb439387091b9a2c9c7ae86eb16553d7631085931eb93c1e83185509b9b2c9c2c986211dfd206e5618dcd1036371c2c98ee69b9b16442ca8df290372b0c6e6881b1e0e378241dc85310754a3606582e69e0f1cb439387092552098412a872d164e366417e830d16163c1c1718b2b072a26ac94f8a6e9e0f0e0c0e282e690371cb439387091586373495492a68c4b206c41e86249c4b1b142ee4dcd9e0e164c6e94ac39b9a2b0c95782b31d8137a62fe8bdc9b9b2b0c6e685951b8d37366e68ac30e4e1cb438492a91d912c1e1838b069b9b2b0c59386231dbd369617086189587159c6f492af05660a745618d151b4a023414786171f52372c2058dcc958737a456192af0ace1cb4130820f251a0acc15a8d3b1c4a023405980b7051e4ac6065929f83ce03da946c29d05660ad42b38e4924ba34ea6ebcdd70826345a91ac81f1dd937a656185bd0ace1cdc959929f0b2a374c68a82991b5e0234147861705c23ea41368de9251a37bc94a8de50c4648d294fd2b30e5a1c9c3848ef525624a7a95cc08d01654ade3118deea56b005c03b52b3964e4ac63118f24a55b06e40e280eea557042c1934e25870645040b480b69b332cac1c68b1895872b0c712861d2556091c59382b3053a36648e88da4a5572b2c91dc2b31b9138965618de09c37010c913923b00d52cf60f3819c95871cb439385950e122b0c3118e1b2302091c12892ab05662da47128b3ca557159c2b28419081633b470c8d3b255a3bb28c0d2b11595386e56186230e5a1c9c2ca87091dea4a7c5934ac38e5a1c9c2ca87092556187470d82b315862da459e82471c4b1bac8c08e249c374aac30e872d0e4e165438492af056a4ac41238e1b23a240e469052b18bfa2c22957c61d164d4ab685e861720054aae39687270b2a1c249538f0125530c1c94f52a7964e0c2c56152a5826a40ba951c05307b94a861c98b08a30315a42b3872d23a246041c18339021e0c9a94fc39317b9345668a82b30562347a68acd15056a374a8e8c5670aca474294ec03f04214a6e0f380eea4a303f49284b3d96d20e3459e51d185c208e400b828ea3031cb41bf838105c2024c147517b8ad2159419c87c900320caa387c1f90e1d437622b90dc9d5b460c756516ba08a45ea880c1df220144660fe911890e315f44384fc58b0a47426a8c0331f891fc622187f09a3b34746a84773888a1dca279c1d922d505662798158a13f13cc84f50fb818a43ea17cc15b05f1450e3a38fb69e1f04fc78748ab8d2e22aa7edc02f1fb51e8e12487a2a21f1a3c8c050198736443a5e3c1e92285216e0f48bc683e71b8442d408783e6021a426c1ef10993e4601c90188a8315047c852999cb60b4c71452978372071407a4e278b3e1684713529587c63752949c1fd03f64a461d1928f875205841c2484989162122946c56d0ad6159401a8053016e02cc1f080ed01d6402a945c4d508094a26844828a825b3e940965287806e04aa942c5a90b561ce2941c2690b2609ba940c27f23e549fe046808905d540661329018a4fb058c272527b8ae615ac2ea527980b60f6a8c2c019027a461293bc5e9080d49d6133807aa4e716c41ee527180ae0742787c22d069d33de0f380c903a133c66788cf707ce3c3a67bccf119e60f8c67b4cf199e23c3c1f48f0a9e1f3c3c791526f81fa3f1a936c5a104453c3e1f483e51e1d422e132908aa4d7191c19452698a8a03340e8516383ba052a455c49122c522a645488ab0b0126260eb81e103ba2622933cef1081e3bb2932c38b150d498e2f880970a3e101286ec607017e1f543e987710fe620f486e80e6a4c3183c2c04fef8e9e3fba92fc09509b2101292ec08d0521496e393872d0e0d40262a09008a4b307ac07a415982b207640bf4bd183ae2f4292bc74722bd4956740830b24a720843eb8fea909300cc42452518c6a0c5a88dc74703be446c8b4524f8c8619d27e3c0331f8e081a8fad1f515554936401884ea497165412a82169b731d1c6dc524984c201e2813c1ef109a409c043524784fe45ca922c569042d47fe2ca91fea4872c1421d8afca48300e4911523fa31e081a91ec25b1a2148ee7cc8766a4730234147476d8eda1f9291bc339064947be2c4824d23dd073e24c852a8383073c0e080f6a46b10746025233833204a2918c327070948be1698314a45b007c096522b820e0492914c0310b120ab41268204a44f1684021824904453f6e2c48fdaa44b16241024ffb83ca1d3c7fd83b8a447014403c52218c86487e0838328a43b0984851521b80723e5a424c63310923f2a90cc4850981485e83186a28a9b04d40ef87412106153290ac2c5241d484e2a1854524011d661c283a48187190c19440c18182030c3ac521190a6) (ReplayFast.packedGroup 6 0x50c7c983df011e10aa108c567247215a439687271b924afc1084e4581d603b401a87310e4e1b1c2b587370e6a4b6494681d1011a3e546d6c727098e13142ab92c71b4f066c1d44d1f84ae0c0c01a8d1f006a4ae41734d0f9026083c7cd8d0f1f72367a561c7491a19204e1078f9b10262b0a6cfcd131b8d2b0e079920d06064a0c170829b0b26367a409c20f1f36206c68792831026164c561902506052b0e1708da6902709c42ca803d250615a42b38ac32472204a6d4cf871dbe187476e4d9f9faa33c402e92730c2e0c0e18383029a3b016411d4d0f9036083c7ff8dbe960f0c0458348139db20a74722429b9a1e0a6a107c20f25e6204a68cd2cf01e934360ee90e89027083c6cf88130aca01c47cd8cd91b52347468d8583047e096c68692b71b5a0f8c68c83dd0c2e4a5c39b912924d24c460f592dd888e4c126d6c5a1261617341798617105649cc7cc8d19009249b26d4c81b041e336440980eb01da367c039825b1f36159c2b28737262218649859239261236b41f18da922524b72988c56b0e6e1cd496c928d03a202347ca872726223f7c2ab5311a5d6131a6d3cda71bc136a66d4829d1bc93f561838fd49027083c6cf881b1f36096c2b288129a2f345c6f0481399b24adc1818fd50c2e204c68e8d1b07c64a8c68c4813a5b24ad439b8735006a204c88a52ef809e12d268bc2b51a2d367e6cf835a9a33346415a8de49b3f083c35e8cd90b2d34366cf82b51a19483618392ee9a3f033c0594d1b9bde0ad468d4cd984c23ee2107cf9b041e347c66c920d204b159c0799239204a369e14e8da6a6170c1c985520d9036347c66c8e2504ba174c2b3873124194bfe827800d25fd4c366158c231542142c9645243860e4c326f9c3072485336668f820f1f36206c66c8df2a6170bcc5be4cd98ace09b498580f3060e15943968cd90c3248e406680f70372079c2cb86bd07423de41c24cd9a5a2185c66c8c05086a308a987c16d070942863968727160a3d843a781e50faa20742a784eb0a02141c57f90a116114b7e2fe8c2a9be7083c96f4dad9b5a37ca986c30105e62b6a983c05d0471490e1808afa9b5f490c57d4d1f841e4c1c7cd429b9b5e0a6c68f4dad853a36b296bc0b3244f033c96b40df8b42489c06f85cc9a1f0ad414e8d0ea61737bc98482b505c248e468d48638e92077443153099bde0a746d55307860e0c0c30b8fd51bb24c06182843313c9336630b826d04520b849398cd599b20a746d68dab07d2335297cd2c914c14b9e9648bd4a58f1cb439392c6a5b707a42aa92e6a5b3071496d82e6a253016c25783de85eb0dac194420f841e4c0440d8f9b25a2164c977830304aa3f5417a8cf0a1f343e40e59128a1f31cdc39a873103a243e41a851b1860a274a17ac5950aca1cb439382f503d20ea42aa87069fab0c144ef42f183364b62108c3852361083e40d8f9b0b2a4c04108825505e2083c1c385670aca1cb43938fd50c32033407b81e707521c1c97c930585e62e1a97cc4eb2591405e1798b749fab03cc94692b1011a4bfa4cacbb117aa290c97c8bb886070c1417989c485e30e1c17842f59faa405a178c30513be27e44ca92f905e6279430b89c48423164c2b282112072003407982f5134a277c178930513890bd617a830315b62bec982c61707ba33c2977c3050602269270dc02d1c35405e30b87370e6a0f8480b801725dd4c0e30e8f249fab185c39b8735095e49cc00b80d31fa94c061838f9aa5ff02dc07952fd89824bee24084b4a5f3077421d8146a5ef01440278350a5eb1d1c0ef85509f373e6c59352dda5c649a296cc38507413e6e7cd92d925b94bce1338e24a5e304cc81752ef80b63f568448fd505cd4bb600692e28f571eac11152eb8d7a165a974c5f716914b6696c881b1f364af471282670ba609748128621070e159c2b2873101e64b446ce92cb247218646d580cd05a603dc58981d3028d4836965920ca5cf496c1d452d99f364ade96c92b6a5cb01741ee52e38116061c05b52dfa06a165a95bd2b71be54b6631092de99b337cc96c8cd8a5c30c344d752df8c3a37b295ac00f2569285617e8a14a5bb371c3108dc090c7218c69352d183d6159c2b286c125a1215e0168cd68fd31a8c3f48856a5b70dbc0499088a5b30f9c6f24f9b9f362c9a908c3b524221f42957cb611f3b07740a34f9b9f363e7431092af0b263b7295fc7370e6a0c9c192836b23a3042c0e84df583ca37d27cdc81b1f3a3e6c12a8261041e474434d92bea5af023417352bf8e624af417e92bf161547467cd861f0c420e1c8e852bfa57e483296ad0830aa1474606e835305fa2c5c50b8b0b0266077430b83b5028e2c743e88b25100a12ec58d8b210d0a0f2c2524fcd861a262a7cdc2110072004400690390e62267c1aa92ad1f3606ec0f383a123a20d447e6928d15830bf41858ac0a56707940a352afa55e3e769598f9ca3a3159439691d10f920e127cdcf9b25a7072c07752d181ee4b3e0668618a59b0f9c78852cb81964a3407b925d06d206ec90552c99d023fb47b041478e9e051a963c5210e0d4b0e17e8b0e95871cb4393822705c22b0c383819b07424b0c05b52c5861a26ea961c01f011648c2561c2e10e5a1cd4393873107460ea40b08191158621d2960d11b1641483694680cb01de0d640dd81e7241a0d4295fc56b0ace)) (q (ReplayFast.packedGroup 6 0x397414b8deea6430e4c3a1531f87263e72210c3cb0d0a108298dc4c7263613223a0c1350e8240ba98ec061205d37b679a83e31e2536766ce8deca63711ac31c4ded9bda09047145085a17a421298cc7b10f29367612682471b394b9667892e504d942562ca8f368def1cf432c86f69f130e1c84a429b9f120a6a98bc781070e1f441da5315870e4aca989c51f2165479603391e4a3c3478434f53118e8e15422a5d0830a954c060a18350a5ff04e425152eba44e422296eca8902362f1296dca6f02362c7a70dce1b25a91db653d811b17210f4e02283d30eda01aa5aec45316b91c661808b2688431c6421052cf89ea0fc478b51d182ca47441c052cb94da04d45e652c3826629b25f0cf9d14da45741c4813114922f840f39144a3cf079c93451e5826a392c3bec77d029d43e6285839525913f7e08b849e969b07ac8168713244e02da589c44d16262d0c30b843d1699392e09a8e4a8c4b170c0f286249f731d1c6d64e4b87961a042524a4994922fac54783911f3936b60ef87c49a731d2c2a84b338a2e139a597c26d044e0d641384b1596662cbc22092b29583170c88a43038606479223fc47f24862b0417b8b14990b4b0c5a24b5d8b8618925acc30714a5083e18382f3147105468f38c84828f2d742b6820f02a23ee40a382ab055e0a5c1568b591a72352412d928d00e607fc2b6856b0ace03b4046925d0cfa059487c81a906b134e60ff8d3904da0b847294d3981e609742b385d30e624b2c77a4b5d96ba051c2b6820f1f720abc14b85670aca18649858d39055a033407a93111a9d34e62b392391ca52d665ae856d041e051c1568297055e0aac0ff8fb902a22d6472592db03fe4b7406585910ba6097c975928d1a7207ac039856d0ad6159c39b872d0e6a023492e867d02ca07440858f951b5a0e02725c7270ada3ee41078147052e0abc15581510ace159439b8619260a033496781eb0aae01cc07a92390fd23f7c7254b598ada2d7410781470556151c9758b58a5b74b6c13552eb8c2e265296ec26925b70b847234b598ada083c0a3930b055a0a5c1578d390ace111c5ac52cf8ace394c91c80f296bb0c1c0a34b59a472397259fc37503a118963a586250aa11bde28686f6961f141c5ac4a6d8e9e40ba0a3c147164d285608781d08fd3033459f4147963615b4587820f03fe11240d4856d1f7205440a38b0f0e9a096c2b28b5d142a28ac5368617251a4a8c2e180610e620d649678a230d021fa48384b5d8ada3ee40a88147161e4aa41ac85650c2e4a8c12d928d00c21cc4967861725b618742e18b5116ba0f2c7a052db83ba1d3406e8fc116414b460998b16a59f096c2b6856b0c72050c1a881131a4a0a1c33e50258e96114c8174b3f8116023c934912908552c3e81282fd161e185c59f84371da140962248ed09eff3dfc69a46ef8dde1bac7724a6d942a185c50f4147964e15b47dc8151041e03cc9688a6d028e3b42536ca6d087a114c5a68617161b0bf45894a6d9686110459f86172585088e0b681650901051e536825d047e159c2b2872d25a2088c30c9239019a03dc0dc81e705fa051c58942238b060b4430b922725624bfc679802f040a1e4c7cc822294db0bf406d85670aca1cb496890250c3248e458980cd01ee06e40f3814794da07940a3838707160e0c586502583fe09b411f85670b06185c11482e124e640947ad8d011e824afe0178fdb07ce01143b4520d829e3ef434f51e790563e647cd51db85a638aa8dac143069d452e24c9232a22b1d147db50e9a3b61e4a850c01900ed26c618689b0887f274c21f8bb89b3f367c59f8445135d20ce1ce870a905f46d43cb4003905e20cc002879d00060812812c61d19fe396c01782050f26001404390031e913ee61078efb1f720abc18186171faa4c047924fb9860e3bea7cdc5a723cd3bee95e8b269b3f115c21e89b085eb043c17a415182a2083c9538d19855e0ab46a44acb83ae0e543a1447fa4862b0456541a98d8a4baa0a8d2a70602206c6cf92a72486185c1078297055e0aac2b3847f1df6400c0a88d1925a1054639681a902a2061c0cd8b0909ce2c0c27d8ee29df70c1c953447f83d6490c06586170ace1cdc39687351c9649741838afd20063bec1f88b0302da139c274838103a21454255847e9b3f4a9c180820f254e490c183861705562bf458284352141346601a914b016d0546065856b0aca1cdc39a81e70142029c0c3839d03a2054468c4d1d83d61c9c2ab4d199a3a4222687c033040906a6065856b03ce0284053835502a31cdc39a8f93228a0744844815d046200a20a6c151035205324cfc1ad02f9088e4cf862119f2388c1118f10933f3c2c70e8cf3044701142d38222903748344cf8acb061226e2409c3dd01a60b9a108d30700ba185c939420f9a1e204c1078f9b1036084468c8d9e9b470c1c6144d378942131a68cc5950b26368c0388d370ace15948168d189a6f34dc6d487310e4e1b1c39681bb03ce07ac1d487071f72185c96e930a9f7315941ee8e458992131c24784b49b47165412b803906064b6439b87351a6e4454181861725b6278a69bcd37056a3b7a108cd0f1026083c7cd881b042236fa68fc29d1b45084601a856b0ace15942ca859304ae347c03880eb01da391430c8211030e022c1d08dc982ca19f2108c56b0aca1cdc39a81d10422) (ReplayFast.packedGroup 6 0x392c1e588090fae0ed41598f108b8312dc1c981dd0e861f4442988050e922ec45e68681026a129435183e71a1916fe4a7895f1c9612dc4ba4335828e04e470d8eb1060226c437b8bdd0e9207741c987430fa21f3c4298847066a19641b087170a1a1bca19ac39303ba1d0c3e888530f8220143c087cd0e921c4430886150c2e18043988c0d12de25b4617896b1c96411429e8c410c62446c5f3868302664aec19a88232312458c2df85c10d951bde0ee8b0915fe4a843a187cf108e460437b4a498bfa10cc79248dd9c36018c5ea47a5886e0fc47a547a18e7a1e820b8cb8f02e22e4a3d0c1d5023619645b1406380c6084e70d8a4280c7018c06e4119a10212d2031c139028e3ac470d8119047e084c03184470c2e10d460240638e22032c16887350c024a7c03186312089018e06d92c70a8e018a109c1191c363ac438881471362151c30886150c2e1cc41098bb10876257c58a90448ebf04d456142138232051c4d88eb11c36184430a86170e6247dc3d0911b24c1046670d821280c7018c52488dd17c1018e0ef93111032214c3a385370d0645746d692bb0d3e018c93685c10f4a4c7c08c875ea58f1f145f2529f8a8e3e745f0839100c24a7c461526180c24b2a109c1470a8e185c1ad821324c22652758c1392362386e18381388f8b077c988881910a61d1c09987c51c3645726b1cd131d61286615782971ac51ef628e8a188d9703f436587bc8f43032c07b80f303761e82930c13905660aac6e351f7828e47dc388904524c204e295ec307130549861838916a42f4c443409216a3ef04e40a39261208a47dc09c5261860e0c1444a51f7860e0c1444b48cb860e0c04465513583f607e40fe9134a3cb07f41a8517d826a29b2871c5a90bb137b66f68f26a0e310cc78a50638ae215dc30c5025826a1a040ee8749072a1d0c68687d1100a214c8fb480d8a7a0be4368880c829707540a583b49f7b2c741f88b229cbb050c262485583ba1d24396872702662d8c8b1865110a9367e08d81dd072a14443a1814b8fa21f543c0878902952d8e099868323c12d6e87c8b6296a3146c7fb413982722c9a5a6c34d069604fc11c4b4b839603da59cc1cb01e923ae0ef931120c61d1c4754b3783d626d401d807301e52c4e2bc8618962300ec0924a1f83f207f41a5499f8bd648e2414c72d0e4e1c220a5c99f029520364068828827304e495449b18b521752470c2fd1621237e309926091bb018494f44cf899e107a459c1db23c90d8639e86590d3d04e6593813911be12f446f813906c222ca46dc015004602da459c6150c2e12ec50f8a1d07b2288c21e8e5c86c34a9c09c89b10e22237c3088615028e1cb43938b1b1626112447088b30a4a1c1c33283609167185430b84bb07b207ac38880cb0e6e1cb439a87271166199438486c101ea01c403992e3016e2d340e8801f044e0512459c6110c2a185c46d88dd0b020f2c00a88b3136a046c6be48e18c2212ec30b88e116964114332925b0a2e0ffc5d98b5a962704e446f84bb16362c8430b861507b2185c58983cb16392c4e6e88f10936b1cdc39a812c936304e446f8617136218549708d9f09760f6472e89b4943311c493e48e98a42155a46fc8df168e185c5a8843d028e18542ea93031e45237e30a81470baa2c6c2e184491e4523567de9162913f446c2624855a62e1c22312d17d258d05c60b88e4a86c3234c467858082732c9450b8361257a1c44065874b05a22c6c58992a70c22185430b814703be34e440c8781100a18940998855205e458c030929f113e4b6c59086670271227e065929f09724b6a42ac13311b6160487188e1097240bc8b188df00c2046c94f88b28c4b1c443a58625208a2c5c06586110e62089c1a9928d069e21541a58131063a497498e80ee8c4b0f1c1e1801511aa18e4113835311c204d47cb826900c240921b0d2bd0e960b4458d8b13254e184430a8617028e1cc40f28d3910321f9c429862506c22cdc51543618baa227c50c83612236287c51580611446170c838462585a22c6c58981e51a722064429874b0c2e23a431280dd166f170c95d48e9828e185c30a861116361d2c95e871105a22c4c0f28d391032201442988e90baa4a9c3988b15a236131a312c1e51a722064429872d0e4e180459b8b150b8618941c386a10ca21bac59c48e991b623a42c08e4b0b864aec1e383c311c218e446a511b844e0d840a192a306a2446c31c515f844e0d4c8da47a1844e0d44946831d24b90d86065822704da40dc7cb80ef001e06ec844831d06a10466341813303ba206440a88210f021f0442988230fae052c0a78337066a4aec1da811900860d8493687a106312ce63848b38936b0c344da4e1b9c364aea88dc1fd078e19342c04aed844e2152475cdad22ba2bb495d489f913a227c2c048e991d223ac2c048db91b2236c2c048dd91ba237c2c05083831202da251c03500f104e634281390e5a1cc440287c1094541860ef811b21064182401c1352236457c24592d482e31a044018170a10311b4264471183f607e494646a5a5b6285a251c4a321021174188864e8d431a9438886a0a6531c1433b53098d021a8a6f7cdef26114c9e1c686cf0cb21bca06cc0d903a14c961ce8708a647024414747ed85f21fb487d4def855e37ba210c11b14e903160628139084139761e58f0a9bdf)))) (q (q (q (ReplayFast.packedGroup 6 0x3e4c1a84669859e422c1308ec90c3a3b1a2a5c74d0769053603187cf16720464030873101ba152c5478d03029a28dc504850925f1053639687270b823dc43e88781029a4b744b592c909d63ac458187070cd2237c4ca4d038e62018c08c87cf01ba152c547872d0e4e0e1c384870b166e25ac27580611d0220643c0814d092e4b72547ca89151e340c51b4a8f80c22b0c0988133151e29dc16582cf074a0da47c44a7784c2095c1a7454b81ba1d1453b8a3710e207942e184530aa220843eb8f4b1be20e1c2a54f4b83ca392c7b84a7781ba29dc6f883871e9625aa7c4c34d04b60d427a5cf9d0c46152a70dc093185d37c639687270e1237c43854a778232018c3e7896b16fe0b3c1c38a7696ff422c1308da894ef3e7417e92c908a62dfc2858a768c332c4c30c85b304d51f3e08c8eb100c6028c05587cf03ee422c13082c5058219f47a581651c353d2e39683831c3736a44d8ca331d811f3e08c8eb100c6028c03887cf1362070c5c48e1b0e620d3437b826a9c37046403180a31d6226c45c481c30e62096c9054b8983fa043c33e49b180c6046405180ed01d63ac44d882c30f9e02ac03987370e5a1cd439381d11c362e242ab835902860cec26283850a420e925c4c11900e6018c0518eb10f9e1cdc075873501da07445c48e1a9dff15d42bd86189c3747c41358f93189d2e2639b811901d61cd407681d1098e050c1ac49b185923bfc0fd867c8f9f046475880eb01da018c05180ab013201cc39b872d0e6a1c9c39885bd250a26c4133825f16262e242b3856d0aae19f42758eff070e3d2c0e8834f02a603742e0878702fe386c3418a7a8f0f1e1c3e78f718e920ed27a5cf952252131421585151ff13ac61e18eb09713046407580ed00c6028c05587370e6a26c493d8c050ada19f477f83871e9607440b28b889e9704f42634eff8e6e1cb439a82c923a230ba6abc4472565340e50490f914c53406099833297df3c0430e8efe97d7355c2744a8f97de2a3c87c8bea99ff33fc311861d1a0133fe67f86211a053c3e32183269d630f144f28e5f819a10aa725c2fd1491386e3a492109aaf139c23985329aa7032402f4cdb8e5a0b0c1c08c2e99ab167c7e24c65805e3f82630c02f0ed20802627c0590ded30be2f58292984b3de41364c058b2226c25f3c1e7015603ba5f0c5b107b12c1e0dd92d2827f032409f805e946315945834119823207ac39b8b4b0c4a49a407b80c924e62c4c500ccf1232d21c617e8a308b83075c0ee8a0905fa280208cc0630e62131c26480f30146170430780cd02322d2c21584b508d6101208cc5c10c1e184c08c806301e6028c05480ab0992131c39683c3084644a41eb84a70c4a13a443889b10b2215b40148be10e5a1c9c1648709052614bc5f3838097c326c42c8872d09d2132403182c317c20e6c1c2852f17cf041c24f4be1870e2e263968727074a1c1c27592c912d52cde52182fd145d21c6396873104da09c40fc86f700520ce408a8fbb0c9e165c46f45c18232018c07980ab0992131c39889e516262cdc136856f0af617ac5a5821b05924b941c388710b82391425a925b08de4394116930d1ee22f9a438c05d24e5046603180f3014602a4263873103ee08344d88b890c26183c5a5811907860f5c46f8be104de21c437b4be1841a2f841ac41198e6204625c4c06301e6083481e89b1058207dc05180a9098e1cb4398906313ca3e543128383180a33c425a8d25171236a45d84c058e6249cc02e801904de0ca45c44a61850a0e9251bca3714c1046625a8119078e237a51bc2fd146d2f9e9598be314a2218c61248719e1e21c25f0cb8917bb07f42c0831f21c92d2e0dd8b4a971f0b2c167839905252e261ac825506a12de6092849e96c708342cb4b3983f607dc1654b378c322c4c59b4abd820e2af259bc5b304d92c5651992b296271cdc39687350e4e4a144d88b078ace1862544cbdd072a2a2255ecabd22e9152e9648f6109d61f4492d88530a952c0e338925a88eb1cb4398857d0c9e11d40144abd8afa0c9a524ca75072a2de2519ca8907162e824f2c57316251bde39b872d0e6a1c9c37b49758bd2100a4b6cc6105fa2e224b5cbd512330bf45b948dd811602240e8405780ae0f72465c08b2105227e2f5828e90ab335414b82af1cbe395c1f38cda9013024c0e846f78b6e08f2379c181016d1b2e2198a328c4b06e448c45c1a2ce131a2dfc1c50709018e70d8063202e04e22a5c6510d4114960dd8b38866b14142a542139aa60a746ab414b8bd60a32031c2130c2e1cb43938e1b066a018c38888dd0296189429089830b7e1c2c0ee87491f1220220a5c14700c60cd446e87111c36184430b813902964af45838c4f208a1704292925b0c82150461e8c5d07fe4b3a2e0c617187a30a42198c4f01962af459b8ba28297386c0a38063066a237438881390e9217043658bc50de61c4c0a546f39362184430a86170e62227a0a5c14b151e4b7442a414b8e92052a365d04512de052c46185250cf2496a2e0c30111962bfc822814b14d6149492d90350c823b542a084f51605052e1c8811b0a1e052a031ce1b0c2e04e419a80630b820c144f28fd508661c4c79280b5056a350a2e0c30513f10cd670d8139066a31946148617149230f219ac1391c3623740ee86150c2e1d2419a85c1187e30ac25b83d918ae) (ReplayFast.packedGroup 6 0xc145b35335963e0e245ce49b393da0c1c4d953338b861a8a998cb1b07262ed28d8c30723614cbe2b88056a5a74b4c7484dfd9ce637f46d8483b907618b2996c5ed07fd4cae1858607087a18b298fc66d263b149c38653178e2611344fa50d19ee639fa1d9c74d21a20eca989c5ad0bb1414612e8e2494d71d2c0ec9050835f06bc20f4a6594ca0bf453553118b5247aa65eccbd167a14ca78dc17502f2359a5c3c3c31e352bce579838b14d12afe1c68abe95b32e1c56c50b7a16e3b5a424c58f10913f462c58fd085430a6c1504da58bd63692474c75311d12cce36b8b32a2bf1a348af50df8c1a437a8c2c68f23091ef636d87bca61b1b5c98951b58d2e46d2983c5b9260d443e09e910ea2730e7489c52ef80a64bba800c035200108462d9821090df21bc1a780350a4937f61218dfca0031c4c05b4f1b8b6216026a0d0011e3610642058d40a58f3b6490bced1083234d27c5c617078a4b1c4ba4da188163b3a3d3c011003201e2204c4091d150a866d092171f160a84699425384a61e9c3e852f98bd20ffa78dcd49081a3c6a963c02120892be657d844d15f136766ce92c68037004c00d807896fb014c9394ad395a60c2c17b8b7ca5cb112458252e18892312a61dc449088e10cc61d43b1829e41d41d852db8b62108c951506b8e5a1cc425a81c309c92a9e27e850918852a5e5538a969bb741ac6ed92db04863cac79a52db9aaa35641218d86a3a347446b452d39ad2123474b52cb85ee0c2c5c252c79b6e3a8c1218e02a57b0bdc5c149b5893226d254bca97086e2a82950c1eb01e14a7e06580ee970f0bdc1858b8695e317ac1664a0d94260bf45064acf959e0bf4578508da11a44426d2c5b31b4949862e183f11e311da62c483e7008a1da290bcda105463e2a19ac1d902360cd2857d0af211b42343154aff83f607dc1644ad595aa0bf457f4c6184963182908c5890b1a3cca905c58f1d2d33d676d848b1da5334e6698cfb091633d28fbc4b50985474674b848b1d1d06de00881b69d1318cc3304ddb9bb635542458de299c33a3467083e51d1146fe75282a31c6d2b6658282fd15b146be7468e9307d233828c0cce11d260f9c7444ad395a60bf457d4af595f610dc57a5167a2a225248adc44d12994546223844912fd44ee3078ff91cbd424e6768ef307d23bba6a7c2e1113d1da60178769040d340e0fe8d02966f193459b4d1b8066334a156cd1b055e353c1568d1a9a5b36dc15d8d2c9c6338c4849511b853604e285cc40b1d1541de71982a31b693d8e74690771d2538c67b18e3b053e36ea154ce3105523a127b2c2a51eca38ea849ce311d0a0a8c6d94b3b8e9a424c85c4aa7889210cc5534a9195220e441c58b3a952329c41c48a90a1ab10dc87d50b79da20f8c766447da2b211f285ac013004202da841c44d1fdd420625a84c686af03f41ab462b8e9a18aa83bc3e31d11419e85a8feaa083079438bc74f216d189e3a68627211a42ba1b3c71706cd40d614080a30595281e0f281dd03ae281a7fec4c908de131a7f0c27f02c20e641c14d0d8e9a34327e2c27f07360b227cec72d02ca05341c24f83858640b27b8c1090c9d2fae0b38bea88e311c42994f07873e3ff270dc7471e0e495a39ac7370e6a17ac1498e1b012207427a5c51b0e0d205e32c8503102d1046820915b0822106c78d4ec789560512112cd250c71012602482249d63126426448398a2220e2725c08d059137d618682fb170927064f682fd138137c60f193109b93170c76e4d03829a00a2627c7370e6a313c83b823c97db041c5884b8b8e8e485a5bfd1f916212cde08984809607145c3834a8f806a01da50ac7491be927e60dc855693cb14c42ab49df87ae017a08cc119138f0c348d74669861a19a208cc119137b26f417e89d2937f26fc4ef496d92da0c344e3496d92da27e24e3c2fb170d26fe17e89be9387270c4e382fb1715270e4e389fa92db0bf44e1496b8026008405848718c46450a3e7c00d237d1b2e8fc83288cd30bec5be4619834612640ce4285a1e6080a0a6c7370e6a042c50a4119966e046430c80630f9e05340f38b3900e601c403087370e6a1c9c3988285146e49cc4f2911301ba19a436581d122ea155c29184c5096a042459e8387158604cc5cb466983ce04c443881cb0e6e1cd47c1819d0a462912142c1190c32018c3e7814d03ce018439886690b820a1453b896d232e25ac5dc8b97087645724b6c96d22764b0c5f646cb8e6e1cc49348a770509186630c811900c61f3c0a681e70cd22dfc14246698f9e149230cc063029a17060668d22829b053459b428580e60b2c16782850d9505360a687cf146e418c51886690b820e1c30c8a888b8304642e087cf029a19a429280dd00c21cc45618f7102661f443c08a8f14ee2e5a547c7cf146e04640398063059e0a145474871870e2b0a365c7370e6a30bc70d90668cd305343e78a370232037458981eb00c60bf433488710d96170c76b8261059617ac86a4669829a1f3c51b9063146219a430c838701ba04642e08f710fa21e04031839b16fe2a3e3e781eb0232018403187370e6a0b2c6178e1b018e4542334ce4b0f9e053451b811900c601cc33483a516fe0a124cac1691b91186639687270e121c2c2908678850b279459c8731059617ac1428369132a186251bc1eb019a03d24cac25b06b2)) (q (ReplayFast.packedGroup 6 0x436c63e468f8a76112c4cd850f1985116e25b853908c6311c52c8c090d1e018403390cd13d108de066842e80cb019429c853b08b608dc3da445b8a7614dc3ef423780ca14f429d82371802112461a423780ca08dc26a851508b6334426b85530a2e14642aa853b0f72109c3fa87f7980e112462047f5999a106465f8c73091631ec01d89b48f7314d429d842f039a033439c86ad0f721fd42258c190cb2305a3fac9f30cb227c23dccc070896279a11bc0650a7614dc3dc82370fbf304c2248c54846f136426b8065046e14d42aa85530fbe109421187f5225231a40e847f58a6a16b42da8c6b0e711f7e29a83d917c216b463547b980ca14e429d87b5982211a62248c5280cb11a40328ff926d51e362248c58812b0254202468f8e3e06ac0da87151f7d17ee257842503a1118e29e85390a6e30dc25b8c2c80cb135c11b80650a6a331c63484630aa612ec4df45f5802600940934583801e48b2231c52919a2019411b84d508c632fc2458c7b18d2331c26b84690a6a14dc1fd85fb0b0617d22fdd151129117d61e285f51f2a12d42d684231f5e17522c1c03b26d514a629e85370b05118e29487b50a3614dc2318c27184617dc66645f58b561a3c2c0446399a2135429487b5197e118c3ff8633078208dc663851b0972019429b84490baa25f46318599199a17ec2fa878c8f6b14dc32ad2e1181514a626b823700ca14d42a984bb198e31a44df446988d20fe411b80650a7a14dc29485839876300a294c56f0ca911a6666856f08d208dc03285830a52195625d85d5198d14a629c85370a5214ac20c85f908a24c5c63980ab16bd160e29c8537096e112460d44698a7214dc62c845b0ade019425d85d488b7331c11bccd10a7214d429b8ccd0c3608dc9b98c690816106465a8c73011e11a465f845b0caa12b42c185ed0bd21ce42a989e307f2306c22589f48b0712bc0478c690a6a400c7fc842509b207440c980b501624d9414a803d18de320c1f485831921195665a808f08d232fc29d85370caa3fe43da851518a91ed629d853718aa14ec28c936d18f6122c62046558a7a14ec29b856f0caa0fe41f08c330a321f3a32ac5390a76314a234c4a7091e1354945857708f5116e30d845b032e32ac63d884509164dba22dc0db0a7a14dc23488010ff61e743da87f508b60fa46378053006a42446488295109a01e4641823f04ae0b041878c8705a632322e4c053151d08de6669377046e0f3e1f18cae846f32bc666861b081633442c3853d0a6e0ef42cf83cf0fc21f7c3ad87b9106a1ff43fb882b08b6172420c80db0caa32fc65a8c73011e08da32ac587091e32d463984d5237a2cdc7e885e1193219540fa8562815f00f4057477b807249222c1c53d0a6e038c9ae8fda80cb159c668853d0a6e31149b98ccd0832102c6398cb5237a32fc23488010ff61fe43bd879d0fea21142c18cc70b26320c032936308b5160e6689373199a10646398567081632d48de8cbf011e11a43fc884519561fec3fa8c450a7a14dc2de861b0b2e116c01e91e8846f32ac23180b109164dd2032c0db0ace160c04791bd197e32ac05880b5005600d411b8295040a01946375377882a330a9bac03b18f54dce6619371882a33325f6c19517d94dbe3fc8462a6db00ec8fc81269fa314e460444638a7214ec3198462988b3f4466383e3195e0fa46378c4526d731cc20c8ccc988b15948dc92a300a631a42b6856b188a2a3c06680a103ce4432622c0350aca46e42538cbf2546014c8948c690ada15ac29c85350a6e47040769369192223743118029020a059c63d8c59091612dc622536981da49a29b2c0351ff2109404784d903a203b40584fd18ace333420c8415081631cc6618cb5237a32fc23487f9108a4d94655c197033631ec7e88caaa6cb159c8de8cbf08d220043ce8ccd0b26320c9b2884d909a41cc63d4237805600ec63d848b046d11a631985390a7611a423180fb01fe12147b38c7aa6cf023c0145365855e32429b1c62119210f3e29e853b079d4d8601c8078a6bf0424014535d88b61fdc3cb43178c760c5a892c019045a0c8a252cd39224a12922a7c74b0a9d426e0f2909a8297052c8e9882ca6b7199433588dea6b30eb43468738a6af076c0328fc0a26f025c89b535180ba4d429aac68b0d8d134e00884d2a6a7004c01080b29edb3db411e53518b720f729a7c37122614d363238324a6932ed49a48ba8a323163c8c8534b923e24249a4c65901b9191632486450e714d1e06782eaa68b16bc11d53438c7e18f439c534184b601ea994c6bb26514cfe36c8384a67b3fe437085f10705419e090812320d91dbe3a681e508a6419a344c6890d0e1602073c1e10ede039a899c30d222141d60ed91329beb41d488849a58e96269256dc7510e0d18b638e862c934b078c22c855089670084202406f8966016c1ef406d80de000403649a193422b6c17d89a4938337d44e043b38c0e0eca5f0c3d917c2271e2da8738937f4a142ea46698cd226fa4dec9c71379268618682fd13414cee39d82ed0c2e2f8299cd183005241b402882ec9e573cd47958d869c2f090470b533783f20bba7eacfd5266e272c21e89cca66f115c2228ba69fab10fc5d8483b83c242ba1dbc1e1076d1a762e1860910761a725b3c5af0ba926ce4d9830d060a2d524d7cfd5135e0c345a249fb93f6) (ReplayFast.packedGroup 6 0x17746e44851978a0c344e7484d849e4afa423c30b061a269a2edc5710ad2176a41ccfa91a8120260a186971f9e0d44113835a8fff38bc730835f1cd110b60f5808f085a1cdc30987e88fef079c0d047f5806e4d7a316c7450fa21f4c429883d0c5a1a8a3efc2490d451f6e2b285710cf51ed63ed90fa8f570a2c04888088f1b33d46ba478b966e18e220bc417082a352218bc101062d1d962c482028e433ccc20c8f228e3f3bcc77783e31dd51c6e2e885d30b011c562ba856d0ba91a3e2c48ed68cab15bc2b385d48c1b07ec99b45a58d1a0d32294c72d070102163a4813511aa4c22040d1090339000e11a83ab075e323c32a868f1916183438d8c710106325c38f871518da091400182c519520d7c56882631935000e64782350e3e1c54636824500861c6c0418c9718e2332c3478c8b0bca183432a829518d20eac1d78c81023e0b242c68003005e0654294820508b60e9404280810f2616942d186e7000a3e642ff8279043e187c1b2832f0e4229d40eb87648e3f323c347860d19960ebc662861d16e91c5638a8c9b04ce1a3c647860d075e2b3238acc8f046a090412387148e37332c20c8cb68e2b32048458cc48d1f332c1d783ab23a632cc2058cb68cab332c1d5868f1a7e46cc32a8cb28d1f332c6478c8b0c1a0a741d78b0a8cdf007c00781248a53322c11a860d048214a232ac41318e1183611a82d3191517ee7d29286818b183406245cf9e36341c0bb8d288ab7127c26045598b1e48fc744454f807647b229ac44d0a9d059e0b381148a5314a42ad85590f5609ea294c20508b61e4c2af800504f5118e2c4824f1fb643cc2e7445ba1d208121ebd30701ae4d421e7c9a51fda44ca0ecc16303d214640d041b58cde199c2c041ab875e185439c414f83b234c2032c53b0e2a06d40d585390a7a1c7c0328651029e116c1e78c3108c612ec52a8c3907ae1e3455243d78a7a0f3c0a7853908b614ec61884bb096e0f5c03244b18b5a0f621ebc7130ced0f3e9b9845b029e019429e853b07ae12ec35c8c01079e480425843d788b6145c28a83d682d705ac4c944b3806a4d9a22dc529029f4dcc0328497029d109e04e8636829f053c03286b50aa61322212c801085d053e29b8425029e01949b984970ca910960329373092e10940a7853b0fed10969b98065092e053c21385390976311c6048a5900ca194438f81ab036a1c54212845a884f12ec9b9842700c910961f4920c836305b43718380829f053c3ff814f084a2f1c0d8814f00ca121429a84c50d521ae41e784b1237215942b886130cf61b5c28b8739037e155a0d8c0650ca21c6c0d881ab0e2a14ec54d8a4d023612cc3ef8c190a2e1a3a259c3950bf511a62d691b8884b053c29c853b182214e40a7853b08d1053e0a78425019a14e442644b18966331a212c14f037a121403284250976155c213c5170ced1096213814f084a12c421483f9078a1a4c0e6853500ca4d0c06680650a6e1fd42c08591079e27742288c2289631cac258897c884b07340e585350e721e2c21287b48f1712d426d8428884f053c21387b489670fa4637414f8966053c03287b50f161aa435c88390a6a4dc4634873909ae330a41cc53708460f3c611899b19991e2e24284c9096712ec2428065096619da2fdc5110f1620e2259c5fb00ca053c25d8bc70ca21c7c0d581b50e2a145c3dc855722fe06e47da84a7085e12cc423845115421e3452948479332263c3c6c11b23c117ee0a784bb0f1a17ec28b855722fe06e47da84a7085e12cc614845113c117ee25d85fa8f1b12ec3dc85fb890a0f5e33b8064829f1ed41e2814f090a019429c853707ae12042538025085e237c2c883cf1836307425d85fb149d0f5e0a785390f1a25241eb8a4f0bf630723d0c5910ce517ee29c8c1f090a0194328871f0e3606ac0da871523c21a7c08d8851153a211c0f487130aae19cc61084eb0b22266c37843d78f1a12cc21783d507ad12ce0328423180a0f3e1e78cc687af12140a7878d00ca12cc1eb91a5198d0f5e21784ad0a6a0eb439c85ed07ae25241f48cbf18de26d404a85fa896710bc1eb89490f1a12cc1f48cbf18de1e844dac55503d6330c03b8489006e31ea3d0c42f095a14d463487390bda12bc0a780650a72155c37c8ccd0dca186c8a28a5f18ba2ad45f487a118bd12ce21784ad029e019429a8c69198e1ce42f683c50b2212ca4cec5910ba9252624284c90f1b14e429b84bb0f19053e03285390a6a1ed45d6814f0d7a1ae46338ca726860f8c2118ca0829f14e45d6814f0a72112462e414f8e2a06d40d585390e3e01945d68651029e47842248a5e829f14e45d68577090a13240a78ff9146e25220a7c117090a046c03286510e3e14e40d581b50e2a1a7c42c8783029e41d403083e9136a26747fc92a0936b07a42ab8ff91f02331c64e93290339266e30d8cc68ef31de4607499382ce00a24bec1c5084a13a2078c1e701e112ce25985809293112c4c9484d9292213460e4949889611244fb484d88a2276a3c6c78d183520ae214842b0e6220060e584b48fff14ec29b8bca8ff705b486547f59292112c44847df8f7214ec60c844918ad1ee63a9851713f22cca032c0650f6b32d42058ccc8dbf1b6c36f858080cb4dc40328cc28d1f121429c853b098a1d542ab917f03d21a3c60889d915360fec04e850f18ea))) (q (q (ReplayFast.packedGroup 6 0x46e484b80d70c2e15a480981430292219c3d3832920a20d320a4c81b00f217742d691b904f63d7484b90130fce035c5eb8617262645342b38291028616f455f83af2426014c1e484bb09460dec0a4830b079209ec55f80790b7a4c4c2ee85ad23723d7484b90130fce035c5eb8617229a159c1488053242612ec25183af02860dec38c814993260524575437ba4d22ad41bd86af0699052603081d30292266456441499536114c156407984f6014c503807b0e763e3c13d88d5202a202446a935100a6484c13d873b04223e3c5eb88c9094628dc03c8037229a2afc55483af0d861ce42f783cf05224d3c1bd8b3d02910f3e9a8873b00a60f5c2518a37157e2aa4691814980c22ba45078aeb02920f3a4c9cdf31589235610883d726a21cec7c7814304f60ebc5689269105a079c7e780530786484c5eb88c9094628dc3d3914d0b722afc46a899320862b3e1d282ce93270ebc18e837720b61ce456b875691ab3f3c0fc89930992235418e8acf20b523561948b5111a92b4602984a3252d2afe0299360955b425c93982ec95530c2c55483d700f6014c25180f50786484c13d8aa907ae4d442dc82111f1e232439d814300f6014c2518079006e129c55f84b915ba28dc3d381f9075e079c5568fcf1326030c3c68ad11895264e3a8899326a92ab613d8aa926a208441eb807b0786484c2dc8f8f11921cec0a18053094601e401b84a7157e12e456e81e7146e07e41d786bd155a06a48114aad874a32f45564add97ae0ebc1448add03a22ad41bd8cc10b492b7651b81e715ba169435e86c30e723f9c36c852d155b2f545568ddd049a3caa56ec1f9063a0ddc2c0873915af1ad42cb4ad18f1a2ab662890f915592b3e3388596957f2aa439d8f8f04f620245548f8f06723b5c1268dbe955309ec0298a07a12e49cc17680cb00f509ee13d807a93e7191424048c98b6a1a5c8dc486f89de14242808aa884f709ec02984a306b64b1a3f3c5b50d1646e21f6d14d08050fae3f383ea84f7014c829827b08fe21bc2e086c50d7216b498991b92376159c2c984bb09722b6403c84a307da0b3c1cd8abf0f1a4b2a437c27b019a014c82992130946453407a81bf10de1af436186b1119212e41ef856f0b6220b439c840509ae136c24f48c990de09ec02984a3146e130435886c3019a03d40df847f00f200e400d87a7260e484c1aa897d1192183c01c847f13e60c741f649f383522e1a464c7390c8e2b42437c27b08fe170402984a3146e281c03c8039260e273443784a709722322437ca0d260e014c03083c907be27cc2da886f0d0a2b3a464d30700a601e401c89cd04f6033425180f5037e11fc2e08a3715b2006c82992130786130463c83d511922afc4c986c691931ad43a88abf1bb64b2a13dc053260e484c0308f5d04f648041ee9273097615c403c84a300722b5c361886f15b223246ce8add14192b5e3d384bb00c22b644648d9d141a2b5c4378adda5862b3a56bca0d08fe29b40998acf26b22b461aa897d06520ddc1b682c682932ba45758a0f0292299a55fca6521f22afa464cad915a610ec2298b8305ee36ba463c8c905fa231a566caeb05fa2b3255fcadd05fa2c2250ac13322c1036646e80d893fb27f450a89d293fb0c2c18689a286130c244fe4ab586862cfa552d2dd14852a7688481e703a203d40508f9295370c041838b04952b2a6c54a839517f92a6e1c58abe94d7425c4ba8a6a94ef159c8ef477d88023502342c685026a1df48704a6b9f520ba21fec0d107f9297e9088de10b0a377a52cc6650cd6160252acbd5089e274a527ca4f0c464c0a527cf230c423cca526cdc1055e3b7a50ac30915d527ee4fd8307258927e684b8fa893ef0e548d049f59ee62fba4f9cb0105fa2b5a4f8c28f051627a62f7838084f716d434583e0800f0a7416985e524da001c13d49e784c2462a390c7211a8d27862058f1893bb2fac29749db93b6366c1238dde93b709341208e20929315dc4a449c586160bdc18489c493b303340638402939b27346cb82471b8927361268e16936b49fc05b4583814a160a4d3ce4b059d09f6160923880130d7c004827c87fb0ff441649a581960bb24cdc077007209aa4ccc453177634e24c9d35b0cd6408a4c7c451225d21ae1c38d2110d63d9215ec387057a0aac68a42bd857a36ec15b8d3292fb1a5c9804949850621b246ac4050e3a472a26bc5ed09ae101238ed13717ae1002350c22705d91546340933288db11345354225844a3f3a0a5c28b01a2052a1f6c00f006a00e486143cf8e9e01841e7844d205d0f3e18582fd060e07941e7874f00c2151c098813312fa114c2a892b310320e1c3f3885311aa03742e18a1507da1a8433f871d079219445ae846d1c8a1bac3868b9891ab12e44a48ae488db1a5c0f2874f079e0c1c17e830b026204cc4be84530aa220543f58061220206cc31c88d5137a214403d89ab044e457c455846f08da3e2453b834f212e03741949275139a170c13f8dd90c0e107c6f690271cb523560f283cf060e0bf41858131026625f422988d50c720f1c34b83ad0e9e114c03085430a8e25247c480731c8a3ff40fe8d2522ea26540e880ed10c125f65718b1b16de272c5c680cb0d2e089c7c48fa105ce0bb413f8b7d044925260ee84b917862dc42a8915f10322e443c0910691ab2b9425c80dd06b6) (ReplayFast.packedGroup 6 0xbe40be83cd02b622e44c9827b12590be61e183c70c7205f41e686590afa15ac05f80230ce6242c17c890e884f1cf442f932685f30f1c22f8f2c84f71b3c0f2827a82fb008c1e183c702fa18e44bb815b118a0f3405f897105f2109c4bd84d108be203c40291691161109e01180bf12e2056c46282f907860f1c0be863912ee0f344c984271302258c3a384350a92206442988b103ca1d1c40142f989d62354404417d8046056c46284311302264c4bd83cd017e25c40be893105f2258c1f883c520e2254a17cc53909e20f0c1e283c712ca23f44c282f90e8a209c40384cd105625da218c54707a5109e011815b118a264c1e283c7195a02fc21884be85f318244c2417d878a0f1c36486d1195a25ea0adc38b079a056c275817d1efa15320bec02302de473a0adc38b02de056c01191ce82b70f1404ed2671de9008e0118a9b07a5008e2b983d30ea602fc011801507860f14389817d0aae45fc0de80b10856027445e88bb10f613d41f884391e8d027605f84fd02b6223c4aa809d087235320adc4fd02b505f632984cf09d60f4c389857302fa25940ad88c282fb133c47d84cf07a61c4c46184cf09d615cc21383cc82b70e2c0eb83cd0e92056c1da87d50f121f2c0be82f90236229a213c38b0e92056c1e183c5084e397c4af87ed0866253a213c89710fe109a329c4cf017e25ba267c4eb07a61c4c2b983cd017e0f0c1e28745099e118432986010c0e10a44aa4461879a02fc1e183c708c1194e3688539004600541e183c5104e208c40687cb106e255486289651cbe23e444780b1103e263a267c3cd0e8a13ac1e987130ae61b4429c83c3078a0f1c26788b90ca6209c40687cb1176134441588be8ca70f0c1e286010c0e10a445d44cf8716075c27583cd102e0264267457387a60f3405f83c512ce1c4c460850f1a8202641c5854d83ae133e3c38bd0899b117c97f44618d021a0c38c43cd879a0f4e05f84c8879b008c00a83c5079a261c38983d3016235021e9c3cd130e2a6c4bc898307860f1472f8961086e2eca1e6c98307860f142fb83cd1cbe258421b8f24879b260c2fb889908a23c9216bc3c5259d07561e684611fa504963a9852122fd02fe06e83c3078e195c31c86531226049416b81d5078a49ec41580bf0a9a036c3a381d507a64bd42a484ef11590f4e3a3853703aa0f0c1e283c7103220543c083d319e2018426788ad0ae622bc45385c30c0e3d447a484cd1045133e0ea8a15125224bc33a892287a720543f5881910a61d1c4528921128204cc3418dad2576457434e87df005a1f141e990de817f1d1c29b801d002a0f0c03b89e30d9a281c678881503c622944a78947124225043f581330d06181c05f8763099e208a218c3c3078a0f1c395872d08611b3697a8df110f11a760ef92d48ceb113497a88150fd60fc485581b32291195e2638653824a0b5c25b894524f623a400e8015078607ac4cc4579889e22222a6c54d15ae253a2a6c43b08a6257a270c527093d049609288a083ab146c27041258ca600540138125116e1a0409a81d50af234dc16b83c70ea6148424f8651120615348bf88848a9b22cc482896511ea245c17f854c8af30b5c32b89130ea614842bc917f0ca22214481874900ce483232bc3c3078a113c32b88848ca70b5c45086530e26244c33a844f110919d6389891307860f1432bce5f1399194e16b85270ca61c4c4894653826a0f1c3a381df1c364b543288fde8b37079c055929e8af3009c00a83c70e2614845bc454d8e8a1a72278c3c3078e1a0455442d785ae247a1ddce2f1b620a8c73a42d79142037439e8877115212142be802707860f1c0ee8579122614dc87c88a3116e2064410881d15ba1e0440287c110a61f5c48787431fd61b342788387071a24040b083bb121618e419388ff10ba1a0c69388f505ae209a1ddc5370e7a0eec340813524ae15348b49309104e458432b86530b3515e606e873d0afa15ac33a84b71206242c81288b70af21e0c42c8551122d22a62be856b0cea234c06e88a103ba4c843e887d50f02207445189130af222dc25b8903204a242a2bcc3c70a46127c25b81170af2242a451ce8109e243e44878add116d15e609a91628ae715f42b585790ae60f0c1e386810d0622a431c88a2967f032c3504b3381620b2a56ec51d11a924b61e183c70d021a0c49641af8fe61f2c21b83f1035e18a24abc8a7026a255a46dc8db1a81182e1e183c7124618e44ab459b805a166c07f8fcb0eea1d6c3fc879108ca182c479917895531a0c55448b987860f1c340868311712b5e1e183c50882397c4a046378ff614ba182c305013618da0e4c1c90e712b4647f863912150d2e346834a90d305841be45e383de16342f18869041127de4fb91aa9593096411d4ac58e9a223443c860703ba4812024c5a700912afe3638ab58e561c22554c9310c7225da4e6c435120920064e68dfc886320042184a9b8a2e13824b9c73105d124b6496863912e5281e444801d002a0f0c4ccc07719e122e645c8639117d13861e283c709c1264e28c88d492cb185c1e183c501ae10c2492c1c30376068246ac1632131205e1e28d409013143427a897a8f4f035c7b54719924a18e44b246af818634940878fb4879f3e3c84b437b9bae378213dc38d102d052639d9097240101e613d80790bba16b47ae93130fce)) (q (ReplayFast.packedGroup 6 0x1b36366819e90bb025c2f8828e879b181c18383cc906f0354014482b814e2cf23f1c26320410f463f183d088cf03fc23348278aea16bc2d6805f0051208e36b87088de7022c3794821a0061fea0d7c4fb0c0e06ba40fc22526a246d240bc7310e4e1b1a407c39f034920362d781f90b221acc7e193430bde1602404c5b1138d005600a8a9c900f005452c4805802a4272401c01512911fd600a87f48e37005438d41b5802a06d2259c01509651b7e00a86de82d700540b54081802a02023efc01526711f5e00a90668f97005488647c5802a4422344c0150d111ed600a90e68f0f00549ad4783802a340a3b9c015222d1da600a89948ec70054889474b802a2f723a1c01511bd1c6600a8eac8e2f00548ba470f802a45aa378c0151fd11b4600a90448d9f005488c46cd802a246a364c01521c91ad600a886c8d530054387467d802a408a33ac0152015069e00a81a68ce700548034659802a3e4a32bc0151f29194e00a867c805300540144581802a1602315cfa90e3a4be49a3460d802a3f0c2f781b48c170b84165911a8c0300cc31a91908b9f3ed41d243b183ba0ec20e4c1c703910d8e1b188c68b7f0e6c83245518e8a15422d9c6d71e9515f62c893108a9b02342a64579a5260ada21ec165087915ce0f0913286c302341b043fd8c1e0ff2032c065197115b600a82d103c641b223ac57f08e915ae89d82368a9b336c4cf454983fa2af229ed2951bb114e62878aa6849f093c3b445058b66313a278c7492575133e0fb81fb088b46fc6db4443819a20b21b1c2f703c50d7e2018d4086bb1d4c864416d85fa05b2197c2f303c50ade15b81e303ee07ec1798e30856f2bfc46742a583fa07e41a9834a83c723c419781e30e22111415b84431129078e19788f103c607f40fc81fb0e22460c17386010e5a22540e28385110e07dc0fd81e5054a21f418383891c6e36dc15190ae854b4acc0fb81fb070e0b220f1c32f03c60a941ae830d0e2e0cbc152835d061a07f40fd8e6706be38da1aec35d03ee07ec9598387059214e2152c8f1065e0a940fe81f903f6460c173872d0b7e24f215bc4f112b90a960f1830d0e2e13c40fb81fb070e141449a82a50592235a152c1f703f60a943b982a7057236aa152c1f703f60a9415b8daa865f133c47884f112b225fc303853d03fa07e40fd871123060b9c44884450e621cb405d81c5226a0e14495893b03fa07e40fd830d0e9a07847338e371c060d8c1b2832f06623f2222cd33f0741111626788f109e211142a48890888b133c47884f108b211144ac45498882222a29dc97d098914e64738389127914160fe81fb06fa0dfc0e2872d0c1913e62fc85f711d913c606b86170c1913460fb856d03f215d42ec86c504d1133e2b688f10e2207e40fd918305ce06f42bf8f8b099e25ac6a044cf8e4e07dc0fd85571a82475c9a944cd92d62ce225fc44d213505b622690b081cf05b40734461802a03341d681430d2e3e249348b89011603d222fc9f9251910f618d838488731d1c95d44358c2e25d2218c5af04be3442213c4a70e7510261c0837d07e317bc91c43d3a61249348bc43c78d521ad439c43c3853a48ba17ccbc308b2273a13dce8d08123a420bec4f90a22141462d41758b9e34ba093cd3d1dfa05d46bc40e783fa07ec3718384817f27144d0402797920e54541402382861a5c722401d99da0f9c7794015914209ec4898903003a008c25d80bf004e00544c9890502fa242a013c023097a242200ac027004612f400a8127116e007405f8903122e241421e8ba2803b245c00e830d1109007648180e712ca245c3a6827b003a224c4ad81e121ba44ca00ec0e712ca245c00e8015078601dc1e3888d087a0be456243c7804612ec48b874d03c244cc3e890dd0f02255c83a88a681cf245c3a68903110a23d422b80bd1142019c073427b87a622842a3827b122e1d2c1e183c7205e4bc409a8ad087a7240c2a3827b07a50f362fc90ae84f709ec48b83cd129509ee48b845308ae09ec44943d380460f0c0308cf10d8a3b421e6cad70af10f2e3a5869c878b0f9c766436185864d3a17cc5bd23010b5e30487b50c5509ee1e183c5087a114c72f895a82fb0f2c48783c3078a0fc42198f3882b71a341a740238046245a05fc3c50786397a011c0231d2a0f1485c8e8c80470f4c0ad8023079a02fc2be856b07860f141e3817d0ce6205c186830705fa09ec3fd893f11ee19642fb89651e8a3d347af841d126d09ee2be856b017e19cc0ad83cd04f619642fb8f3684f723f444d88ef12f6259405589630a620b5a0bec023153605f449c8023079a0f1417e88f712ca49ec4999261126d05f636c817d0ea602fc2be856b0cf21c220bec3c507360e7446d415b817e2422011c0bf02fa09ec01185f712dd008e0be827b017e056c45e82f91326259c27d8461079a1cf4367802326961bc443288530d3d0be613d80bf02b605f42be856b004619cc9a589690a0e22f479883c505f2066c1c68ef685f33cdc78e84131a9509ee1e6802302fa09ec2be856b017e19cc17c865907860f141e386810d06249c826882b0c150be6286873d264e2194429836084f709ec17c83c3078e18e40be850d079a196439e86cf02b615f42b580bf004619cc2188993117e14ec21388230c020f0c1e28429209a22ea218c3c3078e18e405f84be84f7) (ReplayFast.packedGroup 6 0xed414a8063134a08ac113923d1ac60a5403189a5044e0ed4115923d043642a403880cb05a2078c1d780ed011a25ac4bc87cb029242da4bcc29500c642a404683b512e301cc05b496b85320e1c5ac8da31b5225c21dac26d076a2154170827101960ebc14c8295165e25ac94d83a912f20e824b5c2e112d521565eb935110a9260e7fe81149303346468b497f8ace49721dac3b504d925ee35e864e876b032c07b86c12562074c18383b492f31b6414e4977860e25c235bc6ab0d6e14fa4b5c36112d525c64318be492df33e41278f1092d70ebc14e496980e201cc16881e3050e0da43298475230a13024b3c9a50e5a1cc4038807301960b440f183af244e03b432987831106193a4adc01f028921c622689d085670b440f183af0522195c1b781d085570d8415542b190e23ee2155c359053b1ac4361853e85330acc15882ab052a0a7414c827d0ace4042158c2ab052a0a740978295056e0aac14e896701720ac44ad496785560a7492082b1053a256e8498df2817300e405c8147100a0bb400c907c92ab051c17642b185560a5414e9039056124de7778ced07ca3baa159c95b05630acc1588d48853b24dc14e895a926f0ac41598d49053b0a5415590370ace24dc91c829985320a7249bc295055640dc0a3803d24fe02cc14a82ab206e051c2c989a504ae24dc8498295055640dc2c989f5176124de155803d056e0a5481b814724fe2694114802904ae24dc1598295055640dc2b38147215249740b280cb24fe0ebc2c9803d056e257c99d865703a2079c8478954926f0a541559037028e269412a82570b264ac46d4893692cb06fc0e680f692c70bcc53c4961856e1da41c1495f9e664b3467c495d94d635024adcef5056a34ea4accffd2101255e34486c6803b00747754955905a4d44678429985320acc729429d9c920a7477a407d807a01f2145c08d08120a2a4a9c7510e11253e0a39036929708ec3e2865903a11f7e00c87de85570aac91d8de0929312e439d43b5843637cc611893714a62a84113874f17ca0ed443181330fa230a483087c1181a45b425c8c14928f07140de81a0928b1cac39186c692830e4c1c88aa2927f064c0c481d0927b02cc95880b69277032c1d780a702c244e444286cf1176195c47f42f985f22f1249cc4a720dd24de1c88aa0926b014c9a88aac92671cb415b803501da01c43b4878307010aae15782ab1de924c60a281d0925f0c1c606492b875e0b842d7892a925b0c1c575492b8baa24a6344867c80ef21f403b492784b642f2491c4af07b5248619c91c4923f16dc11e491d912202ca48dc1070051245e4e7898d0236265a489d1db1d49243e7aa8f570c3a3a82486c1c503960452485c6730e0d24269548b26920b1b7c20342ad855a34b475249038cae12d2480c1bf039a03d247fc10b028923f62b782928c4f0bf431348fba1162b3a47bcd6311ed23e625c84b50e4a1cac3998892840f163c019820691ef344c73a48f5a2ee474a478c3bd07823a6a477c28f0ade1762476cdc11ce2090470a44459bde111246fcb1b08772c9421d8b1c91b7191c19344df9876236a203c5ed080d072626f81c891bb3494420901a91b73dbc5d848d782d223560b28028911322248a3440d9a563a342068e8a91a73d8c5be91ae919f3a34463d0b91d29231609d81149187114c07448c1a51e0dfa45fd25325e922f60f3888490870a1c0b4884305d522ee02c805503a122e60e2900d1f02183c21748b7822619343c748b38582483a458c0370e7122be6c28d83115b121c6c548a981260742453c8a525d22d12452c5f925bd228e20184010bda1392266c0ed01d613340e8485f8e6216d422183dc8383070442f480d83822032404c1c110111b360e086cc8c1b070430643c783820f1a450c1c1269903660e080d8913707044f940158382005244cc1c11489225e0e08fb08f5707043d541ab838206aa2fdc1c10bf511f60e0847c912b07049354893838226fa448c1c111b919160e08644911f07049a1488d83823db2445c1c126b104b60e0812c9113070467b488783824a12323c1c10c8d22160e091448de3070437848838382456243fc1c113a921f60e08fd690eb070443a45b7838216da354c1c10d5119f60e0867c90f707047e1487983823eca39cc1c11f5515160e08fa48a7f070439c41d183820742266c1c103023eaa220c1c110be0f720e0c53f0a8a07045d78ba7197611045d841c18382484c65884cd19920f8c65d44cd899a327a43bc5710ad217623f7c5a70f21070665d853f0a8a07044f147e3858248e42b390368dd703844d44661801a1fba31ac59304b240822c5c5af1591150e2d785d8899b14fc2a186c5098d0ede00691fc8767145c8bf43058da2201217fc437076501d6007807485f7266c03d41598b261f8a004c6350b161bac2f28661108a00143db8008817b164435d924e813f141c27d8bce8137220c17f82fb099a247404d874d1229026e46782b7070e07f40fd83b70faa1e2404f88b50742026c073933f121a054c0dc8159060a244427587530aad027e46781e3017a0adc1c387131222113c04f44cd85fe247415b839f09990bfe44182ff08a2245217fc6e705fe2452436c41b1d2921964be835885f70bec0f1483b80ce337217fc1e305fe182415b8387123a17dc41d467b8b2219ea42fc05b24e1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x289c5a98d9f14e529162808b0e883b107473e4a1982d6138a50ac3931519281e1c4839114f927ce1d6865900520744087835093ab005c0e849318a5e12f4298409582d602521dac87d12610dce1da837312451a4e34985ba939b0eac0e849c7856e201c38444ed89da2ada1f4ced119d20fa476b49c586760512011c023098d136604784d90801259e031896685730ae475249b58bde14fa4d0d04f25da1102491c1c1124607424cfc8230a6521ae7178e75054e39a2154c86b00c60aa4690496792ce3a52151c063191232541518c7e853f018c6db829f1c6d266603182bd1b6634a415d8e8492f7400c467497794fe14245d7496780c641da4b2c31b0745258e84888ce8777018c1dd48ef8b1e3f1a43cc865098d109e076887885573c9c8538d808537334c1f28f131afa122c786429983963eb4176429781ae4cec89f406380c646c20a3c2ab06a101f6157826880c7109c03188ef00fa258c14a8147075e0a5c7c8829b053245349a7889692c7018c921493d81260a42477c29701e5109e14a829700fa03cc7c884271ac511c6238852e852f0a5c031835b052e1b1403e442780c60d6a14bc29701960ebc031829500fa0a642ee814705da109c8544147828e438a14bc06311de0a5403e82970b264042477c063052a01f404692390ace23ba351c7450d4521e607585450ca51bce5ba8b97177203145e64421884228ba247c5910df6224a197c3850dba123a189c56710f10c1e2c990f485e74a0c81e8268855f16bc446421380761bca031c0631331083e4088215112d018e197807d052a018c12f820f134a051c368857d12cd083e031807d052a3e4414c820f26160abc35f82f3088a111c18384bd22fe25ec0cd89630626084a179d1b305e50abe031807d04ce0a547c8865524720a5a031c07d05320a5415783af00c6174c362903d04d20a5c213c361011a353c44b4063855e1b04157829500c649fc958893d007601f414a8063134a09741158259075e0a644bb85d5098e13242c883a9149a30ec89f84ad084e1a5424f42f386c2267c44b42af936a07ac4d089650c4a2d2c934930b055e10cc22482f2937f195491c49b5860e0a641c38d57261526a691c8444934301f414c85932079266e17082688feb1fd408f88828dc31b74370871a8427046c1094977852a018c14c83871b462d6498589a5044e086c4bb42af9e4a0abc6ec45f38e5617ca4ccc0f300fa0a547c882671ac5265e90090b685e70bcc5c14307860e4c123e5c0a10f950dc62f783708be717cc15549958dc64c3a29ec53d1bbd0a5e4ca8e47052e371a4cac2af1a3d264e2dd8580931f224405b495b82ca07440858384802f005c4ad437186e20a324c6c64520a9261e447903a92d707041ef4699911e19e42b28698833f079c0cf407d80fa25aa4c2c72b06da0d424c0c5b7111925fe451841092f70c1c1798b8492c70c1c4b146958dfa1a52180d1c3037a0c024b5c307202d0c06991856f11190ad600b82b480fb01f4180495da27e20e24aac751111524b60db8b1086030c04496494f83d6131a3efc5b704750ad600687de856731e424f84a9098d05261b883a2815f03745c88fb9178501f614a8149056602bc03e91b1015e032c854894f253502be01c825705d2051c7cb407d852a05241598299075201f4137822b12aa42a417580cf015e0ad24aac2d103c6018c3088807102d01f614a81490566095494682e700fa033c4ae45fda1ae0e14247c6e10b010ad669a82b51db10dbe01e92b8856746c40a48299052a032c2fe82b306de0e7494d897f20790dbe14a8149019617f41b7803d01e50dbe14a829907420a1c1598149019617f416881e31f2e16540a389a504aa08a4014895501de07ac14c829507420dbc583836912d604544bd8473091e25a24bdc299052a0e841b78b0706d225ac08a8ffd098225e63a8935492d7042414c829507420dbc8398fb512d344dc2084955852a051c4da42b3852a052406582b30bfb00e412b89551f2d0ace0658299052a0ea40f383a3050e0a240a482d103c60ebc94d803d129e48540cd81950566269412a82290052220c24f873b0f1a17f24afc645125f220c82a46958e0614fa2fec92f12be17f41838c508d233b542468eda876b20241ee42ab8d2a1a442c042139432084a0a4c149130106ae3a882d103c61aac0d5880682930aac0a483b504d608a454748558bda14fa1dac29502920aac01a825b25ad0aae4c0826d044e09c40a483af05320a544d7885505c20aaa0a4c9791ac60ed40a4898500e2032c16881e3075e0a6414a825b06a64b644d287310e5a051c30a86110da225a40f381d112d6007c143814507460c8c40384ab0c9d25ae16881e3052a096c4d281470da21cb439880cb00e201cc1d786530f06220c4bd496985a2078c14a825b134a051c36886110c2a1cb484b898505320ea41d08807050e496c4b4855512d525e61da8149130a01c406582d103c60ebc14c829501da02341b086f112f2194c0c3819b0f96220c0e8810b130e09ac17083c7093e13043aa8556930f0b440f1825b134a1cc40a3897b0da1261616881e305320a5494690a90456089c91e872d028e1b4440b86430cca4a424bcc08d00e63f724b5c3af01960b440f18653110601c40398299052a096c4d283a90e62051c30a86110da21e0c403864e8293) (ReplayFast.packedGroup 6 0x3b43aa85570946014c075855b09b2233a0bdc03900f603b4251887d039230043aa8557031213ac25e815300a600d4911809900c2090c40090b7142229a40bd8af68487300403d803903921af407684a310fa1d542ab818909d612f40a9805301d600d4911809900c2090c60c84b50a7a276c6f6855b15fa360417b8207056a1e5c3d98c1685ef0bdc5668a648ab710ac11b860f24bd12d603d80390946306401a922315a64a3460782c313b62bec57989f48487300403d803903921ac435e80ed094621f425e80531ec600e4251835525ee2d7c8e88ba88393300401c84a3009e014c01a922300c2090c0e486c502b6422c52e84b50ab623b225ac55b141d07261218039117200d491181c9058241fc4e641c9848600e4251805314ba42dc01c84a300a6090c52e80352446276c03081c90ab62b9a0e4c0390946014c03d8c011172090c52e853d0d7a37b42c786b10d8600d491189db01560a54076887d009e03ac25c84b50392156c6c08d0f0f2e1ecc60b82f714ca046c56a4c178e5a01ec01c80ab01b600d4911801b05a24a344018c0f0c2a0c3c16189f5138e27da2adcc3b088e44fc56c4243807201ec07684a310fa3004121914d1cd6279c35888cf1836101492f84dd25de156a121c0390946014c01a922304861b1473542439ec63a341218af89803305c03d8039117217742518053006a488c1ad90b715a64a3416082411801305e1ad8e6a917301ec01c80ed094621f40298035229a306446580b7117209ea607c039006a09fc83f416b82d613a25d1c74526ad17d615b81950be92cf634689f28bfb05942fe4b0fa3a22b92574c191030e07421a4c3ad157a0d222f9c7310be52b7e2b29078912b0ca48318894941b020c55e42f7941a0c2c17b8a38959b05ec56a4abd82162cf2457cabd115e12345d14a0f95be2ba49618a0e95632b941858bc490db058c4364a5d97620c2c57149cd95622b3244dcc11036921b628e819e90ab20e416544139a1236242098d7e81870d440b480c28e8317a41ff41c98392226a390cf0f0c86043e087810b139a0c922d9c5e908090fb6695886d1d210d8e7d4840c80eb4b7452e403986c6428c2ca856700723f645cf807907da350403092c710c21c841ad83550d1a01d429289d924b245345878405251610d439384b509823c942d9861d15621d0203ac07510aa100a558c30b182d1b1e3a886c686c72e7c1b1807907da3504963835b06aa1ac436186bd03520eb42f4807b10c2303c4ec82cb1072025c4ae842f2516135c5bc8ab087db0fb4963452d836a201c29643ed9a820d6c1aa86b10d860eb42f4807b07da30845cf8079227e2b4c2238ad890ab01e489f80be8bd317a442a431f863e0d42408c975102111fe09c90a908fd308692c8c1b13b1307e7fd8bc2983717a42f6829c983304e415a847e982f0bdc5ba4ae795ce2ba48be8a0e982b48048dc86130885304e4aa83548fbf222c3ef4735885610a489f81bd03961cd2608c5ef0bd61ada587c237161d2bf6224843315f9255e3a8895682e73bf46a681731b21303e09c847f12ba42a253cca6b16092046408853e879f0f3c89f4a6594f20c2c5324c0992ea301e26b853e9807147c0d2414b82960a82600cda9216e2bea119c28304652ff604b82cc97df15bc2b385d895ab4b2c56a40b9817211fa5f5cd6b091a3a9a582d1370362474a580c72d1563193c3a14a9393ee3b0a1b1c71106c5284e549838d156106fe0df819c8487090c749474196022c24582874114252fa636882ec94f3299417b8a78848737fc1218db4846708cc2c04be1837606721e6c43707990b5e21b82d681030adc0404bdd80c631825e8c5f91ba10b6650382d886030b7c18044cf80c6133a402d1831009200e2b3880284931d341244bb380c638c2387c7110e1d1ad638886b4861f018c1874a9d807e2eca421c64b15390dbe160836e819f033c42143b38ea60eca388c711013516de10d85b685af0bf416b431580c60c52268c4d10e292f2e2428aa488db142423642498b8e4caa06fc24901bd1dce0fe87728273018c09c4ad7a29e2b5c55542bb9b6a3a5415d8d2a97072e0c76a46418c8619025e3d10f09892eee5ec8395150d107673d841d1cfd287e1a68a1f0cb12de61658b7905252ece922921e974712247964b9f9a563a3420c8e94971333ac1258dc097073b4420a8ed896f30b2c1b482ce96cb2d643644b5f8c9a088c6924b5d8232233a5acc4c71ffa18e23daca1f0f692d4e15f8758969336f4734824b19cd11be2d585ad0992131c32b84b508de209a59ec10f03a12c3e1f68d40848309047354aff803e05a491843738756014c1b943c3808616841e14adda4ca2e7a56bc50f0a263132568c1650d912b3e191918506492b263b48092958b1b7c3274aa7954e33ba049c09305252af67988f29115d2ade53f839517692aa632b84a700bd2a9e7818dcf08c63be244dc88311352a8e8278f5d21b1014610d823500a2189445d4a7d94fa2caa0a6c14d064519063208114848336fc1208e12953b0db41924a9b8142029c0144a4d964a03749608a16948b2a6c5228a4c95374b2452648bd875222f41d14a7d872a29ba4ffca2d072a27fa538cb49072a29c2539c4191a75116622c83a894b30f946ea45b7846a16da4b5c56f1ff1178e404896a877f0efc2f14a4d96ca)) (q (ReplayFast.packedGroup 6 0x22265c48e70825700ec0954735908e2dfa04fc09f09de2f4a27dc73522ae2aec27d8ab2872f400c60d409386fa0e5c46a40918526024c04889d48a0f141c2898a86908f048435444718a5e11c456244638636211a013c129004d0f0e79f8cfd1bd6118c7aa42bb80c60aea1dbc2450785091e44483b6800f091c0034a5994b23762507c7cf18811cd62848734938f1ae453448b99f52283a2fec71117d10a9e01285fc80130a9c00443d58c260f5228ec51d11710c060e2830090071c4440145018bd6140248dc1fd123507561e081d488df15d423749a18b5a26823fac0250fe9252e0fc894a9277003455446998e4a1a62495c1f9125524ce050893a87a30ef41e84015875a00521e1c61d0785123e380848e8f8b03ac4994605875a1ce227bc751138d128e8fa84a309ed180e30186050f21068e3e281a298c32cac537850b1649057e57b815f0c3105ce09181210051049e0938172810307a40404c5f82720ba41814c5d853e39fa4fcc0631df526e64fc885c8a030b8c991437f8a020dfc5e149b7936e113422789b8936f26dc2288b60917f285c45f8b2498b7089c17346a9843608d4354412d807e04b239ac5130e6907360e6873710593166277850915090f7e416842b0c260f7a424c8491d3d18de31b83a497d70d4c13682e10ded2c265f58ea082d3434c7d381b9038a05a419e805f13e5211e7bb802886af00b41ab41779eb23d3c75c8f5519fa31dc6f5412782ee049a184c84706122c2262bcf471bd639647ac90271b2131567548d6f09163aba629d0d7074930861148c208fbb08a438c441d883a1f723e4c0110f1e15c43e4453b8a760d625fac77307021cac5fa4183831a060c43e4c518022428256acad51bc6161c6ef443f889210fa1b6c33d06da14fa627c0d1085d31361d58322988f0a04613465b8cb6080a2fdc5fb033931160f182fd1299310604d91f9096530ee758811e987309b41ad4c378ea645fa437c86f13ed30ce06a84c698634714409cbd710252fe699d80d301ae0f6a409cbf926a215944094483896e120a476c18b11d91cd627e8c5a863b0c745fa4179a3a61cd20bbc17702f2342a25fc4f5097d30b64fc91d2829b477445082e5029930a6446826c984f15b41734c2185c21c6260dcfa9058d1a7e3a3869e983307ac94f4c179d1e3a5c2438e90980f154c60347a797ae44dc3d34c0f83f608ac170892897ef09b41a991c4961f2c3c5fb4b6d814a02b40144a7597620c344e5497786724772437c03b162248ac082837c897f2ec45d78977097d13d65cd838b14fd090e43784f504851f766d98e8319be39ec7ed80450fb928be17e8b71145e2db48348a74976b2ed45d790f914fd30069598bc297f32f5c9a886b5265e0b9a5b7c03f239a2dba111c03f1651009e01389f7044622ba432c86509852fd61cb8ae697c3089c1364bdd8a4e203a53bd203207e040c1a8414794ee051c1ac4973838a06f40ce431f92e60c7a5d6c26d06a622325b7c2e90d6a0b9c398872d0ada041c7b8483795ee04ac32c810706a10c7e35a82e703960c7c2b640d181a220da5afd18f0ab92d3602a842e8d27113451943d587aa1a4a587c18f030a074257dcbb108a2272a57bc00f234d2bce8608f8d0c9645021bcc1d106f213b2573c65906a12b86253847a95ab163c2c48f348a1f00643e4437f89de2f02121c86f0485088e8f98b3706fe0df4324822289eb13d42878ab295a7027c5ec44f7957613dc5594acd8db2228252ac44d1d19140628084f5179d043e087832689b3136452a4aab8bda400a48ec18b123903660c9818901b11b7e570838b14cd13a636f84e894f3066482f4a7188163bb2534c49b23492996339870894bb00f42c98f9691530244454466390fe198a52cca5919ad05061c88140928325045384a13823239aa505d0030cf5277e09c8b9e8ddf121482a878c8ddb1bbc77486ed1dc505061c98a0a81ab050406a49bb812e29e24c5c19721b5035606a89de8d231a446ba48eb931626ec4db88eb135926d68d989b524b90f1676b83c519d1284636c83a0941f45048f9932c93b7126429946458c8a3b624e6c72b0b7523b60908181038200a245cc47324f9191676a840f1d9d106e76c8ed5083634d223dc64508f521c60718bdc90c300f47ec482f932a14ba2ffc6e70bfd200641782048cf73b646d08ed0869f4d441a7460d957a0c9a29cc1fb0a7116d689f89e28a73183429c43d9910e16021a7d1b507b249e42da834e8cc7434c2c0465d969a412a2aec6630aba197229cc6b30d4e19f4447867a8a07032c99144ed957a0ca226cc45110e113363a18428896b2aac1c58bf4894705f428184ec877f18ec1df4419893245fa0e4c1c907bd105e226850718550dae8c38bb485af2eb45b78bb105ae2e9a061c0c313e50ad615a886085ef284c1ca838b17f10ad620b8f2f08323512121c5391555090619d836b03a1030e00f80c303a1072681988088073070c5f0401b800600e4251804f00f600d4266801a82f7111c9724153888e2f5205cd03114620a7200dcc01007201ec07680eb039212ec25e801b10ee1b1435c892f211600e401a9223097a02e43c68ab081730904587401b807201ec07684a310fa072460087550aae062427584bd02a605ec121807b007200d4911801b0132018405c82f705824a32121c03900f6) (ReplayFast.packedGroup 6 0x7e45a586250122028c1ac822d06821b244c1826d044e30dc1d987530d2a16cc5ae4091829a18040488027228e06dc31b83530d860c9c19188db0dba18945f583828c6f02440138c24829b009c048860104da3de436186e312420ce40a686368dc70b24136822906722fac13f88a0829b18940f584bd0d82155c0a685310dc62602300c3a90122009c136833910863de4361829d0b6e2d0c13688b701460b0c14a8601124218de6788bb48c03141c1688bd7086a137c31b8c5687872c9c21b8b1c8123009c1e180910c02285449cc32d047e2f846458e6319be359c74383571b65180615b82c904da2f84312854d160a08b422186c9118a24e42fcccf1232e233a048c3c3012218945a58a1521262ed40f592690bf1024601383c3052a43ac05182c904da18945a583590d86024428386010a5e14cc0d884b913ee12fc39d801c8c031a6c30084c109f6129c08a8c7089f713ec55346018d36121425c86010e7613ee6788ab6812307ac25e86c11686155c25d85310ade06c404843c3804e0f0c1d483a50c4a0b0c13681f9045e165c19743c38752009c14a86250586028c13683590d360e9436186b1132a0e142d9872d11ba110c8e283c303d612f44f243c3905e13ec26f83c2968707ac3608c28965b016c0a2496f81b633c4453896e849f3a8c6db8ce5049e3a62158c06305612a4619c810e917f22fc06e43cd947a2ec45d381dd079927d606e8b17164e285c5608b1a931b3194022898d1caa3cec6c690271e85263630e8c6d1bca3cf46c790271cad25be799896f1bc124661618c528c1b18346458aa9131a474246ec72d06c242a245ec1f906b208b45b247038742451c1d486d9123d0ac65968b47168628741588b448de718741874663a6320c3a13ed1970de64acc48c4191a1362f52013c027032203cc01e82550c4a09f42dd91af1cf2198c3fb85272661198e84788ce8b7704e44d28c8a84fb009c0c880f304aa07dc055820d058209f431285bb13ee1c0c73c45bba3e64cf41be83830e561c8c3968663088616ec45e852f03d6070425b83da917b127c25388dc8e074a34849919684fb02ac160862522e609f48d784f51cf109f6160862522e609540558a90804f064407982550c4a09f438687f70e0618943fb870d0582009c203c4071cf109f65a5819101e600f412a827d117a3e5c2b38703127e4ac464d4703942a1c0a45ec09901560b0429891f313ee40ac203c9f5154a35da13ec19101e600f412a8829134a101c7cb856704fa18948248829134a2d2c45e893f19372764517cc8b119d22f616c87038e063bbc7b98bcb1aed101e12a81911696189407980ab01460b048b988bd03d61d4c28b92690e12101c54888ce917b20a44d284eb117a2b745198a2f210522f65488e788e07238473c41918e0606440798b4b207a159c16283a9117a4ac44ec8c8b04f51c0e0c880f3058a369a0c8c70301e640f42b382c5007a09545a5862524b626946458c9b03220284934840304f5326e05b808f04f524be255892e8e0703cc81e8569058a00f40cd908f0e061bf405b92e3011a0e8422c8aff06da326609c88ce96a72d4c1d448e180c604e45aa89a511c1325e2f489d8992b20a44e64c91a55e28a24cfc99f0a55323e5e285f7179132162ed91a4985318946144c5980c631646424c8d84aa40e216bc8a705ad322e031890893d34c8c4f487aa9913372c2058dd2990f27d48684c1f914e3a124a0c6d90ea61c222fcc941163629fc5d38c1f17610bfe60685f905fd320e15b859714c932068db91a491fb0adc82b88fd14c92a4606d8a4f14662a4263fc25505820b9a63ec52b056931ee39781c709ca090c65244fda08213f263bca3111251e2e3c58fce80fb01f41384c75856e2ecc38b828b0636467a633c8db1766319a639c0dd164a2c8c6dc8a6e97ff48e41458577021d0bfe17f8bfe931b220c4c64c7183f201740144c6f882a3bd2636cdf71a0a093c7a24c6b89be3a32508c70714221c32634c6b90bb917e65a085f91819263649790631319318650a8b2518c24172633c37d05b2007458d460d957a18323d3cbf90f4d31664849180954347944f94a9f9542113454f4a9195223bd2545c72915152a467798ced1c320edc72449419522415c4a04af980c639a2283c50715f1313676c8edb0dd23b52620d1b9182a15d425949bf84da425c4df4a7d8e7612c41364a15942a29f2615cb7709f91836306906311b52f66392872b21fe12743844b0ba46a3bd2062cb1b163a2c8458b80c516152f3e5938b2516e7114c58d45cfa2ee173a59dc58f18c92be6546850917b12a1e7f78bd4875b31641d645139542144c615417b82f62be227ecb7317aa13f4543462d8b8618b24c9c72d132518067828dcf1af6180475944fd8c122cea1d6ca8709fa2f3a061c3ad0185307e0eb83cc98371b2407740099d2e38cc73280091d29237e6fd8e071c1200246fc47ed91be1fb25f4c03d042d2e2616082e894e729cc77a436380c60d8c15049cd8e1227345324ad39dfa3d647ab8eb900123962562c5891d251a8609c86a106052aee1139096942b0e4450a4ab383ba07844c848db989a236a3f6cb1d16162c8c3f68b18923b02d401d891c955336d46b4926f1cc929a627d84e39146138a4eacffb164927467fd89d091ab474460f482f905e0e9204fc09f15a5))) (q (q (ReplayFast.packedGroup 6 0x2dc0948b110972041408484bd0cc20e3c160886f190e424c2898ef0871f0a5434d82c904da2fac39d823714d213ea09fc66f007602dc09484bd06a60b14161826d186233c409f839b097d04fe337803b016e0b0c1c38b11021248ac1d2882f22ee04fa1c2c0cb134a14a4975437783ca077452043138ade0c4a1a0d14b07d90cbe32a89d91a81009e01380f2845f41cc38642138a421c320bbc53f0682247a013c177169618940118159004e0adc01d8213125a091c0f380a1032e4ac448d8a9b24d21c3414584090212228c5d9822e85af17cc1a8422f9b320272109c02301562c440138177007648ac12e8159059226ec330812916960d641a8872510be10645ac4177804e008c0bb892d032e1c3405081e704260adc01d8b4b256203dc1239269123605cc4f481b11f2e15942208cf1114e4d2484a41b184da2ecc9a88cf1163505de01180ab004e05dc12a81b1007648ac43c41b1825210641ac872514ed05de01d80ab245609b4164817704da18941ac8be10a9a2c142219351117905de094803b245618940f590cd083223a49a88723070227dc643801d1761009e0118195125a2c4408181050cc22fb41ac802704ba0b5c1a8914b20bd009e0ca892d06b20b14136822f032a2c440848bed004a041449682c50586009a09fc3ad1d22293c97340278252009c2429073098e173c2508597065e12fc1d6814d02ed009e0f5841911d21c8c3ac4023804e1b1401180f281ab033484b824e80470e14275802701aa0974131838f027e0d643128b4b048e008c84b89bf1766322c4ea4023a09e008a09fc38f070a009c32a80d504ba098c05580a905920d64312813f212e47640d88c330ee504fe01391b70caa0e141c786250146035415b80a906b2196413182c90156097411f84df200610d458991d903620cf43b983770a7e032409f875709621b9c20e41b1a0ae06c42974435934a09fc398872d10520d444ee8328883b0adc264893b090a33cc78f841d005a360220ecf270ab237621c7c0270caa09740f5838f083a401491c441d8caa4334801928d145d0e3e0f580270caa035415b825d04c602a416483590c4a03dc80280c917ea47621c2c0d5004e195420e870d04ba098c31287f7036e0e3c1ac8a15070a26fc801809c870b1c3431287f7142a2ecc522849f098e129c1c2438f9696189432a91b703d643348bf8aa320061c9439184e7071e120c97d441d804e098c06a82c9015202ac32a825d169610741ac84350992131c24f897d094e354c3b944358e1a27dc616809c883b189405482b703d61b048bf80f723b21c8c064838108c60d621c7c48309890dc60318b0d16c10c0617e88e681ab03cc01380d504ba098c18086c509a2132426391b70caa0d640a1897d05ea091c1b8838f073a3494270438f898e25f434b84c9070e0e841b48385094e127c28d86951ff232621c2c099263615ac26f844518e50dc61d183a906362a6a180c1eb219a268436284d10caa0d64801813f060213144be863902262cdc54d87b907510c060f584b711d20e8c6d383a91082127c05380a11536406c32c8883130a032c99188c084831cfc1c740d5804e1b1432a84d104ba0b0c94680a301520d6432c82410992131c34b897d01aa0e6c692849f0a361a547fc8b5c81ab46dc1ac897d05ea02ac1d2875705ae26141b680d518ed090626886c506b20974161928d015607ac8668241074a1d4c61b88e90dfa1314449869714621a52120d0cd03d6028c0548659058609741318985087a1b2438b813f048225f453e42d7858602ac1ac83a5130a0e1421e81fd0d910a7e2248433169d06463a88829159a254a0a9ca53089a29420a6c44902a5009e01380f281232c7c595907b1649009e04881910e26029c05581e7004e08fc136862516964ac407b81f924d21c5c07d82d70fee13ac28f829f029a44145d987ec853f322c312826d06b23de426f893905160a7c4ea42d78e2605bc0cd8c8b09be3a9c5848d6b11de36da0c8c0910156079c013826d256203dc0c882d718524714180856f176627646788c592662107216bc1910122079c07b92b116961894013826d0156029c19c8c75127227a41be8d98832302449588027015606445fb896e8323009c04880ab0b2e066c053826d03f2079c07b87170c4a2d2c93488bb256202841ac83a31ef208bc1538371219e0f7467882d6829b0fc44a940918c4a009c1368091086a1d441a98191029a451c0db860103d61b0407b8505238a0c04633460184da1d4430091c50dee316411b8c6a8c0309b41158c82886b06440a68091004e09b43128f7906b2415c16c8938879b0f3458d4191832210d40138091029a0e8436c829d02721ac413688b70ea20d4c38186170c2220843a088ce886b0644048814d07421b64312933f011a009c1368d4f0539093e046877e8323009c1368625029a0d6419c822708b22174517414d829a009c136809103221d44164895319061b5411586d923b1064613681f9169618941ac8f79045a08bc36489830ea6320a0a6c02704da02440518295047e0e1c161839b029a0ce47bc912512ee210c36090a90c2e2b6c93984eb15aa33c40c8414d81220e6c161802704da05341a986b10c0230c467884be8323036c1688617086a137c1278191256e263467f46018c4a07ac61b86c10a0a1a520a6c02704da) (ReplayFast.packedGroup 6 0x143c3c7422f9fca45dc896420f84be425a103c30d0c5a15ca0e7c30b07710736038801a836b006c079413f803603da08fc4530795020e5e78082820b163c32d40d58b1e3b6a041c5bb1d19009600d825f01aa009404185d30ba23504480845f041d020e06a86b90105031648c83a88107020c0128f5d003603542e985d1027e097c13282670b7a137c07680eb018a328c45840c5818a06d404c811f070e006c07680eb013201c403980b701221b241618b3d0fea2af494682a7020a0e943a8890b09d609f461541b5870e489c0518c8b09f90316062808f244e028c046866f09be322c71b8ea718ba36dc7018d6b1d3a409c5938a6f164a0b6c23640c5856e03b4075809900361a6c0388073047e194c3fa8105036e137c14a8ca3157a0312082c68b1205031690c8ee11b82163c1018799106a197c8c686331d6d020e07680eb004a006c06a85d30ba204fc12f807104ca01cc11f85bd0142348c26f8105036a020c15b86530ec6005406283af1916324a062c2b71a461f2c55e838517fe0312041c0eb1a46137c050854f0336061c1bb81cd099e020a0e6c0eb1a4602840768099003601c432987f5115e127c45188e104f506d6373869b036a153c0cd839d2112322c9698ea71b6e35ac5af8206836b1d440b6c2b714c9041635c80d4818b1114062402581aa1ae4012408391ce13e41174025836a026406a801b00e2099401280830e6e073408f8237096617d425c84688107006c133825f01aa17440da802501060d2c07680cd027e01c403987e900520adc356816d039e42d49718ae9076a0414255842520d615aa0e7c01b00e604fc06a81b5004a174407687e900e200a40668d23012105b615b819b01230adc1c381e3122224540b688b4810703b404c81fd01061fa43294025836a03b404c80cd141a006c13280cd00e206d4076801f01321fd406a80730ba60094152823708d2195c25c87e70886097c84b813f039e1d8c69187cb110a0454616854f032e0a8c54589091b3202420e7c0d50d7e006c03880cd01da007c012826501321fd409f826706421cbc08f864f0e360fe40e78c7a8643006c03880ed004a01cc0e885e901290a963988783160106d6066801b01aa174c2e8813f00e209940399297120203d40f381b5003e009435c82a50e860cbc23a84b906420f7c39387310b662d4447d83f0865f00943a180cd01ea079c94b84c1221e11e496d84e918f90a9600d80d5120206d4012801f08860a942bb88970db61012152c90108861c6c2f68896836b033407a81e701aa006c133825f0a4a056c2e985d1027e0994152865307fa1c6c1978409036a14cc15a44098036099c132813f01aa17442e9825f0a4a056c06680f5054a194c1fe871b065e079c20e8409019a03d40f383f0883b035400d826704ca097c09f85d30a4a056c06680f5054a194c2e883fd0e360cbc35f868903ce24043238471056910261658a61134d0fc609c83a913323182197c01b0ca60ff434480cd120224a4403882913be1b4c165839b012e0c8c21591bb0c9d0c4e0a68bb0854b078c0fd8b9f05960a84180422f856e0e1c0f186090c4d035609f801b04ce035426f8ed081ab035438a8655027e006c12f807104ca01cc1339097019a08bc2348e6b0232110c04a92c717060264364813d18764da2117ca13085d035609f801b04be099c06a9097134a137c09c8e7081ab195438a813f0036097c038826500e608bc031828b09be033406a82a117660a8c07692e303a2131c09e84b3118d035642e80d51a810a2e4d482ac845f006c1338073027e1c5496380ed01d62f3c0388ca30cf6023c2638675211d04fe00d813f146e4964063822f0ba2174c3aa86ad120220446a0422f827e0cbc92c413f827e006c04782670cf504fe07580990036097c117928d03d601c4132828b0ca607f42bf82b70e2a0a9425e875509761ab42fa905522fe11a40a2811f033607442ad813f1dfe1a52145c01b04ca03ac0f5809906260a2c133825f069208bc946823f07e212f43aa84bb0d7211a480f840902de066c0cb81d9023e15ac306440992e2006a1f8c01b04ca01c4189828b004a01cc05b80eb013207ac2918197098a047c33a4313851640040f5801b04ce097c075822f251a09942ab87230e52256c55e9291176636646458e68851707ac00d80eb045e099405582c905160c4c2ab87230e52256c1d243b39e4a3c542078f2086270a2c00d8265045e0b2441f80eb03d60a2c117801b04ca0b240558267074a256c26b867a8517006c1328099045e0b241338753024a0ecc61b9233023e0a2c32a8ff90cf50a2e00d82670d5a16cc33d422f8036099c12f8247045e425c4d285eb141508be123801b03f608bc00f8265051602ac18980990e52047c1c7c41902510c4e00d824701d607ac0fd822f003e0a2c161826704be2af44dd867a851748e444f91b307e20c4a123ca37107108be03987170ca6023492c41b18a7e0cf4450413f874a14c43fd8fa9132904162578b2c817347145a6823c804f014c8954023804e1b140118105027e02e4386819701e502e607980270d621b0c01181050302065c055803b03ce401409f82b706a62d2c07b824724d21c5c2a48c9702120a2c2048a19036202e47cb413f820a008c0ca80f2813f027c5694105804e008c079813f045e41cc09f866f0076)) (q (ReplayFast.packedGroup 6 0x10f202fc3c100bd06fe0fd81be87570eac4ad43798e5e0de2259c0030de1103e3a9840e895b0d4c00d44a5975a09c21d7c3af181d12760f387ca89031ccc34c447783f224ca0d1c2b7034511c60fd8ac886f3192c1bc44518b2214e20a0c14113fd08ce0fd82328857201c56d44258cda2b6a207c6d716050f663b192ac85330b4c708429188ee1302147c8a9051d0a361468291053222a21dcc1990a650ed66d2826e86d7008c1aa431f811a400218ec4ad17f10c261ec8aee85f72b9c1ac42d7819617f214ec4d91d1908d6065870e83eb152c7b08c2283e30bec1374181887a28ca0b4d0970b7244fa0a3c593084904b612b801a82572a3c8e0804d009e24fa02ac21b046a1f3c02a8059127d03961d28a9281a30694537408989363734094871323f501de24c864480bf07d48f1400986de0024269803b00ee002481c82552412017c0cb81950e1a062c0c08003184e02240e883031cf2117c434833b0855022600480030396247203bc009241243d42b4805f032e065403b9039250603440018181031622ec0ca803b10d210ac8a0891b068602241bc40d188e21c3490f829d00c63664760407780be062c0c08003007601da02fc0b500130b04162800300760264068800900be26f40a38129165204ac8c9818b025a151405d83b523f6305c5e28ab30e9a0ee43ea8771139e114407241478012120202fc00900be034412a820d05820b145b782e9244e262c82c91fa8013017c0688255041a0b04162809b007600244de8c7f17ae2dbc18f86b505d2489c18481c5093a3e143338ff724ee0b5a004ce9501a20564749902900be0344130815905820b1404d800901360d645bf800300760294476842b263e1292004c26104aa056410682c1058a000c01d835306d6065c05288ed028e46040f88ce3063a00220a3c659090a3814207816915ce237c5ec8146881f15dc3de8405081e38020f8c003058a0b041b580a5007623b4196858502b207c42d087a31f3e00240b486310c9a23c418e85630bca38d21b5ca7717b221ba004c48505820b14001803b014a2b9c392873117b2261c004431d87920b0401d8159058a0cf490181690c860c7498e836a82d30cec19e921f02d2264c8a044ab832e1c32240c197090104b6096837c894b46041b543098316065c01d88472206309a02fd08705820b145f4856900be3e345bf819708561c341aa847106120a763ff8ba480bf017c068cb7f032e2e0a02fc29d0e6a0a741ad868d00360b04162809b000600ec53b819703160294881817311da19645738c2700be2a744de80d1117209ea14ec35b0d1a2fa42b485670aca421c16082c50136000c01d8b29025204ac8c98583238e20dc0cb8181031621a4081854510e61c345eb82e509c61b9414e401d84de30c400e448386b20d6c12a883685af40fc1ac810305ad0f1e392872b0e620f1a240d1f91ecd11e60558fba88eb065422c44718dda3b2c76286e91d910a162c48063050a47ba236c28105c21cc44cd820b0f6911ae573835101522c1a096c3ab037207140b0812c88d3032c09f4467a4ba24f40ce445f88be2cac1c48ba488bf1b9c1c98d9888570584579837c885310a4280842a88bb008c1ad4453804609c2220c2b711ae21fa005c0dd164a002c590443d91ae412221aca731ddd10be235851522ed094e88e85e6839f01a40ee874d0b8e094c0e7442584b2150a20fc59123d5047631980ff0eee20d4744811d0cbe1cf41e943fd80c6038c1fe441d84be006a204c68d0d8d0ff61f28c6480f7009403d43f984c63f621fbc4d5226d0fd6130801a87e7018c3118b4487e3096c00d43ef84c2008a1ecc39514cd0f466928639159d0c862c886b9092e0c843d043b58e26065c38686bd2496126c910886486970ed41a59216878f14fc1e39127034d0d2e1a58b830cf6149c28f86f91ff2403c893860f0797000c1e343b5a58e02ac38984d91dbd0d2e0ae839f065e1b1c0d040d9815603620dfc6d1185d05761cf81bf02ba0d2c1c2c2b70ea217442e98a6486ef00945f3434b873e05740d0d31d0e2613220aec6b9236e05740d089c7101d05760ae81a18a4e32020aec713014a02b42c885d5236e06fc1cf8b8304ce0d2c4e3892502ba06821a5c1bd08dd06fe63481be865f1c9455a41bf837e0e7c41480ab065e0d2c16480bf0b26150c174434b837e3fd45f78ff9119d0cbe0df8ff5015644dc0e3c9fd119d06fe1cf81bf0b260b3a0dfc1bf073e4c7c2ee41bf999e3f8c7ec8011037e4c4c19741bf873e0d2c0e381be86973214353839f034a1be437f82b70a7e221c5788806865f0e7c1978751156a0e7c01c8c030e2621dc97e432f873e00e460187130bae176c2d5848123ed0c8637f86f9111e0f620aec1c502ba209a16dc58d10010a9e36c8832854b4b4c55441358e0e04d436a86d30e350a8e35083ec83ab0c0c1f6415584d6006a09ac9450e0d030635e85de8017285c0ef87470a8e1a6c46888cd09421a0409a8b2716e64bd452684a51c364a945c5869d102a167c2c3848b0c660f9c02285c5005a03fc3f5880b01821d9c3ba884500d63f2c744850b03aa23cc1e887e50fc2002c3fe815508ce0fdc31441d588ba14dc46686070fe246241f78b190ff62c8c1fa83f303a9030607f802d0b3e1d6c3fc86030f2223cc23383f30182107a13ec5690aca) (ReplayFast.packedGroup 6 0xafe68e89a482d70b74329807300e2032c17389a50c2a1cb44019097057e07ac7d4846b02d614c47c184f6857f425c26f8c0081f72dc406582e70156166c0f381e307b2172c15f82dd0ca603ec28a9097066605bc11f8fa914be0dec7e384128bdb0b9c15f83088bd7078c5b884c901960fbc1ac85eb0bda095c17382bf1d8117b660c82c51d8117ae1f783590612086c2f443098196269418482e687df07ac06582f1044e269416e87310c2a0fbc2f58be1133a008a2f5c07100e627ca1f7c20d04160fbc2ef8ae68bd328fc06e8863172109065418bc9173a323c12045158a2a00dc01d80ee8bcf315424488ad1ad912364e58ba7240e2ec2244cc5509121234755436b965e27f2001c00306d50a36001828c8bc7000c8f344538006114a095c0030255060e001818281b3000c06c43ef80060fba190c0030641008e00180228323000c0c841b1800606c20bbc00302ed175e001892e80fb000c03e45cf8006226a1b6c00306d9172e00185fa8b8f000c58745c58006301a2ddc00315c1129600184a488f7000c23d45b3800624fa0e4c003039113b600184ec88a3000c228459f800616ca2c3c00315791276001849c8aff000c6084573800622522b1c00315d1156e0018c088a9f000c3a0454d80061f7a2a4c0030bc5151600189228a87000c34a448f8006123a29fc003131d0abe00182ae8a73000c35b45378006252a29ac0031161070600181c08a5f000c404452980061b3228ac0031131144e00187aa8a17000c9b4447d800611f2283c0031125138e0018890897f000c44744a38006223224bc0030fd111e6001926888eb000c804446d8006191a235c00311051176001887c8853000c33e4419800619d21f0c00310f50f1e0018738878b000c2a243a7800614fa0e8c00303a10e66001895e872b000c170880c82fb128c84f817d1892142c62143779456170c514412f84b204ba1b3c1dd220d0d5686385ca8693000c44b433381960dda188c00f003e0b1a16ec00f05b9041e1cc81068613185c6d2899b004a09aa183c15705fb1f443e687c10f8e0d9c19b42358cd6199411a409f81961c4404f42f181961c445ed822706920a044d2865308d90b7600f8c46858f1f74402429989721e2a119c6650cd608cc1aa417580220c6c50f40d1933205d4068428f84da09bc35e85128317000c0c591d3185a0b7c2a286a884fb095413e8216817f17f405f4253a27e21742144007800a3e6400341db804a03ca0d9c139135e42a48cb41af96360e4453f418180060a3a0b2ca89142a27dc1c38181072a280c0d98a4901964a0413f8253019e0bac1738a8517ae0c44396821b15020e0c0d781db0f8634040b241db819609fc17386cf044e02a400d92ac83670e5450181dd151217dc17e8609211a112455b4181951228544fb8387151a0a640eb82c722221f443ea87cd0f0220743f987ad03020bc45248609060e47cc13990f705ba2ef40d981da860f000c0f582b717a643545de80cd219a28dc00d876910fa4cf423083de85e3032c940827f04a6033c1738bd30e3a2f5c19c8e6f17790b1e5448a1513ee0c2c8d48309019609fc62d4299951228544fb8387056e0a6418591a90612032c04fc27f05d60b9c114872d013e2b441c1429982ca291c0998a8d03ae2a2450a89f7070e44443e887d50f8220740c08299019609fc12982e70622086c1994299951a075c54491110f9a1eb43ea87f30fa21e045238165026627dc1c38a4903b62ef487b90d504e647cc5e941db948e442c86641819776141c29a416594f60e545cc411383b637d483a410987362502083c27f06fa0714129409f856e09fc0678383058e059410580290452309a04ec6bb1809002e083920f007a027c0fb87170396071432080ab01961f8c00580c9019a031c1fc86bd0b2a07dc81d8679092e124445188cf013a293c0c04107800600f41fc80eb0046085c2b2856713b2033406580570bf1002e00180eb242a002c0118ffe8017000c06581c5037a48541628515207a159444680cd14621f8c04f81f7007a1c5c28780c90396041c08988730b4a3f3c392872b00160bc48bf41078006231418d83450f1a2c7c24f819b0d2a0e9a04fc475013d039657e8af4813f0f1c28783e103ee00f438b8107019607143f1837d013e2c6418387fe813f07dc01e8717020e071406587e306fa0f1c1f080eb019a031c0558129013e04944fb80e51c863b247348621078a0a645ba409f890a041c3f1810909be126438684e3013d0f8623c9208878f000c1e3800303ee00f438b810701d6031c0de8023253a085c2b284bf06aa1174346846a878f16541e343c58c6a0f1450f91c514010f16392841909bd0c1e00181bd03ee00f438b8107019203ac06680cb038a40dc18385150aca22347e783e1078a465a23ac0cb0fc607dc01e8717020e071416284748a1f0a54031850f0a5232347354529852a143c01e82190a2b03ac81c90370b26144e00183ef04dd143e14a89670196217403188ce8a0b12142ae4501a33a172a27ec6f90dfe16da24dc5af0cb9030624b80c0878f00fc0fb86bd09360f1c2414465807a0b048b2411d823a119227dc3bd0fdd13e6464835089d302340cd82c3016d139e273840b1e45139e4f08f4889a3454c8aa44818e621202213c003084d11de0f38476897f11a4842443d856e)))) (q (q (q (ReplayFast.packedGroup 6 0x29e09f80a7051202ac0c381f70e2e03240e5827b209e0a2c467847f027204842e8828f8ba61ab4214412183ce1c4c26489590a4e440c090848f05650a2e05089d908022aac4ba86550a3e0f8456d427b827e03240c380ab04f60f742dc856f13b209bc23f88ce84df03ac136800b04dd09ee09f80eb051202ac67881b31d1904fe14480ab030e07dc05080a703ce1c4c09f80f700e2109c3b18419051e0afc14580a1030e079c09f80f7051202ac0fb865308d615042008071014e10641ed80250e26066c17781b304f50bbe85b8f6304b60dc409c82ee857f02840c381e7027e03dc14480ab03ee194c2c3913900e2029c20c83db0ec6109c012928904b60afc1c390b707990afe389828e8517079c09f80f700e2061c05080a7051202ac0fb84190ec6109c389828b051f1fdc29384c085170a2498a41f78e2615ec0fb82b70e22400c0cd930d0516238c472916f11b1061e055828903ce1c4c066813f01ee018417981870ac615ec0fb871102620a2c44e8a6d11c90a260f3871305120a3c066813f01ee459c0c3c2f3030e066c03880cd0142029c0f38653083211ac1ef8fb5057d0bce03880cd0142029c0f382b7084e1d8c20c87f707be147c15fcff90ad615bc8dc428f8e26137a144c0f5019a137a124c06313560924143c13902c22cfc645424980c6090c12492d1066909260318b248487018c50b42418b2212fc2c042358b2216b48f5420d88d6194a0f9c063049608120f2c72b06f20d3206cc1930312117406c41e18bde0d220e7d04101f105ae5e88de9164d058603192a681f701141fe40cf973a0e345e440c58e5a135c41640af83c243ba03ac7232521014e0298c4e80d32dc400ec0c5003a000c00d807503c601a430b90cd212e2f5c10d80cf147e02bc6258c0b0616073a057c0cb00362f9c51f82830436219c07d84eb04861b5c0b080af0ea216dc215416192aa132207dcfef21360c2c51940cf8196185c4338bd7003643345f381b51f460f3c16182c1226e1b5c4aa835b16921a4c25a4069818a000c00e801b00ea01a436084de80d3032c5f386c10c4a491c51f806906162c54625406999ca01a460584f525650316001801b0d820074065800300362f9c5e28bc315ae495403ac00315c900760018ae50006007403a80c5189630342238e8c818b01d406281e503ba296a062c00300ea0314605801d14a90316001801d22221f5440e807511862f0a03ac003003a01d451a8b8516f6077400d9111219a1f4c5c0883d049101d60f58468803b018c5aa830b158d000e5b88003003a01d403188e1044e2cc410d8a2116aa2d045608b570d7a01d409c90a911c2018c510821b16aa089c5988b4115822d5c1ca8da8813b127494d407580ea2ea473580cb0d7a02744d282e70e62301413685951166177c1ac8b0706a10276115822904ba373486683dd230101d60128e6b13ce0fc484b89a500ea234c1c38b4107220e2415e8a9917e202843e2407587e2269484b82ff004a234a00ec1e316e2000c00e8b1f17862f145d480630edd007603a801d019649643608025013a0fc4062842d24fe24d409c90b705fd031680083a915f22c7a04ec6c1019649644d292eb244e1f1480083a880eb01d40f380cb013a4bac816409d813a01d40f380cb045240b424e83a30e26130204ec07503ce032c28a809d134a0b9c3088466813b01d400e822b2562410c01292a30e3e2ea203ac1e70196058403a822b045203140678515105600a42c3809d1eea07cc22085812562009412b8596818b01d411481e701960e74062929b0142066c46e8a9b075611ac14491d5080a008c32240c583ce0314050902c818b079c065807504ae0094113822b04360074329858708d60274854934f0512165c2c0864f0d0e17a204ecd4f1f3901d60f380cb110a04c400e8075013a01845e28d0d147d027694d802305e501d606582e7050e2694396816103ce0e042c386532536008c4cd80a725063e5a00ec387003a01d4062401da66a00741c380cf013a031658f8393179102760f380cb08ee44e494d85870ca500765418391163d000e5b881e30006007203ac8291349000e1c3809f019601d417b8003212e2694173880305ba1cb430a882909ee0274184820d0e1e03149518bc70ca5031664083b4813b0d641f78dcc8007089c04e83f106b21af4001409d870e027c03a82f7013a031460c82cf04b21324260823512f1031604e8387013e01d417b86c1099231e411a80c50d8d02761c3809f00ea28cc17b802502d613d455785c308923b7203ac0cb03ce166c05583d90b9500765b880cb1a462dc404e82290bd6078c00e807307e2095c0b580cb206a00a403a83a510ce09fc07d80ed1f3901d601281291aee321c03a416b804a032c11a86c70d0e2d8c38740fb84fe0b2a00ecb71013a17ac0f1801d01e6031606585d30e1e15dc11486c9018a24ac5eb91850d821302062c099018a027c5e28241147d00762f58b71003a114c11a91fb04e100760948b71013a089c2f5820d04aa05ac11a80fb08ca40f400e87791d9105ae40b90a905823fc207dc0cb041a1c3c321863f04162c1c956864116a63084166409d8bd62dc40f180fb02d6032c17389a5051e0afc1848353013a000a15fc2c101e505ae06582e704fe269430a872d1006425c0b5842b074a0afc26f8ad71df9) (ReplayFast.packedGroup 6 0x9c1cd83290022042c00c80ad0e021bec2ca82170176056c28381f08177190c380802707360ca400f87050d5e02940568345015f167c2084027814a1c1420d80090742029405687050e02009c1b640ad814e190c1938011235a0e6c10c8369073a1c141178f850e021bec1c38099014a45fc8d183bb015a10941e586a502723592056c3bb18e5029e38282b4814b0024052839b0169029632180090d95026e16881e30da10196263869700a5015603288248013002409040538e021bec1d340098012061201cc063223d009e09c83ec80130d2c01380390a4e014c8ff805300aa082c12a80090072009c37f80a7013618f433284bf02320b7405d405580a6009c2ca80390df200241cf80a720422fa4166897300aa02941ad40558ae213f405f405380a6002405389fc80a70e7c164802700721be437f84eb00121944053871300aa014c0528119074e25b44e1867f0d3e3fcc42c40a58afe13da029c055073e269c053809b059e02b401c818903260574029826d08ba00a416480270df2149c2b2856f0ae20a4c89c831b2556177c06c87870a7101560ae805304da00e40538713004e0e7c16482830df206ac80c89a701360b3c05681890326117401481970dfe149c28f805503960b8c1d381b1022a12a423d40558136117420c84c280a700e41cf82cf0326062405682c9134e009c37c86ff0a4e00240ae80a7013613f402a805305060b7c17081ab032a10641d382270901014e11c892702ee129408c40398012057401380a700a6052c0af8053004e052c1cf82c9014a19ac2bf80af0071057e1f8835b165e26f20a5c59504aa47345f4880e80a7014c1cf9059014e026c389901905d2425c1768f7b128e1f5c0c589e3261a0dfc79040bb8c86199417d40a5814a2ff420840538012029c4de40398ea215fc1538292801305741cf8027014e0d2c4678009059e0b240569263226e416436b8f070a723ea404d835b06b22aec8e98b0508c60c6c7bc805304d90026467834b004e002401c80a5017604fe74a8e8d082a3a4205dc51f0a4e1bfc7fc859f0d56449a004c027119e0e7c053803f001212541668541226d02be1d7823280730d2c1cf8027014e026c167803917ba165435e835b0bbe449c1ac8f69034e0d42013c0bb014e1c4c01380af0606136473840af815e496c09f80af004e061c82f8bde827f009c1a58187014e1c4c09f8387073a052c82189e31ce2018c475830d1921052e01380af030e029c04d81358ea204d209fc70d015f04fc7d180bb015e147c053871313c6052c6a0803d09a60dbc2b6882905d5052e4fc8e9d1cfe36dc15c8fbc827f147c9318bd70c5502ee013834a815f066c1ce839f0a3e410c3158d40804f052c05d839d073e410c053871313c627e405d839d073e0e1c057816d004e061c11f80a70dce05bc156813f1a4a06340e389aa8297029c05d839f06060e74057816d02be1c4c0a582ad117d052e4db814b13c502ee05380af004e1c4c0b682cf133225cc0af81870306069427589d4815f009c05380af073e0e740cd80bb1a4a063c24f88af1365063e057839d017634940cd816d004e029c38986e702de138469285e705f204fa0c6cdb71cce35ac584920b24dd02ee0b68027031a02bc0cd8187047e05bc05d418d815e0e7c0c2c0a713f102ee80f82a4815f057c053809b0e1a063404680af0b660d6419d8659067e44e40569288815f02ec38684eb013205b40af80a70e2606140ae80ad015e26f42b68c5106d502be06e84d90e9202bc4e841858e1a13ac4fc8184831b1c34275882902da057c0c380a70e260b245d9835913aa42b418141838d420d620b6c0a70e261364746818704aa098c130815f014e1c4c0b68cf103060e7c98e84c8830704e4181881306de06820b6c0a7232e26bc16e8a6b073e35044148b8882bf1b140c383530ea2009c053809b0e26057c1cf8b631fea1c3498e882912a6064427586d30daa05b412a820b139a16ec0c189bd11a9060e387890d058d05b61cf816d10524c743868ff50306061c053809b059e0b24056818923b21c3c163822b039604542dd89cc830b275426c912109b22a1a0c1c6d92649057e05389f90243029c389829c804f06640908187014e026c013839f02ba2d8c16782cd1ed21c3498e8829007e063c0c2822302be120c3a881a111f9009e0538187031a009c38981831d621c32013c26104ce096c04d87510b2e060c0138c948307060c895419994f20cba0c6c121014e06343a88199263a254c4118af70daa10144fc840c833304840cc82b483430ba484b8838831b06840c381f704ba066492d818d073a048405381d50caa0a320eac2e903a907de0cc905f073a04840c380a703ee43d43cf8569243e0d641a881cb054507de0908187014e066459781d4832b0b7c29b4187830e06540318e8c832b029c38984d8830f061c0ca80a7103506560ca8387030e029c38989ab164a42943ea881d0e262c9422780e8838f1c4c59284eb089e2dda0cac70d09d6061c0538713032a206c4ea419580c60a720c3c34b073e0d6c4a986d50e1a3fd405381871ff2071a0c3c39f059a498c6a0413f9b6e35ac4248ea681eb03d4969890681eb078c0318300814f079c05380f5018e033409f851f0ef904fe05382b48243065425540a7827e032c0558187014e3ea42878909119d)) (q (ReplayFast.packedGroup 6 0x4ec0718059039606ec0fc825f02e105f60168145175228fc7d681bb038610c415782d100d2273c428883a828b060c7d680771aea01640be84bb031205140868cf4831305f425d80e300b2072c0dd81f9027610740c48171983605c20c4c18300ee3eb443b86ee82e30cb40b8814703063eb403b8d75047e089c0c5417d805a05f40a184c082fb060c7d680771aea33d402c810d1d8d05c60a3869b005a060c07182951f5a01dc6ba8059039606ec0e181f90686161c19388ff1fca0c8c21882af030e18c432584bb248e3f842998171030a12220b8cd750a6613940b8817d0066370a0b8c4e502fa370c8c88ee4823f07e44fe841d183500b6016811f0bb900b612c8fad1b7e047c06e818d044e096420e818301c63eb403b80590262086c0fc85bd005a1a0c19b87bf109e05c40c491430d462f520c4c0dd0b7a10e452041718262086c0fc8fad00b201dc0718183083a096408f818d044e03740168683066e1efc42785bd096e05c45e68749261105c634186a2805b08fc6ba8033052a08043cd876b0b7a28ec5cb8745031e2e540ee84b711fe2e4c0c483d31f820c3402289c9005a43340b8418f972e1d1451d823f037604c42de818f027a061c4e484551719063e51d81df11fe2e4c0c483d317163f0402283e510e1063612c823f083a060c0718fad00ee35d402c81cb0376070c2d781f909460cb409d83431836062e4de818999ba39846d883571ced04be09d8c1a823f10747d681cb037612f407b811789b23b42071c41d01c5040e50b8b27222a2c5a071c12f0b5e44a42de80e304a62d2c0818b27163a481c4d5410381c616bc894825316963eb40318e6d1ce233741f285bd0919038e7d680e31f5a04c41dd8b4b06062c6c4d58a1702262c9a071c1cb05d601f609c8e6a80ef01f403b803b007e003c7d680590b5e08ec1a390bb1cd6058430582cf1efe106c2e284990a860ee203bcfad00b2040c03e85af217607e401485d90b2601dc0b08e6a80ef0a04165808f00ee160a03ec25f1f5a33a47d682591b7e06ec0e58fad04be062407b823f0b5e107c8948edb00c6038c03e8b3b008a3b3203ec0e30312018c11f8fad00b2040c12c825f0b5e107c8948edb0b1e080c3cb87b3005e045c08f807d028a089c4de407d8376070c0a184bb00fa16d4768411f890a08fc0dd81c3098a3b640a1807d05a23b44310830e822f3eb42d78189047e0164081841f1db6045c098821b031626444f6811f13d62704113814513ae12ec56089ee8317107c24984991da631342ac40e39f5a06240718ed083133eb4735404184be096416580411841061e364929e830b245c1868aa4830716bc20f4181a01a07a40ec900f033905e6019885682ef001c3c9416f86b2106c807864482db2bb41784165952e11242198c35187a295c8128c3e82b72f3452181650ebd043e00d80ed01d601c408785870c72194c36484e302b605561a1815482bf028432c856282b7451c4e2853e82972edc5e28c8f0f4a2f02093cc1306b5048e422884b000a1e741048de7010e36aa090d13f02f104763708348823709342c48354822b4654187410b85ba29aa042c063164d01b60858115140901ae0f39103056e2a6c0d28123034500b6036806b005a021208ac11b1479042e08d8a7e81b3078438d40d1804609a2067c1471b4a0b2a064c12903ce1452027c543026901363e7804f0099030e06785e8818300bc68d40bf8c6603fc08e40bb9e4e3c4c1f28cfa815f0b2c42e905b0be22de432740ad84ce4b1a026c04d0ac5029e50a83a91d81004624c841a801707f400585650b2219ac338859506b23de41ad80bb067a0cec03880730022030c0f58dcc802301cc0fe80cd0e2e4a8c18d83d10989002e01380af0c861b6491b82d70652007c87680ad00220c9491081fd0ce61be400581eb037a002405f82c90d7a29bc053802508dd029e16481eb017603b406880a7024e465c1ea843a817f02bc32186d90652004436b86f9001607ac013800907f20302057c00b03d606e40138009015e1d4437f835b017e487413180f311660e0c35780c181822b745198693075a243a060ceef18de3bc205fc027015e1d447bc800b03d602fc0768999059e020a05fc0af0ea2002c0f581bb0176190c33c8491083e131c2d688f881773de461c40af804e030438540a781e612b4263400b8c86009c005872109da0cec36c81d106ea03dc4b0801a8017190c053802703fa032405780bb00161b2416486bd06b23de41ad80a50caa09ba05dc0af0192009c16782cd01761af41ac835b04161dca05dc027015e0b340638643014e06fc87691d303621bfc20840af838a009c05790490176349406680c7038a03044bf40bb8c86071401380af20920ca40088009039614fa057c0c70396190c05381810a2615bc2bf8f7906b602bc2ea826e815f0d6418d81fd06b6194c07940ad852a2ecc81b82a8814f0b5c0658a90814b007c18d829280cb3fe422140278df61c0438280ad004e45fc052888b00c902963808705004e45fc0539215015a1bec32181fd0afa02943a186d1015e109435e84c1069e08948da82990b6e085442040af898e1324455852f25460d3c9a88c38814b19ac33884c8804f02b438287010c860294013839b06521abc00f80bb067a02ba05dc02707361c1435780a5017625a416540bb8c86) (ReplayFast.packedGroup 6 0x39c2039c497016d00e600a8061179e00e450b80e910321e041b38b17050e01cc004816b1d4901ce00a8039179e285c03080e910321e041b38b17050e01f201cc0151649009e013806d06b20fc466c8015003601cc03b806d19b20054031801b00e601d426f82ad0072133c075815f1cfd01d60f3801b08c2131a036ccd9003601cc013806300ea020c752806d00122292041c075004e018c2568cd9002a018426f8153010204cc1d8801b070e4cc40d782f3057902065f2844d17c501d6013806307e2336400a80750102002407c8e948103006c039807780da137c06690970576093c4b34075804e336400a807500c600242238039039e3a9203ac01b00e6111c036c2ad22ca1112013c3f10106005600d8073002a01b401384ad00ee4964063807480ef07ac25d801680db01dc00a802703d6006c039835900da397429f406d946e01b401383f1002a01dc040851706b21d4c26286970a9e3502040c7531422002c29d406d80ee0054094802500d9005e05b80170a7d01f64b18b9e80ef005409283a9142a009c66c8025096e01dc4cc80d480ef006c038802500e602dc0db808d188201f200ac02703d6006c0388073001201dc07580810a4612f42ab83590e4615e400a408180ee0284075800903d6006c039808b1b4e232c28c85b30aa60adc04086570ad603142a440818116146400480771b4e03ac06480810302052a045c009004e01dc8fd80eb019207ac00d80710aae03d436180c281030024013807723f603ac06480a103d6006c04088af01ea0832040c009004e01dc8fd80eb019202840f5801b00e6369c28c85b3056e195c23e91d102d6018c1e18f2480ef496400481eb003601c403981c5018e0204291861900ee14a40fd808a8103031c004802707e2006c038807300ea0d6429d81fd16521c5c4b2808080eb28dc3aa86b122fe156c6a0402780ea091c00d802523e202fc03a802703d601c403980eb1536127400a846b01ae05246d391d50aae44dc3aa83df02dd035e05f801b01d600948f8807103d601d40468069093a12cc3b1802703b227c43d38ec1132e4cc205fc075003601cc8b28075146e3ea401383a9142a2c2a03ac0bf00ea009c1d482a9142a009406acc87164d02fe03a8a3724b2031c05f885b0ef902fe03a9259018e006c01291f10ec628dc013807100e6022c28c877c811707ac2ab819f0e46246c94840778a4643c203ac027003600948f881eb00e203ac05f80770a462a6c2ab806b0b0e01d203bc0eb004e07ac012801b00e628541d480b7011610b403b85450e3d02fe0758027003600948f88071019202fc3aa80c300db0ea403640c381d6127426240bf81d60324013801b004a47c40f5807100e645fc6d388cb00da146454d849d0b0e0df422f81c900fb1c7c03bc1b3183d01b650a8406804f006c01291f103d601c403980090ea601b41d086d911ae02fc22c8027081e28442908b3700ee4004075842d06e601f42b4859715fe095c8da8409098901f6004801b004a47c40398f97021e01f423640778ea60024036801b00e600948f880710742235c05f8459004e2844290840f071e28dc06185671f2e0a8403b40c387fe350205fc0090ea60e3c18f8a371f5202fc061921b0ace140c92c40c388260d8c35240bf863e28dc7d480c280db00243a9838f03d60d740369137063e02fc061c521082102fe00480c3017e1a9420940bf817e2664335921a817f002400d802523e201c403991270a0602fc36c88d703a20e0410c81550e41030e00487090daa1b6403b80bfa4ba281c585406d80121d4c1c7806d24361654109807700c621aa03bc6a51ae901b65d9801b00e201cc21e80090ea60e3c03681250d4901b616c8d7680d3194c075858680830b9439881f904620d340dd812e805b3b44735802d00324d1411f84310b16018c0208dbf079235d40bc85bd01aa343c76d87930f321fe48cd80bf1da501066748dbf1d9a035407d402d8032060c2d78003047a00b40208d750b7a33d408880690d2212146ba819300da245c55284571da101060c1802d090a00649a285af047a162c6ba821b0b7a01042e98cf501ba01dc16f846b099207a408f407791ee0b2c08140418b5e17540fc80410b5e006411e86d1030600b49a28d75000616f467a811100d206f406c82ea80d3074406b848d00b310fc7684041830600b400c85af047a35d400180410d0e33d434881110c92045c3aa855510e901062b48b66805b16bc20f80190b5e08f40208059005a079c0db4059886203ca020c333090a35d401681eb19ea1a44768852b09aa3e8c26f402d819611ac3c6400383f2070c0dd8fad00b201dc0718183005a01a49a28431055e0b440208187000604343c6404180d2070c0dd82af01c600b4089818300ee3eb40e5821b008204342c3813102ba041c3c680c2826303746ba85bd154a1d143c68a3f1f6e2e42020c05900d2038c01681131f5a01dc10d81f900822db46ba85bd023f262406e8aa5030a1d142b0811f0fa2214c2788a3a823f3edc3b6404180b201a49a281c303760abc0718077008101a60348227031901a609d8143005a044c0c1807700b23eb42de90bb0bb60b443778069178a28fc4e78ae5177e2e8c06e4113805a038c02c81cb037604c40a28a3f178a2ea40be813b02e242ec1688069023e044c4e7417182fa))) (q (q (ReplayFast.packedGroup 6 0x343c16986628003112470580011c7900fe00b8a0f003600d404780b7052a009c12d8a6b232e001c22481ff00760b241c3802501b608fc0f78061007e01242c483e30002387c1e081010c76011c16a8d590066343c3c987b7062e0c6413a827700be1e4409b804b0b3a1f0c19b4047861e1ebc3d880050f2a081468787a91ab900062d082d3062a28e400080471586046a024c08f14d6012201bc7f9006d01268cb84491b0e00cc10087970f660c3c1698e20807f005c507801b006a023c05b8295004e096c5358007007600947288017141e006c01a808f016e0a54013825b14d6465c224823f07c6393c6b0858900c203f468787930f6e1fe418b8bcb1f8e35448cc81d70d09001e01a8017011e02dc507801b052a009c12d8a6b0076393400b8a0f004a006c01a808f016e0a54013825b14d600ec01f919701b608fc0f78061000e3d447148f5b1b264a641e080ff0c7616342f280331a1e08843c987970662001427d87910f6609e42d1830f06ca187c1f58054800f005c5078025003600d404780b7052a009c12d8a6b007600fc11f8589000e343c6c04007802e283c01a808f016e006c14a802704b61e4c0248d95000e356a024c7930ff23e6400b8a0f003600d404780b7052a009c12d8a6b047e012471589131ea63e6c7a08421006d01263c980071c3900fe6b88ebb1c1a3af471f803302ee1f6201dc2c3160900de8cc821d0942132c4b591b8804f03b401280db011e08fc0ff91f104d601a42138e6b1da235d43478d0f0f2e1ecc01390b708921cec2dc935108460c3c7e782d10171009e6ba868f1a1e1e5c3d98f870229005e8e08017004a139c7994017803607fc2de803b238203b401f8049002e00542de8f6300c6006c12d80ed01d6036c2c4823f006a028c0368f251c3a187403987930f2e001c3d988311c9a1bcc0fd82c305a2195c38f81d108e21da42f085ff1529005e2de8589007647040ff801b01da00fc02480271ec6018c075823f006a005c03680370f2601ce68785351b0101b61f18f0908163c4201bc0a30b7a3d8c03181ff01da00fc12d807101d63c947138e1d0c3a001c72681fb01063604019919d0235009e7b180631cbe006c12d80ed00e203ac11f8035065a18142568027014601b426284c711d205946c08d0f0f263e6401b406d82861a5c5504049803607fc2de803b238203b401f825b00e203ac01a8c1510be01240a184e31541012600d91c103fe16f401d80ed007e305401a8049088601b4257853e80db4a8c2c4823f052a1d943ca875d119e16642de823f149e1402024c01b238207fc2de803b01da00d45be85b100e603b401f803501da01c407580a30f06096c556885f182a129c02491a316fa183c39685970c9e02445c3404989762d7201fc071216e09ac60a935108863e8c23086f680774704467801b007600fc11f867b04b6388c2d08284807f3a3476f825b232e4a3400e807705863c0201dc01b006a00ec78a867b082a42e412d8f1707e6465c946807709d23bb201dc0ed003601c4075840b1d1a018c30e8b450cf62534364825b08d60f142c38e1d1e3e360475a85a100660efa01bce1d00923c2a007c00f007e00ec1a082ce801f00ec007803f059e452c15a40138be23502008c803212e0d7a007c9f902c2004c007803700762c1c005801080731a342e984288017097401186bb133a0d6456f800b22e1004e0b0803f006e09c44fc80890045003e4fc800f02c200fc01b803b255a0074011812903ce00243ed86770d761292007c037007603cc01b803f02c209c413485af027200ec009800f060600e42e980bf06922f5c4828d408073058401b803f04e209a4181822700da086c2de89fb0e923edc01c40319bb200c46a1407d8b5e26741ca919680ef0e1c04f84f480db018c03b89ac8073018c7e68a28803b01b400e81610272269411590a90e22005401c825d04aa008c597857f100d00e600e816102722694115871100720a3c0b08139167e269410d806313e900e600a83e8803b005400e808b0272058403e89a50452086c0658711011a1b0403184c7013a29bc01c8ac116b62daa046c13902c22cfc4d2821b003a0ac400a86c08117007409c89a500c6022c01283f1143a0ddc2688ee68117007403180f3013201f45158683145204e4854827302c22694114821b01961c44045849d144645b43df884f0aa22872045ca2d14de05040eb8acb0fa21f543e687c10f121f1c8b683370dea288c0d68a1b02fe13cc28884ff144e28842178a24803b090c00e84bd003a058409c89a5045642a4388808b011a173c011408d81164ac405387110272022c0b0929f2152028404640a783ce029a05fc11d22620d22050c6bf023a1ab44da408d88ca09c2045c139134a0fc4012801d00fa04cc85480631292094c26f8da900c229b45b0401d8196032400e4083878a12cc32980ee803b0074036c0631635007600a82d1003a01b40b08139134a08a4065871101060274260408380c62f3c06d824914dd01b60b0808300da47ec011408382c204e44d2822b2152020c22884bb17f242da041c2d1003a1d540f581392152032c03184bb07322fe41558253053d01f60b08139167e018c58b4077861a2cd203ac01b00e21dea01ccb6121f22da200ac03900c6009c00a80251cea39cc03a861b062501d601c8063004e) (ReplayFast.packedGroup 6 0x465a00bc2c317ae282a001c017000609740ae800509ea3b02001c017000a057400188290ace049c36b84f500d1000e2b380170b260b3c16491d9003e0cbc00183cf072e19ea001c0030699007e38680170b2615a48bd82c91a4a487c735867b0f1a44dc28d8ab0802f164c7e2839b000a16bc36c856709ee20a408485dd232e007c00b40058082097412f8005004e089c409805d03f2057401a8ff105861b24016870c806b010412e8005004e4d447d18813012e1c742078116804f001402e93510e76010412e825f0b5e07e48e28fcf003e009c01c85d30976183c01a874b01e5009e1cd8fcf1a4a1a5c8db865505ea487c0278e8d23a2037402a8035096e2f1401389ce80ab43340a6404f8232150c4578fb5093e01944e0401f84ba1cec8e28fcf00ba051c0fc804d059e0b2432a91d9014a042402c4005808209740a381f9000a013c1168055009a0cbc16782c90caa4764084801f00b31b2401a4055809e010412f814714b2097480f81f902ba1b9c1cd822500aa06f40e5807b0d3604d42d28d25017608fc14a82030f3220d483980730ab901561cd804f00820974112800504be338405d814714b2407c02a89bd129e03da02ac23f052a1b9c34d8203137a1e6407b883503d648642ae404f800a010412f8ce104ba16bc11e89bd00a207ac0a68ed0800b010412e913f000a20a4386804f044e09740ae802d058d001689f8041028e09740ae80050622015402c82eb058620e202cc0cb05be2cca02ad13f009f43ac02c4005808208fc0a3825f14b2407c14a825d009e080c3c980050caa44fc114822705a207e40ae899b019e496c801802d0d9210fc72680871e2900b6839802c809f01040a3825f0176296412e823f03f20a54373869b070a174c356804f013618c40824041805217743a8815d00821cec7c7930707ae0174108854d00aa12ec045814303da38940f2408b91ba3fc202ac70d0bba1d440ae8054808317743a88bef0b5e051c0fc8e250d5a01040068019011a20a427b808b189e1b642b9849a811b010400c85dd0d5a38945f7887707360ca424d913f011a282c7f8408d93fa3382020c1471c4a42ec045839b227e16bc11d881f05a202ec52c85dd0d362fbc80f815d052a1b9c670808d05c2033c80189fd0d820104054922b09be130406081230a0902362ee86ad0692150c15a88dd13f9022e712815d105224dc2df8a330dbe1124444407b898e23a4262407385360aaa034c4351ff201a2037c22b212d005e00b8e8c80ab12e425d899e809b1d441c28abe808f0904359899c806b136402a4029803600a41338b83004a04aa014c0ad00f50086014802100220c0c7b14029806a00a44ae4035804242dc0088cf12682317c7b14029802233c495a8035016600867b18cf10052008400882cb12ba26f2010c01119e20084023804d137a0b2489f8fd500e50136678802987ea42da010c011151e33c2008cf630042004485b4021805208dc30786130e5a1cc472f913f19e2005401090b700ea1af40d4853d01060ad494580ae8043170400d802101460fec04b8a37056a0b2c498852d00ea0132014ccf1002a42dc6788075010a14f2008ccf10036098429e808b227e0044042801c8023022c89f8cf10036098495a80290272004403782ca802333c41f8808b227e00a409c80110e4e006c130853d025618bc0004011a56a314426f8011006a01cc613402999e24ad4628808b227e1c4400d83f100520ba401a806e811726f4678801b023208dc130853d00c6022c5278b268117006c130808590aa020e055800080e704ac7d483b280df004c1af406d8c3a0212032c06501e501ae13e800d0f9101a67778a711de9014e35c841f15be16ac2d4805280bf23d489b4055937a3a32026cb6312ad012e1c68ba0805300a4114880480930f9c66a4007800e006a023c1cd009900fe01781f2803f007c0ba403b856e024a01bc711060900ce2a3803b006e015401f854709be033401984eb02c6079c02383fb009608dc396851d0092073407b40558a8e45448ad404b8066151c26f84eb006e033402383fb02c6178c0f3803f0382012c36b85410a3a01bc2ba80488097151c26f84eb006600dc0668047007e079c0b181c100d60fec20b915102e60124436851d08e602ac1b0849f179e48544b34047905a1cb4859403f806e00cc2a384df007e058c0048047046e110c1fd804b22a2254428689428097079c0e084eb00961302024ca9b0091012e2f180cd027a127402440478a8e13ac0198037007e058c396927d0522011a024c1e70a5203c2023c1e709be03342eb85e2807f151c01dc509088e2a7a01bc54709b100ce223844d09de3072013c457040d005e26f823709b1000600d81ff006a005c0478a0f016e03ac03880ed052a009c12d8a6b000e00ec16480330a6a0002019c08f016e11ac36485750af6101420191bd01ce137426d81d100de08dc09f81190d7a2b6c1d2400781da07f40344001802e283c047801b006a02dc14a802704b629ac012823f007600047468ac51d26001c6af8e3b1c5a38e40198d0f0c36448c3c98bcb006e38d2003cdff158a35a47328e951a1e1e4c2d081ef0bca3a3c1e091c8800300d400b808f016e07fc507801b052a009c12d8a6b00760b241c3802501b608fc0309197000e112401f80011d7e35cc7078e410b1a)) (q (ReplayFast.packedGroup 6 0x17438c827305060b0c38e8657012a142c23a86c103a62ae45fd838b02ae424c637804702fe00143c2913d18c5001e00080090196000c26f86c1004a24d40104001800203cc003800f00320b3a007c00101e6006400082b50002001c1658b390006003c0da80f30a4a076c0088d41002621543f392db012e44dc1fb8b8f146e150c3298b7913b6059a007c00f00024b1a007c001036a046400380f30a4a01d41f882cb1a82025c7d485f116f200e411b4007800200540794001803e0024001801b00aa00240018449002e2bac00080a3000e01c40048003089202a40558075058a0b0401d89b0800300240018449148602ac076801b019a003c004800308920184000814d004e12f447480dd096e056a013c0090006112405592dd1aa9006e0018009089210cc5dc4017800608fc00d8009088e10cc2248ad9219a4af2001d19714ea000c11f801b02c206d4055809900121b0426f8a9f001a0c2c6118bf30e9e00cc0ab838b029d000e53a8027232e0074065800301e60b3c92c812d212e00aa001ca75005a09cc01382b7232e00740148009019642fc160800314fe00bc10d83f101ee1b040e9802b02a605ec00b825d00ee020464381f502660c1c5f9402f801242fc84b810b00560394360807700023222001c02d14ea465c00e82c10012000c84b830901c9000e53a8027232e0074054802d05820a0414182b70052002485f802f005605ec7d182970452025432b850b04e23b0403e89f7009a000a017c02d14ea465c00e82c1217e1b040128001256e2ec2016ca75004e465c00e928d17ae00ac360812d0591009e53a9197003a00bc01383f101e61b04161802c805f032c84b82e700560b0c92c402794ea31148cb801d0052032c1c3802717622b8c5cd81d702da055c5c6854b005e086c2f6402f8fa21f0451e813310c645b417e80dd175609cc25d802d97ae00ae26f8008805300240659047001a09fc94684df03d649647ce80510d91009e85f8a7e803301d496340178c2e2cfa006c617208d0026015802905a2003400485ad004e3a3411f802d19e63b44131801704ba3764793901d1c3a425c01f80430f263e643fc821f065a00bc25083dd1026015c00c805b04fe1b1425391b71e3e0cac75a9199090a122c2438d810b8e3c82017c02900123b4412e800d212e12c2016c20f1eb900ae7688e2500133a34527800900523c8c013802b1da235040168255021500b67468d41004e00ac11f8d4305a2376491487970f660c3c0708cf304b6042a004c00d00461724013802d05863bbc1608dd9005209fc7918e8d149e00ac11f8f250b0a0b440318cf3005e00fc3cb87950f661d7437980310b9a019c525838b071a28240048a62806308fc2af804b05b500b60068813005100ae0068e8d00f22bac1288cf2805300a4746400d9d1a0034014c0231379003674682d1005a3b44792800d04c6098412a8f230042293c6798e1d0b0a037a006c00d003633ca006ce8d006a3c2c022802d1da20ef40118e8d1fb221840ac8017001a00ac6a18d811e4e03844d18881048a3874035858b1d6a00a407e87bb0ec201fc4ae8e4c805b00b46ec82d11da208fc7858e8d1e4a16340188cf3007e1e4c3ca8f990eba3e6c0248e1d04ba3c8a018cf0b1d1a4bcc1f88f230042293c0a88e1c805b3b4400d8cf31e4a3c2c7468dd90b1a00fc3ca875d009238947914029865a0ce49288eb480473b440148037004603b40188e8d00c63764016823f004a3c8c91287970f6606ec06d802705960fc47928d410026293c04b8e1d0de604542d082d10042046c5bc869b007313e41ac4023806e079c0dc8027005a43ac11f80291bb2036c746806319e603cc0518ed100463c9400b858d1e4609b4527803f109a1e5c78587b318e21bcc16891c5124202246c088c509222a9201bced1006e2d2c312847919e600b40148dd901b63a340318023002e3c8c136884d26a23c2a01bc0291bb2009c04180291bb2009c94b852508f20212016ced11d1a00a46ec801b19e6092c5758e25149d00a60168027005203cc0548cf31d1a3b441fc80359e46293c1288aea805b00b412a8ed0805b009c01480f3058239346798f2501b63a3470e83b71e46098c768402980ea3b42013c0291d1a0584013825d1da1009e7468161047e04e40318e1d0052009c6ec802d05a2425c17680d31da2005c133901d19e6010c017845b0b4e413c785402d9d1a058401480270606009400b80d0805300a4792402784ca00b40138f24805b33cc2c98e1d1d1a04e472682e905a640dc74680631a86076c37540278052096452e802680533a340368f22804f26e46a0401f803a322a007c00f078d005e00b801f0d721774012800b9696002a00fc6b9083e16a42ba86550ae20c845c1401780a6007c20f85a90aea1ae432a8571064208d400b85a90b5e15d42b886550b2200a42ee82b5016a009c01e82c904d200b42ba85710b2201bc2668121160a43f405e402da0063f541d94027a3f202c401b8c4f011e25ec1d9843f0cd1005e00f841f0b5215d435c86550ae20c842d782350b2213641d982b5016a47e400b9097189e00f4164805f137612442ef401f883e1ae40048ade802f278c80183b2800716bc00185d48027004c1654003a0a2000c2b3801f002e007c2c982cb05c2000c20d8543063a257200fce6b000a) (q (ReplayFast.packedGroup 2 0x3e0078003219a008c21b8ba6801f008c2268bae801b00047354007800200168d78003802a00040018005010636d2002c00100ea39aa001cb9f00030004004800301e6032c92c84df212e0fc496340038002007400480cb217e1c440018099014602a42248447000e425c30b816917ae3e8c89f8297001a) (ReplayFast.packedGroup 1 0xc0008008800700242258449000500060008afa8007274c000c001001e000c0034001800600040028bb080070034001800b1c49)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29468 : (runProg 6 (evenMask 217) (s29468,get4 s29468 0) p29468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h32 h34 h38 h76 h88 h90 h96 h98 h100 h102 h104 h108 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s29468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z885 u26 26),(R Z4906 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1919 u102 102),(R Z5762 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2806,(R Z7312 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3993 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1052,(R (R Z5107 u26 26) u90 90),Z1052,Z1052⟩,⟨Z2134,(R (R Z6194 u34 34) u98 98),Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R Z7518 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4376 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1193 32),(R Z5300 u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u38 Z2359 38),(R (R Z6867 u104 104) u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3216,(R (R Z7716 u104 104) u118 118),Z3216,Z3216⟩⟩,⟨⟨Z702,Z4720,Z702,Z702⟩,⟨Z1496,Z5481,Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R (R (R Z7130 u34 34) u98 98) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z939,(R Z4945 u76 76),Z939,Z939⟩,⟨Z2002,(R Z5782 u100 100),Z2002,Z2002⟩,⟨Z2875,(R (R Z7359 u34 34) u98 98),Z2875,Z2875⟩⟩,⟨⟨Z275,(R (R (R Z4068 u26 26) u76 76) u90 90),Z275,Z275⟩,⟨Z1082,(R (R Z5154 u100 100) u120 120),Z1082,Z1082⟩,⟨Z2189,(R Z6459 u28 28),Z2189,Z2189⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z7548 u88 88) u104 104),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z492,(R Z4432 u100 100),Z492,Z492⟩,⟨Z1280,(R (R Z5334 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2386,(R Z6932 u88 88),Z2386,Z2386⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R (R Z7750 u34 34) u98 98) u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z720,Z4769,Z720,Z720⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R (R Z5529 u26 26) u90 90) u120 120),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R Z7188 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3500⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3831,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z971,(R (R (R Z4975 u26 26) u76 76) u90 90),Z971,Z971⟩,⟨Z2038,(R Z5840 u120 120),Z2038,Z2038⟩,⟨(R u113 Z2946 113),Z7420,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4172,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1108,Z5193,Z1108,Z1108⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z6554 u34 34) u98 98),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3115,(R (R (R Z7633 u28 28) u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z556 79),(R Z4560 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1376,(R Z5375 u100 100),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6993 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),(R (R Z7780 u104 104) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4806,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5567 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2661,(R (R Z7231 u28 28) u104 104),Z2661,Z2661⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1010,(R (R Z5051 u76 76) u120 120),Z1010,Z1010⟩,⟨Z2096,(R Z5869 u120 120),Z2096,Z2096⟩,⟨(R Z2990 u26 26),(R (R Z7489 u28 28) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z365,Z4292,Z365,Z365⟩,⟨Z1168,(R (R Z5223 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2342,(R (R (R Z6796 u34 34) u88 88) u98 98),Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R (R Z7672 u28 28) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4644,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1454,(R Z5412 u120 120),Z1454,Z1454⟩,⟨(R u49 Z2515 49),(R (R Z7072 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4866 u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1817,(R Z5595 u120 120),Z1817,Z1817⟩,⟨Z2700,(R (R (R Z7255 u34 34) u98 98) u118 118),Z2700,Z2700⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3724,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z889 u26 26),(R (R Z4918 u76 76) u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1926 38),(R Z5769 u100 100),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z2815 63),(R Z7319 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4012 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1064,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1064,Z1064⟩,⟨Z2143,(R Z6294 u88 88),Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R (R (R Z7522 u34 34) u88 88) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4396 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1199 32),(R Z5311 u120 120),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u38 Z2363 38),(R (R Z6891 u34 34) u98 98),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3225 u118 118),(R (R Z7733 u34 34) u98 98),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z706,(R Z4733 u76 76),Z706,Z706⟩,⟨(R u32 Z1502 32),Z5504,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2545 49),(R (R (R Z7135 u34 34) u98 98) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z949,(R (R Z4949 u76 76) u120 120),Z949,Z949⟩,⟨(R Z2024 u104 104),(R (R Z5786 u100 100) u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2882,(R Z7380 u104 104),Z2882,Z2882⟩⟩,⟨⟨Z285,(R Z4098 u76 76),Z285,Z285⟩,⟨Z1086,Z5173,Z1086,Z1086⟩,⟨(R u108 Z2218 108),(R (R Z6494 u34 34) u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3100 108),(R Z7553 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4452,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1286 u90 90),(R (R Z5338 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2395 u102 102),(R Z6948 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3252 127),(R (R Z7755 u34 34) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4784,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R (R Z5544 u26 26) u90 90) u100 100),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2621 113),Z7193,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,(R (R Z4988 u76 76) u120 120),Z980,Z980⟩,⟨(R u38 Z2042 38),Z5846,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2955 113),(R (R Z7434 u34 34) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4242 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5204,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z6560 u34 34) u98 98),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3124,(R (R Z7641 u28 28) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R Z587 u44 44),(R Z4574 u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1388,(R Z5381 u100 100),Z1388,Z1388⟩,⟨(R Z2475 u44 44),(R (R (R Z6999 u34 34) u98 98) u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7800 u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4813 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,(R (R Z5571 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2668,(R (R Z7238 u34 34) u98 98),Z2668,Z2668⟩,Z3602⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,⟨(R Z1017 u88 88),(R Z5063 u100 100),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2109,(R (R Z5915 u34 34) u98 98),Z2109,Z2109⟩,⟨Z2997,(R (R Z7501 u28 28) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z379,Z4306,Z379,Z379⟩,⟨(R Z1177 u88 88),(R (R Z5231 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2347,(R (R (R Z6819 u28 28) u34 34) u98 98),Z2347,Z2347⟩,⟨Z3194,(R (R Z7687 u28 28) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),Z4660,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1478,(R Z5416 u120 120),Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R (R (R Z7085 u34 34) u88 88) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3352⟩,⟨⟨(R u79 Z788 79),Z4884,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1837,(R Z5644 u120 120),Z1837,Z1837⟩,⟨(R u113 Z2738 113),(R Z7270 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u90 90),(R (R Z4927 u76 76) u100 100),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u38 Z1933 38),(R Z5774 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2847 127),(R Z7332 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4034,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1074,(R Z5128 u100 100),Z1074,Z1074⟩,⟨(R u108 Z2165 108),(R (R (R Z6363 u34 34) u88 88) u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3057 127),(R (R (R Z7527 u34 34) u88 88) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4406 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1235,Z5320,Z1235,Z1235⟩,⟨Z2367,(R Z6903 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3233 63),(R (R (R Z7739 u34 34) u98 98) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z711,(R Z4744 u76 76),Z711,Z711⟩,⟨(R u32 Z1514 32),(R (R Z5514 u26 26) u90 90),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2569 113),(R Z7154 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,(R (R Z4956 u76 76) u100 100),Z960,Z960⟩,⟨Z2029,Z5823,Z2029,Z2029⟩,⟨Z2912,(R Z7400 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z295 u102 102),(R Z4120 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1090,Z5177,Z1090,Z1090⟩,⟨Z2229,(R (R Z6536 u34 34) u98 98),Z2229,Z2229⟩,⟨(R u108 Z3107 108),(R (R Z7564 u88 88) u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z512,Z4468,Z512,Z512⟩,⟨Z1356,Z5345,Z1356,Z1356⟩,⟨(R Z2399 u102 102),(R Z6956 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3257 127),(R (R Z7765 u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4791,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),(R (R (R (R Z5548 u26 26) u90 90) u100 100) u120 120),(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨(R u113 Z2632 113),(R (R Z7203 u28 28) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,(R (R Z5017 u76 76) u100 100),Z989,Z989⟩,⟨(R u38 Z2046 38),(R Z5851 u120 120),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2965,(R (R Z7450 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4259 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1129,Z5210,Z1129,Z1129⟩,⟨Z2318,(R (R Z6567 u34 34) u98 98),Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R (R (R (R Z7645 u28 28) u34 34) u98 98) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4586 u100 100),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1393,Z5395,Z1393,Z1393⟩,⟨(R Z2479 u44 44),(R Z7034 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3291 127),(R Z7820 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4822 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1788,(R (R Z5579 u26 26) u90 90),Z1788,Z1788⟩,⟨Z2682,Z7245,Z2682,Z2682⟩,Z3616⟩⟩,⟨⟨⟨Z173,Z3883,Z173,Z173⟩,⟨(R Z1022 u88 88),(R Z5078 u100 100),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2115,(R (R Z6062 u34 34) u98 98),Z2115,Z2115⟩,⟨Z3008,(R (R (R Z7505 u28 28) u88 88) u104 104),Z3008,Z3008⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4314 u26 26) u90 90),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1183,(R Z5244 u120 120),Z1183,Z1183⟩,⟨Z2351,(R (R Z6839 u34 34) u98 98),Z2351,Z2351⟩,⟨Z3198,(R (R Z7693 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨Z683,Z4672,Z683,Z683⟩,⟨Z1482,(R (R Z5424 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R Z7100 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3397⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4892,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1873 38),(R Z5665 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2745 113),(R Z7277 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R Z4939 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1940 38),(R Z5778 u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2855 u120 120),(R (R Z7343 u34 34) u98 98),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z247,Z4044,Z247,Z247⟩,⟨Z1078,(R Z5150 u100 100),Z1078,Z1078⟩,⟨(R u108 Z2175 108),(R (R Z6411 u34 34) u98 98),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3068,(R (R Z7532 u88 88) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z463,(R (R Z4414 u26 26) u90 90),Z463,Z463⟩,⟨(R Z1260 u26 26),(R (R Z5328 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2378,Z6908,Z2378,Z2378⟩,⟨(R u63 Z3238 63),(R (R Z7745 u34 34) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z716,(R Z4758 u100 100),Z716,Z716⟩,⟨Z1534,(R (R Z5520 u26 26) u90 90),Z1534,Z1534⟩,⟨Z2594,Z7177,Z2594,Z2594⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z966,(R (R Z4963 u76 76) u120 120),Z966,Z966⟩,⟨(R u38 Z2034 38),Z5830,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2930 49),(R Z7405 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4140,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1094,(R Z5187 u120 120),Z1094,Z1094⟩,⟨(R u108 Z2271 108),(R (R (R Z6543 u34 34) u98 98) u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3111 108),(R Z7614 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4496,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1369,Z5351,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6980 u28 28) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7769 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4796 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),(R (R (R Z5563 u26 26) u90 90) u120 120),(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R u113 Z2636 113),(R Z7212 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1000,(R Z5037 u76 76),Z1000,Z1000⟩,⟨Z2050,(R Z5863 u120 120),Z2050,Z2050⟩,⟨Z2977,(R Z7470 u104 104),Z2977,Z2977⟩⟩,⟨⟨Z349,Z4282,Z349,Z349⟩,⟨Z1141,Z5218,Z1141,Z1141⟩,⟨Z2330,(R Z6762 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3154 127),(R (R (R (R Z7650 u28 28) u34 34) u98 98) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4634,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5402,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2509 49),(R (R Z7058 u34 34) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z7829 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z762 15),(R Z4862 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1812 u100 100),(R (R Z5583 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R (R Z7250 u34 34) u98 98) u104 104),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z3976 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1045,(R Z5099 u120 120),Z1045,Z1045⟩,⟨Z2125,(R (R Z6130 u34 34) u98 98),Z2125,Z2125⟩,⟨(R Z3015 u90 90),(R (R (R Z7512 u34 34) u88 88) u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4344,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1189,(R Z5273 u100 100),Z1189,Z1189⟩,⟨Z2355,(R (R (R Z6846 u34 34) u98 98) u118 118),Z2355,Z2355⟩,⟨Z3209,Z7701,Z3209,Z3209⟩⟩,⟨⟨Z691,Z4704,Z691,Z691⟩,⟨Z1492,(R (R Z5430 u26 26) u90 90),Z1492,Z1492⟩,⟨(R u113 Z2535 113),(R Z7121 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3418⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4898 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z5692,Z1911,Z1911⟩,⟨(R u38 Z2769 38),(R Z7293 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z886 u26 26),(R (R (R Z4907 u26 26) u76 76) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1920 u102 102),(R Z5764 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2808 63),(R (R Z7313 u88 88) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3994 u26 26) u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1053,(R (R Z5108 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2135,(R (R Z6195 u34 34) u98 98),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z7519 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1194,(R Z5304 u120 120),Z1194,Z1194⟩,⟨Z2360,(R Z6881 u118 118),Z2360,Z2360⟩,⟨Z3219,Z7727,Z3219,Z3219⟩⟩,⟨⟨Z703,(R Z4724 u120 120),Z703,Z703⟩,⟨Z1497,(R Z5485 u120 120),Z1497,Z1497⟩,⟨Z2541,(R (R Z7131 u34 34) u98 98),Z2541,Z2541⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R Z4946 u76 76),Z940,Z940⟩,⟨Z2015,(R (R Z5783 u100 100) u120 120),Z2015,Z2015⟩,⟨Z2878,(R (R (R Z7360 u34 34) u98 98) u118 118),Z2878,Z2878⟩⟩,⟨⟨Z276,(R Z4072 u76 76),Z276,Z276⟩,⟨Z1083,(R Z5156 u100 100),Z1083,Z1083⟩,⟨(R Z2212 u44 44),(R (R Z6466 u28 28) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7549 u88 88) u104 104),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z503,Z4440,Z503,Z503⟩,⟨(R Z1282 u90 90),(R (R Z5335 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2387,Z6935,Z2387,Z2387⟩,⟨(R u127 Z3248 127),(R (R (R Z7751 u34 34) u98 98) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,(R (R Z4770 u26 26) u90 90),Z721,Z721⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5530 u26 26) u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2607 49),(R Z7190 u28 28),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3832,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z974,(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),Z974,Z974⟩,⟨Z2039,Z5843,Z2039,Z2039⟩,⟨(R u113 Z2947 113),(R Z7423 u28 28),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4180 u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1110,(R (R Z5194 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z6555 u34 34) u98 98),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3116 108),(R (R Z7636 u28 28) u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4562 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1381,(R Z5378 u100 100),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6994 u34 34) u98 98) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7795,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4809,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5568 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,(R Z7234 u28 28),Z2664,Z2664⟩,Z3578⟩⟩,⟨⟨⟨Z150,Z3875,Z150,Z150⟩,⟨Z1011,(R (R Z5055 u76 76) u120 120),Z1011,Z1011⟩,⟨Z2104,(R Z5870 u120 120),Z2104,Z2104⟩,⟨(R Z2991 u26 26),(R Z7490 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z372,Z4294,Z372,Z372⟩,⟨Z1171,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1171,Z1171⟩,⟨Z2343,(R Z6797 u88 88),Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R (R Z7683 u28 28) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4648,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1464,Z5413,Z1464,Z1464⟩,⟨(R u49 Z2524 49),(R Z7080 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3327⟩,⟨⟨(R u15 Z767 15),Z4879,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1824,(R Z5613 u100 100),Z1824,Z1824⟩,⟨(R u49 Z2706 49),(R (R Z7256 u34 34) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z902,(R Z4920 u76 76),Z902,Z902⟩,⟨(R u38 Z1927 38),(R Z5770 u100 100),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2820 63),(R (R Z7322 u34 34) u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4018,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1070,(R (R Z5113 u26 26) u90 90),Z1070,Z1070⟩,⟨Z2146,(R (R Z6310 u34 34) u98 98),Z2146,Z2146⟩,⟨(R u127 Z3050 127),(R (R (R Z7523 u34 34) u88 88) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4400 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1200 32),(R (R Z5313 u26 26) u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2364,(R Z6894 u104 104),Z2364,Z2364⟩,⟨(R Z3227 u118 118),(R (R (R Z7734 u34 34) u98 98) u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z708,(R Z4735 u76 76),Z708,Z708⟩,⟨(R u32 Z1503 32),(R Z5506 u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2546 49),(R (R Z7136 u34 34) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3458⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨Z950,(R Z4950 u76 76),Z950,Z950⟩,⟨(R Z2025 u104 104),(R (R Z5787 u100 100) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2883,(R (R Z7381 u104 104) u118 118),Z2883,Z2883⟩⟩,⟨⟨Z287,(R Z4100 u76 76),Z287,Z287⟩,⟨Z1087,Z5174,Z1087,Z1087⟩,⟨(R u108 Z2219 108),(R (R Z6495 u34 34) u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3101,(R Z7556 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4454,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1287,(R (R Z5339 u26 26) u90 90),Z1287,Z1287⟩,⟨(R Z2396 u102 102),(R (R (R Z6949 u34 34) u88 88) u98 98),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3253 127),(R (R Z7756 u34 34) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4785 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),(R Z7195 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3519⟩⟩,⟨⟨⟨Z113,Z3849,Z113,Z113⟩,⟨Z982,(R (R Z4999 u76 76) u120 120),Z982,Z982⟩,⟨(R u38 Z2043 38),(R Z5847 u120 120),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2956 113),(R Z7442 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4244 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5205 u120 120),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2295,(R (R (R Z6562 u34 34) u98 98) u118 118),Z2295,Z2295⟩,⟨(R u63 Z3126 63),(R Z7642 u28 28),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4576 u100 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1389,Z5391,Z1389,Z1389⟩,⟨(R Z2476 u44 44),(R (R Z7000 u34 34) u98 98),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3272 63),(R (R Z7801 u104 104) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,(R (R Z5573 u26 26) u90 90),Z1770,Z1770⟩,⟨Z2669,Z7240,Z2669,Z2669⟩,Z3613⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,⟨(R Z1018 u88 88),(R Z5070 u120 120),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2110,Z5943,Z2110,Z2110⟩,⟨Z3002,(R (R (R (R Z7502 u28 28) u34 34) u88 88) u98 98),Z3002,Z3002⟩⟩,⟨⟨Z380,Z4308,Z380,Z380⟩,⟨(R Z1179 u88 88),(R (R (R Z5232 u26 26) u90 90) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2348,(R (R Z6822 u28 28) u104 104),Z2348,Z2348⟩,⟨Z3195,(R (R Z7688 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),(R Z4661 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1479,Z5417,Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3357⟩,⟨⟨(R u79 Z793 79),Z4885,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1840 u34 34) u44 44),(R Z5647 u120 120),(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R u113 Z2739 113),(R Z7274 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z912 u90 90),(R (R Z4934 u76 76) u120 120),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z1934 38),(R Z5775 u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2849 127),(R (R (R Z7333 u28 28) u34 34) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1075,Z5131,Z1075,Z1075⟩,⟨(R u108 Z2166 108),(R (R Z6374 u88 88) u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3061 127),(R (R (R Z7528 u34 34) u88 88) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4408 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1248,Z5323,Z1248,Z1248⟩,⟨(R u38 Z2368 38),(R Z6905 u28 28),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3234 63),(R (R Z7740 u34 34) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z712,(R Z4746 u76 76),Z712,Z712⟩,⟨(R u32 Z1515 32),(R (R Z5515 u26 26) u90 90),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2571 113),(R Z7155 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R Z4958 u76 76),Z961,Z961⟩,⟨(R u38 Z2031 38),Z5824,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u49 Z2920 49),(R (R (R Z7401 u34 34) u88 88) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4128,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1091,Z5183,Z1091,Z1091⟩,⟨Z2230,(R (R Z6538 u34 34) u98 98),Z2230,Z2230⟩,⟨Z3108,Z7584,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z518 15),(R Z4476 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5348,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R Z2400 u102 102),(R (R Z6957 u88 88) u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3259 127),(R (R (R Z7766 u34 34) u98 98) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4792,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u32 (R (R Z1628 u28 28) u31 31) 32),(R (R (R Z5549 u26 26) u90 90) u100 100),(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u32 (R (R Z1628 u28 28) u31 31) 32)⟩,⟨(R u113 Z2633 113),(R Z7204 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z995 u28 28),(R (R (R Z5018 u76 76) u100 100) u120 120),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2047,(R Z5854 u120 120),Z2047,Z2047⟩,⟨Z2966,(R (R (R Z7451 u34 34) u98 98) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4260 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1130,(R Z5212 u100 100),Z1130,Z1130⟩,⟨Z2319,(R (R Z6738 u34 34) u98 98),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R (R (R Z7646 u28 28) u34 34) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,(R Z4588 u100 100),Z618,Z618⟩,⟨Z1429,Z5399,Z1429,Z1429⟩,⟨(R u108 Z2492 108),Z7038,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3293 127),(R (R Z7821 u104 104) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z758,(R (R (R Z4823 u26 26) u90 90) u120 120),Z758,Z758⟩,⟨Z1789,(R (R Z5580 u26 26) u90 90),Z1789,Z1789⟩,⟨Z2688,(R Z7246 u118 118),Z2688,Z2688⟩,Z3617⟩⟩,⟨⟨⟨Z179,Z3885,Z179,Z179⟩,⟨Z1023,Z5084,Z1023,Z1023⟩,⟨Z2116,(R (R Z6063 u34 34) u98 98),Z2116,Z2116⟩,⟨Z3012,(R (R Z7509 u28 28) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4315 u26 26) u90 90),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u32 Z1184 32),(R Z5248 u100 100),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2352,(R (R (R Z6841 u34 34) u98 98) u104 104),Z2352,Z2352⟩,⟨Z3200,(R (R Z7694 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨Z688,Z4680,Z688,Z688⟩,⟨Z1483,(R (R Z5427 u26 26) u90 90),Z1483,Z1483⟩,⟨(R u113 Z2532 113),Z7104,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4893,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1885,(R (R Z5669 u100 100) u120 120),Z1885,Z1885⟩,⟨(R Z2750 u118 118),(R Z7290 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z4940 u76 76),Z917,Z917⟩,⟨(R u38 Z1944 38),(R Z5779 u100 100),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2871,(R Z7346 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z261,Z4048,Z261,Z261⟩,⟨Z1079,(R Z5151 u100 100),Z1079,Z1079⟩,⟨(R u108 Z2178 108),(R (R (R Z6454 u28 28) u34 34) u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3071,(R Z7533 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z472,(R (R Z4416 u26 26) u90 90),Z472,Z472⟩,⟨Z1273,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1273,Z1273⟩,⟨Z2380,(R Z6910 u104 104),Z2380,Z2380⟩,⟨(R u63 Z3239 63),(R (R (R Z7746 u34 34) u98 98) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z717,Z4762,Z717,Z717⟩,⟨Z1535,(R (R (R Z5522 u26 26) u90 90) u100 100),Z1535,Z1535⟩,⟨(R u49 Z2595 49),(R (R Z7178 u34 34) u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z967,(R (R (R Z4966 u26 26) u76 76) u90 90),Z967,Z967⟩,⟨Z2035,(R Z5832 u120 120),Z2035,Z2035⟩,⟨(R u49 Z2932 49),(R (R Z7409 u88 88) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,Z4160,Z300,Z300⟩,⟨Z1095,Z5189,Z1095,Z1095⟩,⟨(R u108 Z2274 108),(R (R (R Z6544 u34 34) u98 98) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3112,(R Z7615 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z550 79),Z4498,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1370,(R Z5353 u100 100),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6982 u34 34) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,Z7773,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),Z4797,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,(R (R Z5564 u26 26) u90 90),Z1659,Z1659⟩,⟨Z2645,(R (R Z7213 u88 88) u118 118),Z2645,Z2645⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,(R Z5038 u76 76),Z1004,Z1004⟩,⟨Z2055,Z5865,Z2055,Z2055⟩,⟨(R Z2987 u26 26),(R Z7471 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z353,Z4284,Z353,Z353⟩,⟨Z1142,(R Z5219 u120 120),Z1142,Z1142⟩,⟨Z2338,(R Z6791 u118 118),Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R (R (R Z7651 u28 28) u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4636,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5403,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2510 49),(R Z7061 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R (R Z7830 u104 104) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z763 15),(R Z4863 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1813 u100 100),(R (R (R Z5584 u26 26) u90 90) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2697 u100 100),(R (R Z7251 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3980,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1046,(R (R Z5102 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2130,(R (R Z6131 u34 34) u98 98),Z2130,Z2130⟩,⟨(R Z3016 u90 90),(R Z7513 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z406,(R Z4360 u120 120),Z406,Z406⟩,⟨(R u32 Z1190 32),(R (R Z5274 u100 100) u120 120),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u38 Z2356 38),(R (R Z6847 u34 34) u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3210,(R Z7710 u118 118),Z3210,Z3210⟩⟩,⟨⟨Z693,Z4708,Z693,Z693⟩,⟨Z1493,(R Z5466 u100 100),Z1493,Z1493⟩,⟨(R u113 Z2536 113),Z7124,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3420⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4901 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,(R Z5702 u120 120),Z1912,Z1912⟩,⟨(R u38 Z2770 38),(R Z7307 u88 88),(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,(R (R Z4911 u76 76) u100 100),Z887,Z887⟩,⟨(R Z1922 u102 102),(R (R Z5765 u100 100) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2811 63),(R Z7316 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z3996 u26 26) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1057,(R (R Z5110 u26 26) u90 90),Z1057,Z1057⟩,⟨Z2136,(R (R Z6254 u34 34) u98 98),Z2136,Z2136⟩,⟨(R u63 Z3037 63),(R (R Z7520 u88 88) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4392 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1196 32),(R Z5307 u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2361,(R Z6883 u118 118),Z2361,Z2361⟩,⟨Z3222,Z7729,Z3222,Z3222⟩⟩,⟨⟨Z704,(R Z4728 u120 120),Z704,Z704⟩,⟨Z1499,(R Z5491 u120 120),Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R (R Z7133 u34 34) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R Z4947 u76 76),Z941,Z941⟩,⟨Z2016,(R Z5784 u100 100),Z2016,Z2016⟩,⟨Z2880,(R (R Z7361 u34 34) u98 98),Z2880,Z2880⟩⟩,⟨⟨Z281,(R (R Z4084 u76 76) u100 100),Z281,Z281⟩,⟨Z1084,Z5167,Z1084,Z1084⟩,⟨(R Z2214 u44 44),(R Z6478 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R (R Z7550 u88 88) u104 104) u118 118),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4444,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1283 u90 90),(R (R Z5336 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2390,(R Z6944 u118 118),Z2390,Z2390⟩,⟨(R u127 Z3249 127),(R (R (R (R Z7752 u34 34) u98 98) u104 104) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,(R Z4781 u120 120),Z722,Z722⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5531 u26 26) u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2609 49),Z7191,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z976,(R (R (R Z4977 u26 26) u76 76) u90 90),Z976,Z976⟩,⟨Z2040,(R Z5844 u120 120),Z2040,Z2040⟩,⟨(R u113 Z2952 113),(R (R (R Z7424 u28 28) u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4188,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1119,(R Z5198 u100 100),Z1119,Z1119⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z6558 u34 34) u98 98),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u108 Z3117 108),(R Z7639 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4568 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1382,(R (R Z5379 u100 100) u120 120),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6997 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7796 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4810 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5569 u26 26) u90 90) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,(R Z7235 u28 28),Z2665,Z2665⟩,Z3579⟩⟩,⟨⟨⟨Z158,Z3876,Z158,Z158⟩,⟨Z1012,Z5058,Z1012,Z1012⟩,⟨Z2107,(R Z5872 u120 120),Z2107,Z2107⟩,⟨Z2992,(R (R (R Z7491 u34 34) u88 88) u98 98),Z2992,Z2992⟩⟩,⟨⟨Z377,Z4298,Z377,Z377⟩,⟨Z1174,(R (R Z5228 u26 26) u90 90),Z1174,Z1174⟩,⟨Z2344,(R (R Z6799 u88 88) u104 104),Z2344,Z2344⟩,⟨Z3175,(R Z7684 u28 28),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),Z4652,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1465,Z5414,Z1465,Z1465⟩,⟨(R u113 Z2525 113),(R (R Z7083 u28 28) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3347⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4880 u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1825,(R (R Z5614 u100 100) u120 120),Z1825,Z1825⟩,⟨(R u49 Z2707 49),(R Z7263 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z903,(R Z4922 u76 76),Z903,Z903⟩,⟨(R u38 Z1928 38),(R (R Z5771 u100 100) u120 120),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2826 63),(R Z7325 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4020,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1071,(R (R Z5114 u26 26) u90 90),Z1071,Z1071⟩,⟨Z2155,(R (R Z6311 u34 34) u98 98),Z2155,Z2155⟩,⟨(R u127 Z3051 127),(R (R (R (R Z7524 u34 34) u88 88) u98 98) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4402 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1202 32),Z5315,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u38 Z2365 38),Z6901,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3228 u118 118),(R (R Z7735 u34 34) u98 98),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z709,(R (R (R Z4737 u26 26) u76 76) u90 90),Z709,Z709⟩,⟨(R u32 Z1504 32),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2548 49),Z7142,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z951,(R Z4951 u76 76),Z951,Z951⟩,⟨(R Z2027 u104 104),Z5818,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2884,(R Z7398 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z290,(R Z4104 u76 76),Z290,Z290⟩,⟨Z1088,(R Z5175 u120 120),Z1088,Z1088⟩,⟨(R u108 Z2223 108),(R (R Z6534 u34 34) u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3105 108),(R (R Z7562 u88 88) u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z510 u90 90),Z4456,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1341,(R Z5342 u100 100),Z1341,Z1341⟩,⟨Z2397,(R (R Z6952 u88 88) u104 104),Z2397,Z2397⟩,⟨(R u127 Z3254 127),(R (R Z7758 u34 34) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4786,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z7199,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z983,(R (R Z5015 u76 76) u100 100),Z983,Z983⟩,⟨(R u38 Z2044 38),Z5849,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2958 113),(R (R (R Z7446 u34 34) u98 98) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4257 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5208 u26 26) u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2312,(R (R (R Z6563 u34 34) u98 98) u118 118),Z2312,Z2312⟩,⟨(R u63 Z3127 63),(R (R (R Z7643 u28 28) u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4578 u100 100) u120 120),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1390,Z5393,Z1390,Z1390⟩,⟨(R Z2477 u44 44),(R Z7018 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7817 u118 118),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4818 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1782,(R (R (R Z5574 u26 26) u90 90) u120 120),Z1782,Z1782⟩,⟨Z2670,(R Z7241 u104 104),Z2670,Z2670⟩,Z3614⟩⟩,⟨⟨⟨Z166,Z3881,Z166,Z166⟩,⟨(R Z1019 u88 88),Z5073,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2112,(R (R Z5990 u34 34) u98 98),Z2112,Z2112⟩,⟨Z3003,(R (R Z7503 u28 28) u88 88),Z3003,Z3003⟩⟩,⟨⟨Z390,Z4310,Z390,Z390⟩,⟨(R Z1180 u88 88),(R (R Z5233 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2349,(R (R Z6829 u34 34) u98 98),Z2349,Z2349⟩,⟨Z3196,(R (R Z7689 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),(R Z4663 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1480,(R (R Z5419 u26 26) u90 90),Z1480,Z1480⟩,⟨(R u113 Z2529 113),(R Z7089 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3359⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4886 u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1843 u44 44),(R Z5650 u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2743 113),(R Z7275 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,(R Z4937 u76 76),Z913,Z913⟩,⟨(R u38 Z1938 38),(R (R Z5776 u100 100) u120 120),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2850 127),(R (R Z7336 u28 28) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4038 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1076,(R Z5135 u120 120),Z1076,Z1076⟩,⟨Z2172,(R (R Z6394 u88 88) u118 118),Z2172,Z2172⟩,⟨(R u127 Z3062 127),(R (R (R (R Z7529 u34 34) u88 88) u98 98) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,(R (R (R Z4410 u26 26) u90 90) u120 120),Z455,Z455⟩,⟨(R Z1256 u26 26),(R Z5324 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2375,Z6906,Z2375,Z2375⟩,⟨(R u63 Z3235 63),(R (R (R Z7741 u34 34) u98 98) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z714,(R (R Z4748 u76 76) u120 120),Z714,Z714⟩,⟨(R u32 Z1516 32),(R (R Z5517 u26 26) u90 90),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2576 113),(R (R Z7156 u104 104) u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z964,(R Z4959 u76 76),Z964,Z964⟩,⟨(R u38 Z2032 38),(R Z5825 u120 120),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2921 49),(R Z7402 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4134 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1092,(R Z5184 u120 120),Z1092,Z1092⟩,⟨Z2241,(R (R Z6539 u34 34) u98 98),Z2241,Z2241⟩,⟨(R u108 Z3109 108),(R (R (R Z7590 u34 34) u98 98) u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4482,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5349 u120 120),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2401,(R (R (R Z6972 u28 28) u34 34) u98 98),Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R (R Z7767 u34 34) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4793,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u113 Z2634 113),(R (R (R Z7205 u34 34) u88 88) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,(R Z5031 u76 76),Z998,Z998⟩,⟨Z2048,(R Z5857 u120 120),Z2048,Z2048⟩,⟨Z2968,Z7458,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z344 79),Z4264,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1132,Z5215,Z1132,Z1132⟩,⟨Z2326,Z6749,Z2326,Z2326⟩,⟨(R u127 Z3152 127),(R (R (R Z7648 u28 28) u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4624,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5400 u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u108 Z2493 108),(R (R Z7043 u34 34) u98 98),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3296 127),(R Z7827 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4824 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,(R (R (R Z5581 u26 26) u90 90) u120 120),Z1808,Z1808⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z7248 u34 34) u98 98),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3618⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3886,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1037,(R (R Z5088 u26 26) u90 90),Z1037,Z1037⟩,⟨Z2119,Z6087,Z2119,Z2119⟩,⟨(R Z3013 u90 90),(R (R (R Z7510 u28 28) u88 88) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4316 u26 26) u90 90),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1185,(R Z5269 u100 100),Z1185,Z1185⟩,⟨(R u38 Z2353 38),(R (R Z6842 u34 34) u98 98),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3201,(R (R (R Z7695 u34 34) u98 98) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z689,(R Z4684 u120 120),Z689,Z689⟩,⟨Z1490,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1490,Z1490⟩,⟨(R u113 Z2533 113),(R (R (R Z7108 u28 28) u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3412⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4894,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1886,Z5689,Z1886,Z1886⟩,⟨(R u38 Z2761 38),Z7291,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R (R Z4942 u76 76) u100 100),Z935,Z935⟩,⟨Z1978,(R (R Z5780 u100 100) u120 120),Z1978,Z1978⟩,⟨Z2872,(R (R (R Z7355 u34 34) u98 98) u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u38 Z262 38),(R Z4058 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1080,(R Z5152 u100 100),Z1080,Z1080⟩,⟨Z2181,(R (R (R Z6455 u28 28) u34 34) u98 98),Z2181,Z2181⟩,⟨(R Z3092 u44 44),(R (R Z7539 u88 88) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4418 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1274,(R (R Z5332 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2381,Z6914,Z2381,Z2381⟩,⟨(R u63 Z3241 63),(R (R Z7747 u34 34) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z718,Z4763,Z718,Z718⟩,⟨Z1536,(R (R Z5525 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u49 Z2596 49),(R Z7181 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),Z969,Z969⟩,⟨Z2036,(R Z5835 u120 120),Z2036,Z2036⟩,⟨(R u113 Z2940 113),(R (R Z7413 u34 34) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4164,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1096,(R Z5190 u120 120),Z1096,Z1096⟩,⟨(R u108 Z2280 108),(R (R Z6546 u34 34) u98 98),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3113 108),(R (R Z7616 u104 104) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4502 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1371,(R Z5360 u120 120),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6985 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7774 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4799 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5565 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z7227 u28 28),Z2647,Z2647⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,(R (R Z5039 u76 76) u120 120),Z1005,Z1005⟩,⟨Z2083,(R Z5866 u120 120),Z2083,Z2083⟩,⟨(R Z2988 u26 26),(R (R Z7472 u104 104) u118 118),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z359,Z4286,Z359,Z359⟩,⟨(R Z1153 u31 31),Z5221,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2339,(R (R Z6794 u28 28) u88 88),Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R (R Z7670 u28 28) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4638 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1447,Z5406,Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R Z7066 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R Z7831 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4864 u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1814 u100 100),(R (R (R Z5585 u26 26) u90 90) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z7253 u34 34) u98 98),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3986,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1048,(R (R Z5103 u26 26) u90 90),Z1048,Z1048⟩,⟨Z2131,Z6155,Z2131,Z2131⟩,⟨(R Z3017 u90 90),(R Z7514 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4368,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1191 32),(R Z5289 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u38 Z2357 38),(R Z6865 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3213,(R Z7714 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z694,(R Z4709 u120 120),Z694,Z694⟩,⟨Z1494,(R (R Z5470 u100 100) u120 120),Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R (R Z7128 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4902 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,(R Z5706 u120 120),Z1913,Z1913⟩,⟨(R u38 Z2773 38),(R (R Z7308 u28 28) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z888 u26 26),(R Z4917 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1923,(R Z5768 u100 100),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R (R Z7318 u88 88) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4002,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,(R (R Z5111 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2142,(R (R Z6255 u34 34) u98 98),Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R Z7521 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4394 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1197 32),(R Z5310 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u38 Z2362 38),(R Z6887 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3224 u118 118),(R Z7730 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z705,Z4732,Z705,Z705⟩,⟨Z1500,(R Z5503 u120 120),Z1500,Z1500⟩,⟨(R u49 Z2543 49),(R (R Z7134 u34 34) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z948,(R Z4948 u76 76),Z948,Z948⟩,⟨Z2019,(R Z5785 u100 100),Z2019,Z2019⟩,⟨Z2881,(R Z7363 u104 104),Z2881,Z2881⟩⟩,⟨⟨Z284,(R Z4092 u76 76),Z284,Z284⟩,⟨Z1085,(R Z5169 u120 120),Z1085,Z1085⟩,⟨(R u108 Z2217 108),(R Z6483 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3099,(R (R Z7551 u88 88) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R Z507 u76 76),Z4448,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1285 u90 90),(R (R (R Z5337 u26 26) u90 90) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2393,(R (R Z6947 u28 28) u88 88),Z2393,Z2393⟩,⟨(R u127 Z3250 127),(R (R (R Z7753 u34 34) u98 98) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,Z4783,Z723,Z723⟩,⟨(R Z1551 u90 90),(R (R (R Z5543 u26 26) u90 90) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2610 49),(R (R Z7192 u34 34) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3847,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z977,(R (R (R Z4978 u26 26) u76 76) u90 90),Z977,Z977⟩,⟨(R u38 Z2041 38),Z5845,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2953 113),(R (R Z7432 u28 28) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4194,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1123 u88 88),Z5201,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z6559 u34 34) u98 98),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3119,(R Z7640 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R Z586 u28 28),(R Z4572 u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1387,(R Z5380 u100 100),Z1387,Z1387⟩,⟨Z2454,(R (R Z6998 u34 34) u98 98),Z2454,Z2454⟩,⟨(R u63 Z3270 63),(R Z7799 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4811,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5570 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2666,(R (R Z7236 u28 28) u118 118),Z2666,Z2666⟩,Z3589⟩⟩,⟨⟨⟨Z159,Z3878,Z159,Z159⟩,⟨Z1016,(R (R Z5059 u26 26) u90 90),Z1016,Z1016⟩,⟨Z2108,(R Z5907 u28 28),Z2108,Z2108⟩,⟨Z2994,(R (R Z7494 u88 88) u104 104),Z2994,Z2994⟩⟩,⟨⟨Z378,(R Z4302 u120 120),Z378,Z378⟩,⟨(R Z1176 u88 88),(R (R Z5229 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2345,(R Z6818 u28 28),Z2345,Z2345⟩,⟨Z3177,(R (R Z7685 u28 28) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),Z4656,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1471 u31 31),(R Z5415 u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2526 113),(R Z7084 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3351⟩,⟨⟨(R u79 Z786 79),Z4883,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,(R Z5635 u120 120),Z1828,Z1828⟩,⟨(R u49 Z2719 49),(R Z7265 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,(R (R (R Z4923 u26 26) u76 76) u90 90),Z906,Z906⟩,⟨(R u38 Z1932 38),(R Z5773 u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2846 127),Z7329,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4024,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1072,(R Z5124 u120 120),Z1072,Z1072⟩,⟨(R u108 Z2163 108),(R (R (R Z6362 u34 34) u88 88) u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3056 127),(R (R (R Z7525 u34 34) u88 88) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4404 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1205,(R Z5317 u100 100),Z1205,Z1205⟩,⟨(R u38 Z2366 38),Z6902,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3229 u118 118),(R (R Z7738 u34 34) u98 98),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z710,(R (R Z4741 u76 76) u100 100),Z710,Z710⟩,⟨Z1510,(R (R Z5513 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R Z7143 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z952,(R (R (R Z4952 u26 26) u76 76) u90 90),Z952,Z952⟩,⟨(R Z2028 u104 104),(R Z5820 u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2885,(R (R Z7399 u28 28) u88 88),Z2885,Z2885⟩⟩,⟨⟨Z294,(R (R Z4112 u76 76) u120 120),Z294,Z294⟩,⟨Z1089,Z5176,Z1089,Z1089⟩,⟨(R u108 Z2224 108),(R (R Z6535 u34 34) u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3106,(R Z7563 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4460 u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1355,Z5344,Z1355,Z1355⟩,⟨(R Z2398 u102 102),(R Z6955 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3256 127),(R (R (R Z7764 u34 34) u98 98) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4789 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R Z7200 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z986,(R (R Z5016 u76 76) u100 100),Z986,Z986⟩,⟨(R u38 Z2045 38),(R Z5850 u120 120),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2961,(R (R Z7447 u34 34) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4258 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5209,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2315,(R (R Z6566 u34 34) u98 98),Z2315,Z2315⟩,⟨(R u63 Z3128 63),(R (R (R Z7644 u28 28) u34 34) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4580 u100 100) u120 120),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1392,(R Z5394 u120 120),Z1392,Z1392⟩,⟨Z2478,(R (R Z7020 u104 104) u118 118),Z2478,Z2478⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7819 u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4819 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1786,(R (R Z5577 u26 26) u90 90),Z1786,Z1786⟩,⟨Z2671,Z7244,Z2671,Z2671⟩,Z3615⟩⟩,⟨⟨⟨Z167,Z3882,Z167,Z167⟩,⟨(R Z1021 u88 88),(R (R Z5074 u26 26) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2113,(R (R Z5991 u34 34) u98 98),Z2113,Z2113⟩,⟨Z3005,(R (R Z7504 u28 28) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R Z400 u88 88),Z4312,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1181,(R (R Z5234 u26 26) u90 90),Z1181,Z1181⟩,⟨(R u38 Z2350 38),Z6835,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3197,(R (R (R Z7690 u34 34) u98 98) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z671,(R Z4664 u120 120),Z671,Z671⟩,⟨Z1481,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1481,Z1481⟩,⟨(R u113 Z2530 113),(R Z7091 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4887,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,(R Z5651 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R (R Z7276 u104 104) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z914 u90 90),(R (R (R Z4938 u26 26) u76 76) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1939 38),(R Z5777 u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2852 127),(R Z7340 u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4040 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1077,(R Z5149 u100 100),Z1077,Z1077⟩,⟨(R u108 Z2174 108),(R (R Z6410 u34 34) u98 98),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3063 127),(R (R (R Z7530 u34 34) u88 88) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R (R (R Z4412 u26 26) u90 90) u120 120),Z459,Z459⟩,⟨(R Z1259 u26 26),(R (R Z5327 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2377,(R (R Z6907 u34 34) u98 98),Z2377,Z2377⟩,⟨(R u63 Z3237 63),(R (R Z7744 u34 34) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,(R (R Z4754 u26 26) u90 90),Z715,Z715⟩,⟨(R Z1525 u26 26),(R (R (R Z5518 u26 26) u90 90) u120 120),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z7176 u28 28),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z965,(R Z4962 u76 76),Z965,Z965⟩,⟨(R u38 Z2033 38),Z5828,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2927 49),(R (R Z7404 u88 88) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4136 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1093,Z5186,Z1093,Z1093⟩,⟨(R u108 Z2269 108),(R (R (R Z6542 u34 34) u98 98) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3110,(R Z7612 u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z529 15),Z4484,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5350,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6975 u28 28) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R (R (R Z7768 u34 34) u98 98) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4795,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R Z5559 u26 26) u90 90),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2635 113),(R (R Z7208 u88 88) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,(R (R Z5033 u76 76) u120 120),Z999,Z999⟩,⟨Z2049,(R Z5861 u120 120),Z2049,Z2049⟩,⟨Z2976,(R Z7459 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z346 79),Z4266,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1136,Z5216,Z1136,Z1136⟩,⟨Z2329,(R (R Z6754 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R (R (R Z7649 u28 28) u34 34) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4628,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5401,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2504 u104 104),(R Z7051 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7828 u104 104) u118 118),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4831,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1809,(R (R Z5582 u26 26) u90 90),Z1809,Z1809⟩,⟨(R Z2695 u120 120),(R (R Z7249 u34 34) u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z3918 u26 26) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1038,(R Z5092 u100 100),Z1038,Z1038⟩,⟨Z2121,(R Z6094 u118 118),Z2121,Z2121⟩,⟨(R Z3014 u90 90),(R (R Z7511 u28 28) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4324,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u32 Z1187 32),(R Z5270 u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2354,(R (R Z6845 u34 34) u98 98),Z2354,Z2354⟩,⟨Z3203,(R (R Z7696 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z690,Z4692,Z690,Z690⟩,⟨Z1491,(R (R Z5429 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R (R Z7118 u34 34) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4895 u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1891,Z5691,Z1891,Z1891⟩,⟨(R u38 Z2767 38),(R Z7292 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,(R Z4944 u76 76),Z938,Z938⟩,⟨Z2001,(R Z5781 u100 100),Z2001,Z2001⟩,⟨Z2874,(R (R Z7356 u34 34) u98 98),Z2874,Z2874⟩⟩,⟨⟨(R u38 Z263 38),(R Z4060 u76 76),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1081,(R Z5153 u100 100),Z1081,Z1081⟩,⟨(R Z2187 u98 98),(R (R (R Z6456 u28 28) u34 34) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7546 u88 88) u104 104),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4420 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1277,(R (R Z5333 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2384,(R Z6915 u118 118),Z2384,Z2384⟩,⟨(R u63 Z3242 63),(R (R (R Z7748 u34 34) u98 98) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z719,Z4768,Z719,Z719⟩,⟨Z1546,(R (R Z5528 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u49 Z2597 49),(R Z7186 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,(R (R (R Z4972 u26 26) u76 76) u90 90),Z970,Z970⟩,⟨Z2037,(R Z5836 u120 120),Z2037,Z2037⟩,⟨(R u113 Z2943 113),(R Z7416 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4168,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1107,(R Z5191 u120 120),Z1107,Z1107⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6547 u34 34) u98 98),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3114 108),(R Z7630 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4512,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1375,(R Z5374 u100 100),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6990 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7778 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4803 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5566 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2655,(R (R (R Z7228 u28 28) u34 34) u98 98),Z2655,Z2655⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨Z1006,(R (R Z5048 u76 76) u120 120),Z1006,Z1006⟩,⟨Z2084,(R Z5867 u120 120),Z2084,Z2084⟩,⟨(R Z2989 u26 26),(R Z7486 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z360,Z4288,Z360,Z360⟩,⟨Z1167,(R (R Z5222 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2340,(R Z6795 u88 88),Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R (R (R Z7671 u28 28) u104 104) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4640 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1452,Z5408,Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R Z7068 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R (R Z7832 u104 104) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4865 u100 100) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1815 u100 100),(R (R Z5586 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R Z7254 u34 34) u98 98),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3992,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1051,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1051,Z1051⟩,⟨Z2133,(R Z6178 u88 88),Z2133,Z2133⟩,⟨Z3018,(R (R Z7515 u88 88) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4372 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1192,(R Z5295 u120 120),Z1192,Z1192⟩,⟨Z2358,(R Z6866 u104 104),Z2358,Z2358⟩,⟨Z3215,(R Z7715 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z695,(R Z4710 u120 120),Z695,Z695⟩,⟨Z1495,(R Z5472 u100 100),Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R (R Z7129 u34 34) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3433⟩,⟨⟨Z864,(R Z4905 u76 76),Z864,Z864⟩,⟨(R Z1918 u102 102),(R Z5761 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2775,(R (R (R Z7310 u34 34) u88 88) u98 98),Z2775,Z2775⟩,Z3704⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29468 ok29468)
