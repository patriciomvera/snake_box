import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s32106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 303139) (lf 7527172381168909221904) (lf 303139) (lf 303139)) (node (lf 51132458688525) (lf 74773770502152) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 909818389160558630) (lf 15772246187) (lf 15772246187))) (node (node (lf 900799099506311300) (lf 3539321) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452239) (lf 9298140883638609985564) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215151174) (lf 8707610877302113878028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329415221) (lf 97864320352306) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1224996691971768328) (lf 981891931620196380) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 101717107957911) (lf 136354475212896) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 765693305077186580) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 950340) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107127827) (lf 1080971125435793466) (lf 6107127827) (lf 6107127827)) (node (lf 1663171) (lf 15838576735) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 801730897652367396) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 129750157590632) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 3691372583) (lf 13825064984) (lf 3691372583) (lf 3691372583)) (node (lf 129757137707148) (lf 909801898499457032) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507057823949) (lf 972868786762481702) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476885643) (lf 878287698908119056) (lf 11476885643) (lf 11476885643)) (node (lf 100617462112403) (lf 112162266251316) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191327264458147414166) (lf 945832893065232396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 12348883000) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 13690830915) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 8043699249423435006004) (lf 3825655833) (lf 3825655833)) (node (lf 51133398229021) (lf 81368424349716) (lf 51133398229021) (lf 51133398229021)) (node (lf 909375) (lf 118760544075846) (lf 909375) (lf 909375))) (node (node (lf 33537050976269) (lf 1080976073842098252) (lf 33537050976269) (lf 33537050976269)) (node (lf 118210990497927) (lf 6051198663690790535176) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 990882084149493796) (lf 1990819) (lf 1990819)) (lf 3490079))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 3825508361) (lf 1008916274136809496) (lf 3825508361) (lf 3825508361)) (node (lf 7718264915) (lf 990866691792273416) (lf 7718264915) (lf 7718264915)) (node (lf 16175194347) (lf 1062942977796112426) (lf 16175194347) (lf 16175194347))) (node (node (lf 112710479093899) (lf 1335320) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538661834773) (lf 109963645616186) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120967257) (lf 8117513225325939146764) (lf 8120967257) (lf 8120967257)) (node (lf 113643491687329514818043960) (lf 108858631045180) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 810733704834072708) (lf 16912449603) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558541550665754) (lf 9150593976835685220424) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733389981) (lf 8117477200926966628372) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658034785) (lf 945866980207509578) (lf 8658034785) (lf 8658034785))) (node (node (lf 990879889489084556) (lf 1135026965952036954) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166948361) (lf 738665109706276872) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 11006705700) (lf 7047274535) (lf 7047274535)) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422562) (lf 131951865233436) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7852417093) (lf 6125057699778824273932) (lf 7852417093) (lf 7852417093)) (node (lf 16175194349) (lf 97863514685490) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301985295) (lf 123156241842200) (lf 5301985295) (lf 5301985295)) (node (lf 101716973740181) (lf 119860458373196) (lf 101716973740181) (lf 101716973740181)) (node (lf 136354006221000) (lf 7748371182666264117268) (lf 136354006221000) (lf 136354006221000)) (node (lf 8255135803) (lf 972886377069330500) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 963877534721294388) (lf 12282159239) (lf 12282159239)) (node (lf 1423205656064114740) (lf 9932890132) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1843423) (lf 990873288862040084) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 129757136912476) (lf 3227907) (lf 3227907))) (node (node (lf 1826971) (lf 8855139796094808195088) (lf 1826971) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 765686708007419912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032777) (lf 765703200681836582) (lf 8121032777) (lf 8121032777)) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3342667) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 9298077826646756917264) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 9127362568) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930661) (lf 91266444984358) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 109960827576452) (lf 3416479) (lf 109960827576452) (lf 109960827576452)) (node (lf 1071952929991475342) (lf 9150666010240467468316) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038389123694614) (lf 801717704049704972) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131061) (lf 990893079265771576) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805715085) (lf 1135014318951071772) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 138555109113976) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675162) (lf 801722102096216084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606910172) (lf 1062964968028782660) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10537361547) (lf 963880284506996808) (lf 10537361547) (lf 10537361547)) (node (lf 5167947781) (lf 5460866824533992112136) (lf 5167947781) (lf 5167947781)) (node (lf 1925349) (lf 801730900605157412) (lf 1925349) (lf 1925349)) (lf 3424537))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 127005338427527) (lf 16107044888) (lf 127005338427527) (lf 127005338427527)) (node (lf 12322920488879339913230) (lf 118756383326216) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135039063399416036) (lf 91267250585638) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155085) (lf 878300893047848976) (lf 1155085) (lf 1155085)) (node (lf 133603213631667) (lf 123157382692916) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777753) (lf 1062926485121695756) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 972878681561825336) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 9298086853637220974644) (lf 8120639541) (lf 8120639541)) (node (lf 6510321693) (lf 81370840268820) (lf 6510321693) (lf 6510321693)) (node (lf 2105583) (lf 972886378143219782) (lf 2105583) (lf 2105583))) (node (node (lf 85837127537679366701088780) (lf 981897981551394894) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7896134315035445444742) (lf 666607515668217864) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852597349) (lf 11006410788) (lf 7852597349) (lf 7852597349)) (lf 3260709))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 1333096278577676296) (lf 1117010363385823256) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1089990970954113218) (lf 74774576168968) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040943823) (lf 11409358890) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479093893) (lf 107214463729688) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412501) (lf 136351925076026) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901657) (lf 972854493111320588) (lf 8120901657) (lf 8120901657)) (node (lf 141303956054201) (lf 852028) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 810733704834072708) (lf 918841538044854318) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260109979) (lf 9298140910026889052236) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218653) (lf 118757188632596) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050849) (lf 111058459885642) (lf 17249050849) (lf 17249050849))) (node (node (lf 270351) (lf 1135030264486920288) (lf 270351) (lf 270351)) (node (lf 12101532535098123534344) (lf 8117306057544056471560) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16577781959) (lf 8117513238520078680100) (lf 16577781959) (lf 16577781959)) (lf 3162419))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 7600869292068403839004) (lf 1433647) (lf 1433647)) (node (lf 7852499033) (lf 90169349013516) (lf 7852499033) (lf 7852499033)) (node (lf 7852679251) (lf 972875381953036338) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 136352529055768) (lf 13892722831) (lf 13892722831)) (node (lf 101167217918116) (lf 138552156323916) (lf 101167217918116) (lf 101167217918116)) (node (lf 51133398278219) (lf 8707601874500905631764) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 13556596804) (lf 16980598971) (lf 16980598971))) (node (node (lf 48929945346069) (lf 837769597188259894) (lf 48929945346069) (lf 48929945346069)) (node (lf 516151) (lf 11946156082) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 6567788577942053109796) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 15838642284) (lf 3318163) (lf 3318163))) (node (node (lf 2214830105) (lf 102264245534736) (lf 2214830105) (lf 2214830105)) (node (lf 113813212455051) (lf 97865662087176) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742795) (lf 828753595465138214) (lf 7315742795) (lf 7315742795)) (lf 3277117)))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1008892084880637976) (lf 1351717) (lf 1351717)) (node (lf 130306960629963) (lf 74773770567688) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429734148749317144652) (lf 118758396592166) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5033385995) (lf 3383707) (lf 5033385995) (lf 5033385995)) (node (lf 16107552912) (lf 113261375242286) (lf 16107552912) (lf 16107552912)) (node (lf 135804250415303) (lf 7748461250260765179916) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 945857082321043512) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 12215148598) (lf 3422724115) (lf 3422724115)) (node (lf 1107986675685277862) (lf 7527109350565335220276) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510321755) (lf 7969795161945964691476) (lf 6510321755) (lf 6510321755)) (node (lf 139105000063196) (lf 118755041148996) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 14698111123) (lf 1080973874818842696) (lf 14698111123) (lf 14698111123)) (node (lf 56630687948871) (lf 630578718649188360) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925351) (lf 7969822192339821985828) (lf 1925351) (lf 1925351)) (lf 3244315))) (node (node (node (lf 1409359877) (lf 3440987) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 900818886352863256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998051014) (lf 9127755784) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135039063399366860) (lf 93465468174378) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 42333143965709) (lf 927848735286345744) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061900174174208146) (lf 109963377180726) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973401625) (lf 8707773006888699510796) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393785) (lf 101162855235640) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 29139004497941) (lf 15033983072) (lf 29139004497941) (lf 29139004497941)) (node (lf 136901614297269) (lf 7527172404258653405242) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369933) (lf 945837291111743508) (lf 8389369933) (lf 8389369933)) (node (lf 2023647) (lf 115462277578826) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 1135020368882270286) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646665) (lf 7969660047360073564168) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 90166933356580) (lf 7315693637) (lf 7315693637)) (lf 3424553))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 98966515908636) (lf 1400875) (lf 1400875)) (node (lf 8929206034056095482002) (lf 666609715228344332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040714415) (lf 945849388021465130) (lf 16040714415) (lf 16040714415))) (node (node (lf 918820095555379338) (lf 109962102112280) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64325255864357) (lf 117661166649416) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426767385) (lf 76973599424524) (lf 66526426767385) (lf 66526426767385)) (node (lf 136905708208312) (lf 115456506216508) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1677910023) (lf 1008913530592428078) (lf 1677910023) (lf 1677910023)) (node (lf 137451504287898) (lf 9150666036628746534988) (lf 137451504287898) (lf 137451504287898)) (node (lf 1135030266232520860) (lf 9933062164) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105593) (lf 14093713490) (lf 2105593) (lf 2105593))) (node (node (lf 188431) (lf 702640708586242064) (lf 188431) (lf 188431)) (node (lf 13490503816) (lf 6272640657369000624136) (lf 13490503816) (lf 13490503816)) (node (lf 66528037642343) (lf 8707836070477622345764) (lf 66528037642343) (lf 66528037642343)) (lf 3375413))) (node (node (node (lf 1140924421) (lf 3277173) (lf 1140924421) (lf 1140924421)) (node (lf 11142328850567594852390) (lf 8265042150715703230492) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7852466197) (lf 8707601870102859120652) (lf 7852466197) (lf 7852466197)) (node (lf 16577880275) (lf 118759201898546) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 878297595318222876) (lf 13892706439) (lf 13892706439)) (node (lf 101167217803412) (lf 123159664394326) (lf 101167217803412) (lf 101167217803412)) (node (lf 104576584825608357357961242) (lf 747678906567671828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 111057654333508) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054144109948558278664) (lf 1008913531129298998) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 2105505) (lf 1826884) (lf 2105505) (lf 2105505)) (node (lf 12987084341976450695200) (lf 7969741127546529169444) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178765) (lf 990907374527807570) (lf 3178765) (lf 3178765))) (node (node (lf 6509830169) (lf 117657408552976) (lf 6509830169) (lf 6509830169)) (node (lf 8634004080183119200394) (lf 828737102253850632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 91264028999718) (lf 16040960235) (lf 16040960235)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 12214255640) (lf 125355399856260) (lf 125355399856260)) (node (lf 129757137707210) (lf 7969885227341442498568) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104396091627) (lf 11141021734) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 92484965266054652776169490) (lf 136351119769646) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 118211661586583) (lf 972854491232043020) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 101162854940728) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 13423108168) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 8855337974269622157364) (lf 1515577) (lf 1515577)) (node (lf 6241869901) (lf 101165002326036) (lf 6241869901) (lf 6241869901)) (node (lf 1056879) (lf 129749620686916) (lf 1056879) (lf 1056879))) (node (node (lf 8043618171440365453450) (lf 927853686511222860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393167559) (lf 7969624018563054534664) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990891) (lf 891802890870947876) (lf 1990891) (lf 1990891)) (lf 3522845))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 7046750245) (lf 900819985864507416) (lf 7046750245) (lf 7046750245)) (node (lf 8781650092016033906830) (lf 8117540244724680163336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 945849385739649066) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797112474035109892) (lf 1080971122617221136) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638579237) (lf 123157516910646) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426882121) (lf 120955675049996) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305946681) (lf 118753161936956) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3557007381) (lf 16644333688) (lf 3557007381) (lf 3557007381)) (node (lf 1531963) (lf 9150503904843137646664) (lf 1531963) (lf 1531963)) (node (lf 123709890977997) (lf 1062930883168206868) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658067577) (lf 129755928952906) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682637) (lf 1117010368419266646) (lf 121506840682637) (lf 121506840682637)) (node (lf 57730333745223) (lf 666607519426314248) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 7969903257133114802212) (lf 6778560549) (lf 6778560549)) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3260781) (lf 10134560903) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 113260167282716) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5973368853) (lf 7969660049559096819724) (lf 5973368853) (lf 5973368853)) (node (lf 1657386792662171752) (lf 101167015591986) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973579) (lf 113262784528408) (lf 1140973579) (lf 1140973579)) (node (lf 64325524299797) (lf 136352864600136) (lf 64325524299797) (lf 64325524299797)) (node (lf 136904298930377) (lf 6567779561946705330196) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389615707) (lf 120954064437308) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838659603) (lf 900827139937992756) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860085) (lf 9298167939321234718810) (lf 68723570860085) (lf 68723570860085)) (node (lf 794719) (lf 945837293393559572) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 14496366680) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 85771570872336) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 7969741112153366380552) (lf 1663051) (lf 1663051)) (node (lf 7584161893) (lf 1062939679261524004) (lf 7584161893) (lf 7584161893)) (lf 3506487))) (node (node (node (lf 4899151881) (lf 3424633) (lf 4899151881) (lf 4899151881)) (node (lf 11745452175) (lf 9298077833243826683932) (lf 11745452175) (lf 11745452175)) (node (lf 7852302357) (lf 91268860657676) (lf 7852302357) (lf 7852302357)) (node (lf 16309182643) (lf 945853786067976242) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035172900632860393480) (lf 900827138327379996) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93694038668630720082395158) (lf 131956025983066) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439131) (lf 747678908983590932) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366077) (lf 14496235588) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84628054252200188107194376) (lf 1135014320695902262) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 581699) (lf 14966997074) (lf 581699) (lf 581699)) (node (lf 1013431976714764448) (lf 765702100633337892) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375377) (lf 118755041280088) (lf 3375377) (lf 3375377))) (node (node (lf 15100813469) (lf 136349106503696) (lf 15100813469) (lf 15100813469)) (node (lf 51132458688581) (lf 74771354583048) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 972868784883204134) (lf 16040943819) (lf 16040943819)) (lf 3342661))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 90117) (lf 90117)) (node (lf 319523) (lf 8265060158517142978576) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 74774575808520) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 11140628518) (lf 1941613) (lf 1941613))) (node (node (lf 900799099506311300) (lf 3187075) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 96218744414351) (lf 8855446047466539712540) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366625961301253300994070) (lf 747674511742386188) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389599349) (lf 101159633649720) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956877) (lf 1008913529384468508) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669491) (lf 138553498501216) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407790235) (lf 7453250299084138692628) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 972892974139195460) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107389979) (lf 1116994973108994106) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 950335) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 801730898189238308) (lf 876647) (lf 876647)) (lf 3326229))) (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 3691307015) (lf 14362001432) (lf 3691307015) (lf 3691307015)) (node (lf 1695823) (lf 8707773004689676255240) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 990883184466690086) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624369291) (lf 10939924496) (lf 13624369291) (lf 13624369291)) (node (lf 102816485367955) (lf 113261777895476) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798002144061571222) (lf 972854491232108556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 129754720993336) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 13691805772) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 8265060178308352278580) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605853) (lf 9932603412) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 13288407110) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 1117004870861127756) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 6124985639985762959368) (lf 127008023109831) (lf 127008023109831)) (node (lf 8929278100447367282850) (lf 90166933291044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522847))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 7046897701) (lf 1117002666804314136) (lf 7046897701) (lf 7046897701)) (node (lf 6107586579) (lf 8707854069482969071624) (lf 6107586579) (lf 6107586579)) (node (lf 16175194343) (lf 93466273546282) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720901) (lf 548888) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524299827) (lf 112162668904506) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510288921) (lf 945832894541742092) (lf 6510288921) (lf 6510288921)) (node (lf 113643749955258445145505848) (lf 13556596796) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85771907383428) (lf 16913031292) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 9298276015816687157320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 909808495569223700) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 972888577971781706) (lf 8657969249) (lf 8657969249))) (node (node (lf 990878240020267148) (lf 1080987068958376032) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259970569) (lf 738665110243147784) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 129753378816036) (lf 6912794663) (lf 6912794663)) (lf 3440943))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981793255562) (lf 136349911810076) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5570600981) (lf 6789140486433576091660) (lf 5570600981) (lf 5570600981)) (node (lf 17248952557) (lf 97864319991858) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956875) (lf 123158389325848) (lf 9731956875) (lf 9731956875)) (node (lf 99517816152213) (lf 123158993305676) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867454570696) (lf 7969732111551181389844) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980599027) (lf 108858631045188) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 981891933230809140) (lf 14429642887) (lf 14429642887)) (node (lf 11658900734477227950108) (lf 14966489108) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1827035) (lf 8707854076080038838292) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 14764900444) (lf 3260675) (lf 3260675))) (node (node (lf 1237135) (lf 9150287701274697891856) (lf 1237135) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 93467615510536) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807751488355205487820872) (lf 93469628776486) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522875)))) (node (node (node (node (lf 548875) (lf 3391821) (lf 548875) (lf 548875)) (node (lf 1368227) (lf 10469212184) (lf 1368227) (lf 1368227)) (node (lf 59929625468941) (lf 945830694041976840) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930637) (lf 1062940778772856870) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 1433745) (lf 98967723868206) (lf 1433745) (lf 1433745)) (node (lf 119311441748167) (lf 97865930522636) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566517) (lf 1062950674377441336) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805715081) (lf 11678277678) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 9298077843139431333934) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 7453286327881157722132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140754468946156) (lf 115456506216516) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12550643867) (lf 981894683016511560) (lf 12550643867) (lf 12550643867)) (node (lf 97926681079912863791333380) (lf 6051162634893771505672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 801730901410463780) (lf 1990885) (lf 1990885)) (lf 3473689))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 16643981336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532717255) (lf 120955406614536) (lf 131405532717255) (lf 131405532717255)) (node (lf 1080994218402152652) (lf 1062940779310055462) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 15944059559947) (lf 878301992559493136) (lf 15944059559947) (lf 15944059559947)) (node (lf 6863008549520194945170) (lf 131953475846196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510288983) (lf 76973599129612) (lf 6510288983) (lf 6510288983)) (node (lf 16577650871) (lf 8707854095871248138296) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944596496403) (lf 14631067738) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279119897) (lf 9298122882434240004148) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057741) (lf 81371645575188) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056439) (lf 990900776652734534) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280084) (lf 1008919579315667022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486430125394151096454) (lf 666607516205088776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 945846087204765732) (lf 7047258181) (lf 7047258181)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 1333122668064718884) (lf 1080987063388209176) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 981902380672499858) (lf 1062924286635638792) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040943791) (lf 129753781469226) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 107214597963800) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286629) (lf 138550948364346) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769417) (lf 990868890815528972) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754200477912) (lf 15838576700) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 98966516703364) (lf 927848737299611694) (lf 98966516703364) (lf 98966516703364)) (node (lf 138001260044443) (lf 8855446073854818779212) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053652125) (lf 120956211920916) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105597) (lf 1062960570519355466) (lf 2105597) (lf 2105597))) (node (node (lf 221207) (lf 1117024662070427760) (lf 221207) (lf 221207)) (node (lf 119310502125705) (lf 738665112659066888) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 945846089486581796) (lf 16577781927) (lf 16577781927)) (lf 3227955))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 8264952078723155656732) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241853461) (lf 7748371178268217606156) (lf 6241853461) (lf 6241853461)) (node (lf 7852679219) (lf 1062947375842623538) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 138551552344088) (lf 11745222795) (lf 11745222795)) (node (lf 101167217918100) (lf 123159127523406) (lf 101167217918100) (lf 101167217918100)) (node (lf 67626072694859) (lf 738671710534139924) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315739) (lf 945866977925742660) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 918841538581725238) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 778300) (lf 516143) (lf 516143)) (node (lf 12987084341976450695256) (lf 747687702123823140) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3326211) (lf 8117540285406610391122) (lf 3326211) (lf 3326211))) (node (node (lf 2214830097) (lf 109960827043856) (lf 2214830097) (lf 2214830097)) (node (lf 120410282221707) (lf 7969795155348894924808) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742763) (lf 101166210285606) (lf 7315742763) (lf 7315742763)) (lf 3309885)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 1080949679992307736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121509793849485) (lf 1062924286098440200) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429788193594314408012) (lf 120957419880486) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5033517067) (lf 3408255) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 117659421818926) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 828739304229896204) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 972878680487919672) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 13087719478) (lf 5570453523) (lf 5570453523)) (node (lf 1107986675685277846) (lf 7527172400960118521908) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332555817037) (lf 801722104512135188) (lf 53332555817037) (lf 53332555817037)) (node (lf 140754468831452) (lf 120953259130948) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 12550627467) (lf 1117002669690388552) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 630578719186059272) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990887) (lf 828752498369429540) (lf 1990887) (lf 1990887)) (lf 3375389))) (node (node (node (lf 2483101701) (lf 3473755) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 918833285130780696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 999912930287337614) (lf 8117513223126915891208) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1957999) (lf 891806189405896746) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 963877532305375248) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061901273685835922) (lf 112162400469046) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348809) (lf 909804098328018956) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926621122617) (lf 1062950674914705464) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1946361877) (lf 16107462768) (lf 1946361877) (lf 1946361877)) (node (lf 16711622839) (lf 7896125307828606435400) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 972858889278619668) (lf 6241755165) (lf 6241755165)) (node (lf 1958111) (lf 118760812511306) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230797) (lf 981902379597906006) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964805) (lf 8117233999950018412552) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 1062939679261229092) (lf 7315693605) (lf 7315693605)) (lf 3457321))) (node (node (node (lf 4764803079) (lf 3211625) (lf 4764803079) (lf 4764803079)) (node (lf 58827831894059) (lf 100066027552796) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241853523) (lf 7453151215494289850380) (lf 6241853523) (lf 6241853523)) (node (lf 8855513644349823500462) (lf 990885384295252010) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918820095354028164) (lf 109964249595928) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864341) (lf 119860189937736) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622509769) (lf 1062926485658894348) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058410315055288) (lf 990910671452045372) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3691192343) (lf 1080971124630487086) (lf 3691192343) (lf 3691192343)) (node (lf 137451504222362) (lf 9298239989218691383372) (lf 137451504222362) (lf 137451504222362)) (node (lf 9298167940976811278492) (lf 7969939277134040809492) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17248952545) (lf 129756465823826) (lf 17248952545) (lf 17248952545))) (node (node (lf 516119) (lf 9663873040) (lf 516119) (lf 516119)) (node (lf 118760746303624) (lf 6567788562548890320904) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584161895) (lf 972867687250853924) (lf 7584161895) (lf 7584161895)) (lf 3359031))) (node (node (node (lf 1677860873) (lf 3252619) (lf 1677860873) (lf 1677860873)) (node (lf 11142328850567594852366) (lf 7600977378459460927516) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852499013) (lf 738667312487628812) (lf 7852499013) (lf 7852499013)) (node (lf 16577880243) (lf 11946229810) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 878300893853155356) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 91269397528596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 1062960569982206020) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210772) (lf 1080971125167358006) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17181376672) (lf 13288333382) (lf 17181376672) (lf 17181376672)) (node (lf 12987084341976450662432) (lf 8117315080136474017828) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3244301) (lf 115456506396754) (lf 3244301) (lf 3244301))) (node (node (lf 6509830161) (lf 119856431841296) (lf 6509830161) (lf 6509830161)) (node (lf 8634058123378647646346) (lf 101164197019656) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846266603) (lf 891803990382575654) (lf 16846266603) (lf 16846266603)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 12482723864) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120960038027404) (lf 891787499989942280) (lf 120960038027404) (lf 120960038027404)) (node (lf 132507057873101) (lf 945847188192903206) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 100067638165556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164759) (lf 891789696731480076) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130803) (lf 108863999754296) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 13423370312) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 9298059832039456702516) (lf 3825655861) (lf 3825655861)) (node (lf 8389369947) (lf 7748461254658811691028) (lf 8389369947) (lf 8389369947)) (node (lf 1007735) (lf 7785480260) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 963882483530252364) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 8117197971152999383048) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925315) (lf 11006345252) (lf 1925315) (lf 1925315)) (lf 3359007))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 3825524745) (lf 1116992771199516696) (lf 3825524745) (lf 3825524745)) (node (lf 1728595) (lf 972852293282758664) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 972870983906525226) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797112474236461060) (lf 1135014318145765392) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339638579221) (lf 131953610063926) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106505241) (lf 9396092940) (lf 48934106505241) (lf 48934106505241)) (node (lf 66527500640313) (lf 6979878972) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83417800140907063963435012) (lf 16643981379) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064487979) (lf 9298077857433082495048) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 81371645640724) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067569) (lf 13556940874) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572181645) (lf 1135024766928781398) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964745) (lf 6125057697579801018376) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 115459727441956) (lf 15906676901) (lf 15906676901)) (lf 3260715))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 117658213859356) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241804357) (lf 666609717644263436) (lf 6241804357) (lf 6241804357)) (node (lf 1657395039200723052) (lf 97861098766386) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140973575) (lf 117658683621400) (lf 1140973575) (lf 1140973575)) (node (lf 64324987297813) (lf 138551887888456) (lf 64324987297813) (lf 64324987297813)) (node (lf 1117015867454570696) (lf 738671707312914452) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389615675) (lf 7785480252) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 918833290969448500) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 747672311309844488) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 8117540251321749930004) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 129756868477016) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 7379400270195359711248) (lf 1319055) (lf 1319055)) (node (lf 50033081294923) (lf 8117315064743311228936) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 90167738957860) (lf 66528037642313) (lf 66528037642313)) (lf 3522871))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452267) (lf 8265069172313467502620) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262711205908) (lf 7748380185467472363532) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1126035163082014898) (lf 972875383026942002) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10035172900632860393480) (lf 918841536836894748) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 136354072559706) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 8707610881700160389140) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 14764703812) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269787) (lf 918841538850160698) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 14496292952) (lf 614467) (lf 614467)) (node (lf 9445746397716005191840) (lf 765702101170208804) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3440913) (lf 1062970465587101788) (lf 3440913) (lf 3440913))) (node (node (lf 1319057) (lf 138548129792016) (lf 1319057) (lf 1319057)) (node (lf 59928551710789) (lf 9127297032) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 91266444918822) (lf 16040943787) (lf 16040943787)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (node (lf 352291) (lf 8855355968876922372112) (lf 352291) (lf 352291)) (node (lf 59929625468997) (lf 891787497708224520) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930667) (lf 945847186716393510) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 109960357789828) (lf 3375485) (lf 109960357789828) (lf 109960357789828)) (node (lf 131403384971431) (lf 9150593952646429409308) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 765688907030675468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867061) (lf 12348522552) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956873) (lf 1080971123422527516) (lf 9731956873) (lf 9731956873)) (node (lf 101717107859607) (lf 136355548954736) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 93468420816916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 990907372917112900) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85232590957988797898440714) (lf 1135014320964337722) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 5167980613) (lf 950367) (lf 5167980613) (lf 5167980613)) (node (lf 106994141370981130044981282) (lf 97867541135396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375385))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 14630469656) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197556295) (lf 909801899304763400) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590605) (lf 990883185271996454) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624500363) (lf 13087408144) (lf 13624500363) (lf 13624500363)) (node (lf 133603213615283) (lf 117659824472116) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061472918) (lf 990868890010025996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 12348981304) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 13826023502) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 8855355988668131672116) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321741) (lf 972858889278554132) (lf 6510321741) (lf 6510321741)) (node (lf 2105595) (lf 13288505414) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569877) (lf 1135019269370642508) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023044231) (lf 6567707497755597504520) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876069) (lf 90167738597412) (lf 1876069) (lf 1876069)) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 7046733833) (lf 1117004865827602456) (lf 7046733833) (lf 7046733833)) (node (lf 7718199315) (lf 990866692597579784) (lf 7718199315) (lf 7718199315)) (node (lf 16175194319) (lf 115460130095146) (lf 16175194319) (lf 16175194319))) (node (node (lf 112709673787525) (lf 1597464) (lf 112709673787525) (lf 112709673787525)) (node (lf 29140480991253) (lf 123157785346106) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901705) (lf 945832895347048460) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955257345633878072) (lf 14496235580) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 98966516703378) (lf 878300895061114926) (lf 98966516703378) (lf 98966516703378)) (node (lf 102816351084699) (lf 9298086866831360507980) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218701) (lf 8707773011286746021908) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249050873) (lf 8707854105766852788298) (lf 17249050873) (lf 17249050873))) (node (node (lf 990879889489035404) (lf 1117015863829921888) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57730333745161) (lf 90169080578056) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 11006804004) (lf 16040911047) (lf 16040911047)) (lf 3457327))) (node (node (node (lf 13355901063) (lf 3441009) (lf 13355901063) (lf 13355901063)) (node (lf 1053944578863022218) (lf 138548935098396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7852417045) (lf 738667309266403340) (lf 7852417045) (lf 7852417045)) (node (lf 140753663541484) (lf 909824986230325298) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956871) (lf 131954482479128) (lf 9731956871) (lf 9731956871)) (node (lf 101716973625493) (lf 131955086458956) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354476007624) (lf 8117306064141126238228) (lf 136354476007624) (lf 136354476007624)) (node (lf 16980599019) (lf 1062958370958917700) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 1080971125033140276) (lf 14429905047) (lf 14429905047)) (node (lf 1423205656064065564) (lf 91266445205542) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1827031) (lf 990873289667346452) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 15838576744) (lf 3285391) (lf 3285391))) (node (node (lf 999887088542466190) (lf 98965710602256) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 99740291233317385788735498) (lf 7969759126551875895304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 801731997163995174) (lf 1925227) (lf 1925227)) (lf 3178813)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 900805692213133336) (lf 1400995) (lf 1400995)) (node (lf 12249124504285601153036) (lf 972852292208853000) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016824881924623630630988) (lf 91267250290726) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 1974447) (lf 109962840309806) (lf 1974447) (lf 1974447)) (node (lf 135804250415315) (lf 828739301813977100) (lf 135804250415315) (lf 135804250415315)) (node (lf 112434676557187077582389300) (lf 101162854875192) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 720655664502898824) (lf 12080930868) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 7379517383576880857140) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 97866467393556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468946140) (lf 990910671452045380) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698127515) (lf 1008916278633300040) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 6124949611188743929864) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 828752495953510436) (lf 1876163) (lf 1876163)) (lf 3490073))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 16912449560) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813078204559) (lf 9127657480) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399416012) (lf 101166478721066) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 42332338626571) (lf 878304191582781456) (lf 42332338626571) (lf 42332338626571)) (node (lf 8929061901273753084066) (lf 136351522422836) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5973401673) (lf 111060070252556) (lf 5973401673) (lf 5973401673)) (node (lf 9150697582724241866934) (lf 990893080876646456) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946329107) (lf 14631329882) (lf 1946329107) (lf 1946329107)) (node (lf 8120639513) (lf 8265123228703135580212) (lf 8120639513) (lf 8120639513)) (node (lf 53332555702301) (lf 909808493555908628) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056431) (lf 990900777458040902) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280076) (lf 1080977173353726030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466154191170060422) (lf 81372987424776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 972867685371641892) (lf 7047258149) (lf 7047258149)) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3260771) (lf 11074183301) (lf 11074183301)) (node (lf 1333122668064718856) (lf 1117015860944044056) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1089988771729391762) (lf 6051198665889813790732) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16040911055) (lf 11409457194) (lf 16040911055) (lf 16040911055))) (node (node (lf 7526974222789667537028) (lf 102265520603160) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325524332597) (lf 112163608428616) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332287234073) (lf 8707854071681992327180) (lf 53332287234073) (lf 53332287234073)) (node (lf 140754200477880) (lf 950332) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1237015) (lf 963877534318641198) (lf 1237015) (lf 1237015)) (node (lf 102816283967642) (lf 9150593979034708475980) (lf 102816283967642) (lf 102816283967642)) (node (lf 1135030266232520908) (lf 9932963860) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17249018097) (lf 118761349382226) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 1135039060579942512) (lf 221199) (lf 221199)) (node (lf 14497161414) (lf 8707601867903835865096) (lf 14497161414) (lf 14497161414)) (node (lf 15503777959) (lf 8117540260117842952228) (lf 15503777959) (lf 15503777959)) (lf 3277107))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 13745036271623) (lf 13745036271623)) (node (lf 61026049810471) (lf 8855247889082935050268) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852466245) (lf 7969732107153134878732) (lf 7852466245) (lf 7852466245)) (node (lf 7986896947) (lf 97864320057394) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706443) (lf 10940022812) (lf 13892706443) (lf 13892706443)) (node (lf 828761849185206420) (lf 131955220676686) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 104576584825608357357961290) (lf 6567788569145960087572) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315707) (lf 972888576092618820) (lf 16846315707) (lf 16846315707))) (node (node (lf 48932092846101) (lf 927848737836482614) (lf 48932092846101) (lf 48932092846101)) (node (lf 1515681) (lf 557119) (lf 1515681) (lf 1515681)) (node (lf 12986944728738600517664) (lf 747687702660694052) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3482023) (lf 972892976018292818) (lf 3482023) (lf 3482023))) (node (node (lf 6509830173) (lf 112159850332176) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478226456770) (lf 8707664918298619166728) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255266891) (lf 7969822193439333613606) (lf 8255266891) (lf 8255266891)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 1335429) (lf 1335429)) (node (lf 98967120789636) (lf 11677319192) (lf 98967120789636) (lf 98967120789636)) (node (lf 130305886871693) (lf 74774575874056) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590604) (lf 11140923430) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 32439284441139) (lf 123156980039726) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415255) (lf 828739305035202572) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 990893079265837112) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 12483584058) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685179542) (lf 7600959377255090946100) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725987057755) (lf 801722105317441556) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 1062970465587003460) (lf 1056891) (lf 1056891))) (node (node (lf 14698111115) (lf 1117002671837872200) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 7453115184498247565320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 828752499174735908) (lf 1892547) (lf 1892547)) (lf 3391773))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 3825524773) (lf 1008905279020367896) (lf 3825524773) (lf 3825524773)) (node (lf 1071978770998050958) (lf 945830695518486536) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211051) (lf 909820588183814186) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887797105876965343236) (lf 981891930814890000) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 115458116829196) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 557116) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 29138736029701) (lf 16107724912) (lf 29138736029701) (lf 29138736029701)) (node (lf 16711622837) (lf 8043699260418551283784) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 990873288056537108) (lf 8389369885) (lf 8389369885)) (node (lf 1153058960071049438) (lf 120959835799626) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 88521223348365) (lf 1008923977362178134) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259987013) (lf 666607518621007880) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 90167738662948) (lf 7852564549) (lf 7852564549)) (lf 3522857))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 10994736881380318601250) (lf 109961632350236) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5973368901) (lf 81373255860236) (lf 5973368901) (lf 5973368901)) (node (lf 1974385) (lf 93466273841194) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555379332) (lf 112161125400600) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538661720085) (lf 123158724870216) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930391) (lf 6125057704176870785044) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754200232120) (lf 118754235842620) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 5838675991) (lf 1135014320159031342) (lf 5838675991) (lf 5838675991)) (node (lf 1126002723126591642) (lf 9298276018015710412876) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135028616763637916) (lf 8117513229723985657876) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105585) (lf 14093811794) (lf 2105585) (lf 2105585))) (node (node (lf 86441664369572614215221262) (lf 810727101253746704) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118760746303624) (lf 747672308961034248) (lf 118760746303624) (lf 118760746303624)) (node (lf 8121032807) (lf 990882084955062308) (lf 8121032807) (lf 8121032807)) (lf 3424567))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594819598) (lf 8043699236229295472668) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241689621) (lf 747674507984289804) (lf 6241689621) (lf 6241689621)) (node (lf 16846315731) (lf 129754318340146) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 878301993364799516) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 30239992635415) (lf 136353804124246) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 7748380189865518874644) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 111058459639876) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252196339615170568) (lf 1116992774085738550) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1597507) (lf 13556768842) (lf 1597507) (lf 1597507)) (node (lf 141302345474265) (lf 8707610890496253411364) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293453) (lf 1062964968565866578) (lf 3293453) (lf 3293453))) (node (node (lf 10805813393) (lf 123154966773776) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 7969822176946659196936) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 11140562982) (lf 15906726091) (lf 15906726091)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 1026919682161262724) (lf 13422362648) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129756131049612) (lf 891787500795248648) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104127639757) (lf 945847188998209574) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476787339) (lf 117660831105059) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 102266661453876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116066455) (lf 909804095509397516) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 118759604551736) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 13690830883) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 7600977391653600460852) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241869853) (lf 8117396136133673811988) (lf 6241869853) (lf 6241869853)) (node (lf 1007727) (lf 129750157590596) (lf 1007727) (lf 1007727))) (node (node (lf 33537051025421) (lf 981896882039767116) (lf 33537051025421) (lf 33537051025421)) (node (lf 113812943986823) (lf 630578721601978376) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925283) (lf 945846087204700196) (lf 1925283) (lf 1925283)) (lf 3408159))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 7046897703) (lf 918844280247222296) (lf 7046897703) (lf 7046897703)) (node (lf 6107619411) (lf 8707836055084459556872) (lf 6107619411) (lf 6107619411)) (node (lf 7449927727) (lf 990885382684442666) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321394720907) (lf 107212852920344) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864371) (lf 136351656640566) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426882073) (lf 129751768203276) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950943320) (lf 129749620391996) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 99516339626131) (lf 16644595832) (lf 99516339626131) (lf 99516339626131)) (node (lf 67624059232299) (lf 8265105225299742343240) (lf 67624059232299) (lf 67624059232299)) (node (lf 123709890977949) (lf 108861583835156) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067553) (lf 7969939306820854759498) (lf 8658067553) (lf 8658067553))) (node (node (lf 720662262378037388) (lf 1008926176385433690) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729259986953) (lf 6567779555349635563528) (lf 57729259986953) (lf 57729259986953)) (node (lf 15839568036) (lf 118758262374436) (lf 15839568036) (lf 15839568036)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 129205167055019) (lf 119857237147676) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852499027) (lf 8707529812508821061644) (lf 7852499027) (lf 7852499027)) (node (lf 1657395039200723048) (lf 11945869362) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3154255887) (lf 117660831105048) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 113263388508236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159866687688) (lf 7305649324896429572116) (lf 123159866687688) (lf 123159866687688)) (node (lf 8255332443) (lf 909835981346619460) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282159251) (lf 918841538447507508) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 74774575833096) (lf 68723570810909) (lf 68723570810909)) (node (lf 778327) (lf 972858890352525332) (lf 778327) (lf 778327)) (node (lf 3195139) (lf 14496464984) (lf 3195139) (lf 3195139))) (node (node (lf 1269911) (lf 7526974222785304559632) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 8707610875103090622472) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121098345) (lf 1062939679798427684) (lf 8121098345) (lf 8121098345)) (lf 3359035))) (node (node (node (lf 110510650499205) (lf 3473785) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745419407) (lf 9150512887853136592924) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262711091220) (lf 7969741114352389636108) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 68727597867123) (lf 972875383832248370) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224996691971784716) (lf 927848736091652124) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93696104730989123407757334) (lf 138553095848026) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 747678909788897300) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 852036) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959660571) (lf 927848738104918074) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 14764728412) (lf 680003) (lf 680003)) (node (lf 1153045214564941984) (lf 93469494558756) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457297) (lf 120954064535644) (lf 3457297) (lf 3457297))) (node (node (lf 15100813457) (lf 7379508356586416799760) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 972852292208787464) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 1062940778772791334) (lf 16846250187) (lf 16846250187)) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 286725) (lf 286725)) (node (lf 417827) (lf 9150503874056812068880) (lf 417827) (lf 417827)) (node (lf 51132458639373) (lf 909801896486141960) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722712141) (lf 972868784883269670) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 109960827576454) (lf 3391869) (lf 109960827576454) (lf 109960827576454)) (node (lf 131403384938639) (lf 9298167905236374257692) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215052822) (lf 93467883945996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131109) (lf 945857082320977976) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731940489) (lf 1116999920441557020) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 138554572243056) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 765693307493105684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653533) (lf 115455700910148) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361555) (lf 918844288233209928) (lf 10537361555) (lf 10537361555)) (node (lf 6778626117) (lf 1826932) (lf 6778626117) (lf 6778626117)) (node (lf 1892581) (lf 7969795170742057713700) (lf 1892581) (lf 1892581)) (lf 3408153))) (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 15033171992) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339945998) (lf 115457848393736) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368016167116) (lf 1062940778773151782) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7453250302387237781643) (lf 878297594512916496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 119858847760436) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 76972793823244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 945857084602859576) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 14362632278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 9298077846437966217268) (lf 3825639449) (lf 3825639449)) (node (lf 8389402717) (lf 990873288056471572) (lf 8389402717) (lf 8389402717)) (node (lf 2105591) (lf 945864781184254022) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569869) (lf 963883583041880142) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489772093634) (lf 6789068426640514777096) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315726437) (lf 891802890871013412) (lf 7315726437) (lf 7315726437)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 7046897673) (lf 1008923970718318616) (lf 7046897673) (lf 7046897673)) (node (lf 133605092909203) (lf 1062924286098735112) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194287) (lf 118758665027626) (lf 16175194287) (lf 16175194287))) (node (node (lf 112710479126669) (lf 107214061027352) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412517) (lf 131953878499386) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973286937) (lf 8117540246923703418892) (lf 5973286937) (lf 5973286937)) (node (lf 136905775325369) (lf 14764703804) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 98966046916740) (lf 878301994572759086) (lf 98966046916740) (lf 98966046916740)) (node (lf 138001260109995) (lf 8265123241897275113548) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890863261) (lf 115458653700116) (lf 123709890863261) (lf 123709890863261)) (node (lf 17249050865) (lf 990902976481296458) (lf 17249050865) (lf 17249050865))) (node (node (lf 270359) (lf 1117015865977405536) (lf 270359) (lf 270359)) (node (lf 12101460469257547055112) (lf 7969732104954111623176) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911015) (lf 7969939285930133831716) (lf 16040911015) (lf 16040911015)) (lf 3506479))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 7379508363183486566428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241853509) (lf 7305649320498383061004) (lf 6241853509) (lf 6241853509)) (node (lf 1990771) (lf 11945934898) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 136350381572120) (lf 11745239183) (lf 11745239183)) (node (lf 828761849185206420) (lf 136353133035596) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1794139) (lf 738671709728833556) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 108859436351556) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 1135014320561684532) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516155) (lf 11409285162) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 81371645935636) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 950376) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 100065222246416) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 765686710423339016) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255283307) (lf 97867675353126) (lf 8255283307) (lf 8255283307)) (lf 3244349)))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 918820090991050776) (lf 1466531) (lf 1466531)) (node (lf 12249124504285601103884) (lf 990866690986770440) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429788193594314408036) (lf 111061815083046) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 3359103) (lf 5033271307) (lf 5033271307)) (node (lf 1974417) (lf 112161863598126) (lf 1974417) (lf 1974417)) (node (lf 119311441748119) (lf 101164465455116) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 12348588088) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 13087703092) (lf 1812111379) (lf 1812111379)) (node (lf 828762948696850582) (lf 7527091336166825705524) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1810525) (lf 7748434233061047418900) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910172) (lf 118754235842628) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550627475) (lf 1008916280780783688) (lf 12550627475) (lf 12550627475)) (node (lf 47834058006599) (lf 6789032397843495747592) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 101166076067876) (lf 1876131) (lf 1876131)) (lf 3522841))) (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 819754091852234776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532684431) (lf 129751499767816) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135037413930598604) (lf 828755796904312874) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 42332338626565) (lf 918841536031588368) (lf 42332338626565) (lf 42332338626565)) (node (lf 8929043885775664726162) (lf 138550545711156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120901719) (lf 8117477196528920117260) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 1062950674377801784) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496389) (lf 15033720928) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416639157) (lf 9298239976024551850036) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057693) (lf 9932668948) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 108859436630086) (lf 2023663) (lf 2023663))) (node (node (lf 86322065875085) (lf 1117005970372755534) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 7748299118475156291592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852630117) (lf 990882084149559332) (lf 7852630117) (lf 7852630117)) (lf 3375401))) (node (node (node (lf 738671712145571973) (lf 3309923) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1333122668064702472) (lf 95667980976156) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 1089990970752647314) (lf 6124985642184786214924) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16040911023) (lf 945849387216158762) (lf 16040911023) (lf 16040911023))) (node (node (lf 918813498284261508) (lf 107214866432024) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 113263120072776) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769369) (lf 1062926485121990668) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315055288) (lf 115455700910140) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1677910035) (lf 981891932828155950) (lf 1677910035) (lf 1677910035)) (node (lf 137451504287914) (lf 9298167931624653324364) (lf 137451504287914) (lf 137451504287914)) (node (lf 1008927827197264028) (lf 129752305074196) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17249018081) (lf 120960372670546) (lf 17249018081) (lf 17249018081))) (node (node (lf 516123) (lf 1135043458626453624) (lf 516123) (lf 516123)) (node (lf 118760746303624) (lf 738665113464373256) (lf 118760746303624) (lf 118760746303624)) (node (lf 1108016365720617126) (lf 972867686445547556) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3326259))) (node (node (node (lf 1140924423) (lf 3178869) (lf 1140924423) (lf 1140924423)) (node (lf 61026049810447) (lf 7379517370382741323804) (lf 61026049810447) (lf 61026049810447)) (node (lf 5973254165) (lf 738667311682322444) (lf 5973254165) (lf 5973254165)) (node (lf 7718199347) (lf 115460666966066) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 13087506460) (lf 11745222791) (lf 11745222791)) (node (lf 99517749035156) (lf 136353267253326) (lf 99517749035156) (lf 99517749035156)) (node (lf 104575551798932480008470554) (lf 747678906030800916) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 990902974870536260) (lf 16846250203) (lf 16846250203))) (node (node (lf 84626873552489231146975240) (lf 981891933365026870) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2105529) (lf 778308) (lf 2105529) (lf 2105529)) (node (lf 106390194929471084095537184) (lf 91270471270436) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3383707) (lf 990907373722501202) (lf 3383707) (lf 3383707))) (node (node (lf 2214797329) (lf 113259361976336) (lf 2214797329) (lf 2214797329)) (node (lf 8043708269824413548682) (lf 801715508247674888) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7181262891) (lf 828753598686363686) (lf 7181262891) (lf 7181262891)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 125356406513826) (lf 12080021528) (lf 125356406513826) (lf 125356406513826)) (node (lf 130306960629901) (lf 108860778528776) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788193594314358860) (lf 129753513033766) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 30240126951443) (lf 131953073193006) (lf 30240126951443) (lf 30240126951443)) (node (lf 135804116164807) (lf 9395732492) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798647) (lf 101162049634360) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 13087752250) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 8265042163909842763828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555816989) (lf 828743699860488212) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 120954064437316) (lf 1056887) (lf 1056887))) (node (node (lf 14698373275) (lf 1135017070347386952) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 76974940848136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 90164517371940) (lf 1892515) (lf 1892515)) (lf 3490077))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 2617548809) (lf 1135006070465789976) (lf 2617548809) (lf 2617548809)) (node (lf 1071978770998018190) (lf 945830696323792904) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211047) (lf 11409063978) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797112474236461066) (lf 1008913528579162128) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 33538930286643) (lf 119858981978166) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332287348761) (lf 118756651761676) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528306077753) (lf 115454224400444) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3556974613) (lf 16643981347) (lf 3556974613) (lf 3556974613)) (node (lf 136351858475188) (lf 8855355999663247949896) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725718491165) (lf 81370840334356) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105473) (lf 13556842570) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682645) (lf 1080981571400237142) (lf 121506840682645) (lf 121506840682645)) (node (lf 40136939708425) (lf 8707529810309797806088) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 111061680865316) (lf 7852564517) (lf 7852564517)) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 10994736874783047434250) (lf 112160655638556) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7852466259) (lf 7748299120674179547148) (lf 7852466259) (lf 7852466259)) (node (lf 13577380161132323242088) (lf 1062942978333311018) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 112163272884248) (lf 1171471) (lf 1171471)) (node (lf 64325524299813) (lf 131954818023496) (lf 64325524299813) (lf 64325524299813)) (node (lf 136903762043081) (lf 6272631656766815633428) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056315) (lf 118755041148988) (lf 2056315) (lf 2056315))) (node (node (lf 3691175955) (lf 878301994975412276) (lf 3691175955) (lf 3691175955)) (node (lf 33539064504349) (lf 9150593984532266614870) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232406172) (lf 945837292588253204) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2105569) (lf 120960775323736) (lf 2105569) (lf 2105569))) (node (node (lf 1319067) (lf 918813493921251344) (lf 1319067) (lf 1319067)) (node (lf 14497161352) (lf 91268592222216) (lf 14497161352) (lf 14497161352)) (node (lf 66528037642341) (lf 990882085760368676) (lf 66528037642341) (lf 66528037642341)) (lf 3473719))) (node (node (node (lf 4899086345) (lf 3408249) (lf 4899086345) (lf 4899086345)) (node (lf 11745452199) (lf 8265060165114212745244) (lf 11745452199) (lf 11745452199)) (node (lf 7852498965) (lf 747674508521160716) (lf 7852498965) (lf 7852498965)) (node (lf 16846315699) (lf 11946328114) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 878304192388087836) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 123159932829786) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139091) (lf 7969741118750436147220) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 14093533252) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054252200188107210760) (lf 1116999922186387510) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 565315) (lf 14093639762) (lf 565315) (lf 565315)) (node (lf 123709890961569) (lf 747687705881919524) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326221) (lf 990910673062690904) (lf 3326221) (lf 3326221))) (node (node (lf 1319069) (lf 131951059927056) (lf 1319069) (lf 1319069)) (node (lf 1679437) (lf 828737105206640648) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 945847186716327974) (lf 15906726059) (lf 15906726059)) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 13690830872) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464460) (lf 111059801817096) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091621) (lf 972868785957175334) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624270987) (lf 107212047581200) (lf 13624270987) (lf 13624270987)) (node (lf 102816619602099) (lf 109963242962996) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061571270) (lf 9395798028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 120958627840056) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 13691543628) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 7896125296833490157620) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 828743703081713684) (lf 68725718605901) (lf 68725718605901)) (node (lf 974959) (lf 115462009143366) (lf 974959) (lf 974959))) (node (node (lf 33537319477261) (lf 1008918479804039244) (lf 33537319477261) (lf 33537319477261)) (node (lf 127008023060679) (lf 8707493781512778776584) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 972867685371576356) (lf 1990851) (lf 1990851)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 7046750217) (lf 963880277192015896) (lf 7046750217) (lf 7046750217)) (node (lf 5839151123) (lf 972852294088065032) (lf 5839151123) (lf 5839151123)) (node (lf 7449731119) (lf 93465468239914) (lf 7449731119) (lf 7449731119))) (node (node (lf 112709673787531) (lf 286744) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538661834789) (lf 138550679928886) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510288969) (lf 9396191244) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955258445950812216) (lf 7785185340) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516339626117) (lf 16912769148) (lf 99516339626117) (lf 99516339626117)) (node (lf 67623924949035) (lf 9150548940839411433544) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766861) (lf 111060607123476) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658034801) (lf 8117513259410799607882) (lf 8658034801) (lf 8658034801))) (node (node (lf 990879889489084564) (lf 1080983770423492698) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57730333745221) (lf 6789140484234552836104) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 120957285662756) (lf 7047274567) (lf 7047274567)) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 837765199679471754) (lf 123155772080156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241804309) (lf 666609718449569804) (lf 6241804309) (lf 6241804309)) (node (lf 1657395039200706664) (lf 990889780730888242) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301739535) (lf 119859854393368) (lf 5301739535) (lf 5301739535)) (node (lf 101716973740197) (lf 117661435084876) (lf 101716973740197) (lf 101716973740197)) (node (lf 136354476007638) (lf 90169885884436) (lf 136354476007638) (lf 136354476007638)) (node (lf 8255332411) (lf 13288128580) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642899) (lf 927848737702264884) (lf 14429642899) (lf 14429642899)) (node (lf 1423171021246464028) (lf 9396019212) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 778319) (lf 972858891157831700) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 14764802140) (lf 3219847) (lf 3219847))) (node (node (lf 1269903) (lf 8264843985735028801552) (lf 1269903) (lf 1269903)) (node (lf 99739700883462732043010058) (lf 747672312719130632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584161865) (lf 765703200144965670) (lf 7584161865) (lf 7584161865)) (lf 3440955))) (node (node (node (lf 79174032212100) (lf 3506553) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 8265123215508996046876) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 747674510937079820) (lf 1761367) (lf 1761367)) (node (lf 8121131123) (lf 990889782341763122) (lf 8121131123) (lf 8121131123))) (node (node (lf 1224996691971784712) (lf 963877533110681628) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101717107957927) (lf 131956428636256) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 6567806583544469602324) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 15838576708) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107144219) (lf 1008913531397734458) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 852063) (lf 1630403) (lf 1630403)) (node (lf 1153045214564909216) (lf 7969759141945038684196) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490065) (lf 1062970466124005468) (lf 3490065) (lf 3490065))) (node (node (lf 1843361) (lf 7527109330774125920272) (lf 1843361) (lf 1843361)) (node (lf 59929625469003) (lf 990866690986704904) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 91267250225190) (lf 16846250155) (lf 16846250155)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p32106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75267bccf719fa38842378e0c8f6321ec3d84829908a20a23eac87b0fa938760c581bc990306846404cf599ea387284ac279013a098a849c05b00ce0f4a143c735050e0792848c0670b9a0eba847c20f0dd21b8c15940ef81de03ac0155011a0222ea2846c0170b1a0862845c44d09be354e6a9845708e211b46984d539aa611942308d329aa7354c23c8f02a1131b9c2a1870c889b0e0c2264cf7a112381c23c8cf6a11311c42368cf099eb422467a84791c094226232846119e1421e0be81aaa10b1194782508388f211947835081832a038c0f2507f8e82157483d843d105a20bc44888891076208c81e81c7090941f60f6884703561e663f78798a0f7060c370843d09e137e6374834e99cb33946d58cdb08be36ba2b9c5590ae531f667b8df9034231f283cc4c9098212bc52346438c8619042d14bff907e21e643d8878975315640f685290add2e465c88ba9034a069c5c44ba9976606845cd4b9197522e440d18bfea0ef016c83ac04500fd32ce1fd84091965116669d8f1108b23c2a839cd651e2e118c7b8444d8cf2113270eccfd1c3a118c70650719a563b442318ebe889b049422644ef82fe10f4277506f870218042d1506d808e016c03f47bf8fda1efa835c11b089d41a600b801f00fd419e82e905ea0cb01140a19063803601fa830c2b30056096c0c98352a0bf016c118505d8b96171c39a429b840e0a6a82dc3830236113282cc6e906a1339682c8ce108b6339282cc47508c6372282bc74b06e541561c1844c9f0b16ec10c47318e623e12829c04501091f3618a816101091f063e687c0a0a3037413a504f8dd20d4a794c18b03813b8630080a504c9333604685eb01664134658c205011a09622bfc7530afd32be6578f0f077a3b82657c3c3076e3ca259ec4d116792d0625e84b709762d0264ecc9d195e32941fd8ccc995f327465783f9195132be1ff8c9d996232bc2028c9ca09b3eac3b8504b88020ff478a5049840a024c12c47f790721fda10ac04b04291e0e3f68782988b30cc6228461181d411e2028407173d41162c885930de5410e2c4858b0de53e5e2e68f96a08304e40d5503f8e5a1cac113831703c60a2281ec4c10add10d62b080e9086940ee3ab81ff06e540e63ab857ca06f15643a18570a06b16bc37c8614a06716cc2f58205011a3f6c12b90319f561e92817d00b0e8a1cd2814c757205140b604982568f93220c3e4502b95c6182c581421b84120b94026821aa05315840ff857ea04f03a40864db39b6616bc6da5025a0423bfc811c5b51ed140862d785b11e010bee1b482fa806b00d41c5501f86fe018407983ae845f082c033827f045d407617f8f96a0373be42048cb6a03306340c483eea02f1594318802b030e079280ac8910f81404e2ac85710352404641e900f91121e527f7c6951fdd40363e6880ca0171b9437185a281ab17e432940d181a2004406a5009841608ba803c09b07e13e5e1058f96a00b401477f8ffb1dd1401680283fd07f632f2802cf39081232b2801cc09200330bc1fd8c1e9fff073407e4ffd8dce150c3874a9393e20a2c5494ffb88060fec64f4ff98c7619727fbc63b044209d27d7c56701e63eba7fac09b07e53fce7f98eff080e32f27f9c4050816327a7b0ccb91ec2102477d4843908a210a7f8c04b04313fbe1b482210c7609d40e882fc9fdb1b840c183409fd7158c3788734838b19e409282ae8387070c0eb81c49fbb16147ee86149fd3170c02a83969fcf041c03f46d58dd21cd2368c6d50e4e1b427f2c7470e113f8e42b87a69fc3208444887849fbf1bdc20586149fbb215444188489fb7080401c82129fb3010c08380ce9faf0b5c1094fd58bd618422c0c6f90b013f4e06581af036a07927e8c38b0c2a3f3e3fa885790e6215a7e6c58f0b12098a7e5c6ab02ca0c4a402c80511061fc27e4c0190022020a7e3c6770de20ac27e2c5b705b6084a7e1c6ab02ca128a7e0c1ed03aa15bc3cd889110753efe0aa869302ee3ef63618fbb8f1a211443f461786d2054c34a82fd02971b0c3e9889110e905160a580130289022604c80ca810f022400780868c2715842bf45818c2e16043094fb99f6605027dbc09904ee098a7dac14100423ecc08480ca9f67045c08a81e49f6312743564faf8ca210d2389c5670ca210e2388c7110e4a1c4a7d6c06500553e8e2b384348fff20e43ff47b79f461eda3fdc7230cba223c3e6c89110c11d6e4418804800f1d6c3fd4005800e001416187cc9f57220c3db48538bd617a471a475f8ebe214a3e6c33b0cd60a723b2c7650f991ff63af87fc9f53082417282149f4f1da43de4fa58c2a20147d1c88310a9201e10482148ed31da44034219841208627d0c7cb0f7321cc3dc421d84120872080c1011f3f21043bec8690ef918c60af8163005518b631885890c593e760b0815d00553e6e373818d0a113e6606e80fe9f2f019c118476f8ac60f9c21a476d8c761d0c2ad80dd03e615c441d88410ede1db4416877d10ce13cc07e84030cb53e561708119055d3e4e26184c1095629227c8c1d903ba07027c7c189031a0fca7c2c1b1036e079260cc1db03be070215ec3b507860efc60c42b79f0a0adc15e8da50572398a15bc2cd056e0b2c6c54f8d933a3e2e21e899a9f131c947c3c18b06a10af615e82d11b013e1672c8d8f057e3a127c1c0490291) (ReplayFast.packedGroup 6 0x3fa892c18b209d448e2b99121a12e05e23b6c1830dc21db242ec77710b9447e88290368d471a8c39a511d87b6446e31f8426a23319cc39a51178c7e09ca88ac1f71e51444e026821ca223210c2b9510f807602e2886c6e70a761c3a885c0dd0c76412a31ec35b0c7944263978288a20f14bc39e8570a20b2104433877d1076405406e863b1ff221a411f80fea2071cb41a943438db60d0a880c7530af943fe2fb8260a1fb0e1477450fb904a121a87cc07501fd43de85c865aa1eb07cc03a84cd21e715cc84b8176a1e31d242a290baa1df1e243bd50ed9f3e15ca875c6e107b613ca874cf9d0629439e0708428a1871bc42864fc5826605ca34bc15b090d18f636d817d06ce14bc39e81ed0ab220ec41e87dd201e21c41a18341035606b438187011f8a02342f5866b022202c430888551f561f243d1825705361a5c31e884a911b18e48614793905a1e4a3ced00f0f391e663cc888ca1cb060c27950e3839a03e2870c05b2011437e0aa8176a1bb16ec10b50db831a142a86cc1df0219435e1228c2ea1ab0f9c2854fe39fb63f8c30a50d387ce3eba868c1f90a8e15f2867c1970de2142a866c399086520de09981aa8cbf05c43c788368cb3197c38c8658a19714f42be50c98c8e199285bc549216d431e7d78290a18b011c10e50c381be109a860c77d01fd42fe04d80d2a17b18e41c78428a17707f42be50b9a15215ca85bc1f90af942d68338084a167419c04150b1887a13c2857c539089142b631c865ca15715c4854c84310d51e063c080fea14f20343bc486d8c7e09d23dac7b510d9429607f87810cb9428e36c84f0a1430ff46d4509f90e220f284ed03721033e7c07f507f8fee1e7a3dfc7bf0f4141ee3b5883aa0cf015c02c81e4a0c31d9c3cf4101820240da828c1d5109d412e07e865b0f031e04436503d8c8a10da81cc043019640b600c807ea02719143324ff3873212927f7c0df01fd3f7e02388069fa71cf4297856e8fc71f8c4234fd1824a19e41584fc58e0216bc3814fc1841e41827dac0491f693efe0248fd29f6f15647e04f6186ee3f423b6c5130ed9226e349907e9133082c833489783da404a44ac3231fdd224e25e8fbe88b3354c22c44ef8ab613ba448c7412079185e1928616911316bc7ef48879fe63d82441c563210121ee2ad907a90e7100c825486986d64142422c561207100d61bb8034907317bc8164835807a3f123f7c20d1f6d0a66103829884e70dac1394255840a095212cc20504b1095e102825687cb0dec1f245718ab215c21cbc379072d0bf61b482fc84eb0dac13a43e186f60f8217cc36905f109c61b5827084270804109429d840e0a721c5c37707150e4e1bc8392872b0de41ca44f38ab613ca213c55f084d13b62ad84ec8f371fbc3cd47e38fde1f8a3edc7ef0fb51ed63f787b48f1f1fbc3c747818fde1e020eac84503a92076422881c8f2f21143cb4815908a20523f6c84510691dfe422877e8f1b21143c6400d8fda00323d6c7ed0f591dde3f687768f9f1fb43e7476790721d9a3bac8390ee9219e4348866902721a440947c590d21f123d9c8690f65206e43d881a904b21ec412480390f6200a438c889110d20be444882e9033222440c480b9112202a425c89110951dae448876a905b2244416482191222082406c89110191f7644887dc8fa722443e9485f90be21c23f4c85f0fd1061643981848fcf21cc3f3477390e61dca3d1c8830f451d6644187588e47225c391488f91361c8a428c8930e45213e44c8722909b2254391484b911e1c8a2c2c84d0b09212642585848f4721242c247a190a216123cfc84f0b0907563d081d48f371e8c0ea47918f3e07523b5c79b03a906163c88184801b1dac00647678ece00323b1c76300191d863b0800c8ebb1d7400647598eb200323cac1ed0ab215c441e88890f2a05f40d588870db61c0441d88910fba0b241a04fd7840216bc7eb434186ce0d021a1c367068513c62ad84f08903157424044858aba1212244c55d0911120e2ae8482890f157424344298abe10a21efc37b07bd0f8e1bd83e28adf15642b7456b8ab215aa2b6c5590ad9425610690948aff15842bf505f8416417a837c20d20dd41ae1c1906aa03b173480e42158412085281bc1f3206d41262f79048a0330e0480c4ff587023fd27edc5b31fb53f1e1078fc69fdb0d9c7f650078702401a7f4c3791fd13e6e2a18f9a9f5301347d442178412085a21cc5670871097e106825e84c708341314261841a0982282c5630a090fd61c083f487df0e041f743ed87020fb27cac20f1f2910ce2b384328863159c21844378ace10da224c383089108c61058230845b082c1164233841608ca132c20d04c90aae10782aa855f083c157445187061142225c383089508ae105822a875b0dfc1d644a78aca129a252c5650949128e2b284a28567083c15942ad841e0ab2158c20f0561099e1068266875f0dfc1d743ab86fe0eaa1d3c37f074d0ea61bf83a887e30e041f843f387020fca227c383089d127e2b2849e89431594250457b8ac215ea286c5630a1914262b185088a0f158c283450b8ac6142a7c7c3811f1d15e62b085788afb15842be509186fe424284dc5bb1fe13b861068ee09f8715947e141c5841e071284cc173212f20fc3c4c87b0f1138866c684791b2933f67cb83d2845f1734117479d8f3a)) (q (ReplayFast.packedGroup 6 0x402950c11905c60ac42c5821ca53f044c33787a0a53b013410c529b804200440a1475f8ebe0e2a94cc04d100d4a5e3fc877701694a5615a8144a527044c14e5291808a418c0a3528f8ba61e8a946c3c300694a2e34a884aa51317dc1325287809a3e128fdd1fb236d4a1606f81f321db43b407f52838b76086a940c04524ff016c042527d82320ac293dc5f70c513e962dc8fa4a4f307c43a0856f24ef2ffc361527582aa07c425b873d24e742642b75271865a224a937c58904c9482e2c3920aa4db1664228526b814a18041fa52698032032a933c119028d445e0709116a4cb07b49308570a4c71d0c81b9261a152197292fc7730ec149762b2856324b7046c2255259808e3e12889c5bb2225495e378819706a549562ac85270d0622445ff86bea4a71d3436946d58e8e1b5286cc1d721b1494692882c705922e82928cba505b62ef2927c59904c949363968504a4971d3436592498e5e1992923c6e70a0949162fb862aa48709dc8c952418bea0fc291fc201106948f62c89008a47718041f952359a9a48d45d652398a9a06342ab5237831a143291ac24519bd48ce1638d0ca4631ba4385522f88120e2a916c72b0e4e1c2a915c0a3014a0d4a8d5c6ab235548a61d383af00ba0f5a7d2c04104250f8604785e908063e941f05227807200cc5c9414980920524912c02101a5488e27a906aa4430fec2f486148013002414e47a1853a1f3c3d0521f8f921f9290ec0492437046c0a152198026008406752178032033a90ac01300420332909c5eb0c2a0d6c82452118b161664317504b8c16412a8fbc41523ed22262f58888a41f0084159520d8b32099a3ffc7ff0f3d1efe2f787bf2091482e2c8862ea413003c10c47918faa1e42903c5870b2218aa902c1190565480e7dd8172a40317d480351ff89ea112205ac08d016947f630080a504cd47ee414884ea22344443ec51f98abe03840ea475d8ffa1d728fbc5f51fe947d600c80cca3e7017404251f1891647be02e83ac87c7024c2f783e2a3db1f643c68172a3d7049433c82b2a3d3215c30751e1a3c202d28f3c26104be16240088218a3cb023405c51e3867632c62f58cb0a3c31dcc3d351df83763e0a1cbc3bd0b7e014c1cb51dd8916416a8edc11b028d476602d822aa36f12f48db51d786ce1b6c42551198cee44628eac6db0e05474e68c8ea505b6363a8e8c7532175446e070911aa2ef07cc06f91770ae5473e06381f503813eb60f291a51f5947360cb86f10a11427e39e909ea39707c403a9122a393038c072802aa2731d2489c51c782fa1b6c1a051c583fe21128e1c6a9062d470628983db1e6946fe0fc857aa37b07f4309513183e644c28ddc1f30ae546e634c815b05f946de0aa869309091f7e3ea87dea36b0a4c17751b3907e210443c88670d861c7c32b51b18fb6211a8d3cf9d00560a84189502b8c72196a5a0d02b15fd2cf619291a6948f0c940a9869505f9290659e8a4d148212e45234b3d96822cf45ab51af96022b542688a269493130425f8a42947f292451f4c59834a069c62c51ada35a2bf428b8a64a35b14542978a5ca15b17748564a49899a29228d5c165094d43ce0f890f2967f07c40bb4a3fa3562cfc2678a3ea35712d425b8a429493132c2598a48a3531a4c35f4ab582a6055455a51a782a6207a7a2c18703793bbe64e88731dde10247a251a58246047c0f251a38c162c221e4c5df07912a06295852d0a262a028d0ca2d0c1628a28cfc045028546763a19120903f1d040f884cf21e5205e23d8817103e20b43c784f1039605c28cdc18b03c944fe0788645227d46660c58352a25701d4895515184c619248a851978ca203cc21b516982b645a28cac099232717dc13151918dc243928c7c18b20b146360bf851d2081462e0ef909506a5462639d81f30a4e447a8c3c0df03d6441c8c2cf9f01f905a60f9855901fe1de43be876b108205a42b951838086032a83dc559096e055483d8572a2fb45f40c882aaa30301d40bb517d838a45f415647978f2e06aa8bfc72b0d4a1aac82d8508a2fb19dc284517b8e563f1c1895179808a02028bbc42722eb204c4205173852a3fb28b8c1650949427e2b7909f0e01223e3ed888ea2df0e0c1c08506a2db062c0df516b83a203fa8b4c69905f545961f39164a2c7458c0bb50fba1f620428b3c19103c9429e85380fea2cb1c94394850b03be3e8a3cbc7970fc1458e3c48790a2c3012406547958a5e1e528afc073210145763d8824c8fe700ec1c580b50eee1fe23dec7670f791d7e3af87f2a2b7070c60c81c1021a011403d912ca2b33ecc0a35157808a419c0155155808a454e833807ea2a318047d1470f8e8e188c38750d58dce43528a7c39d086544860f684c3026644845d4514d8c4619928a5c045028d45260c6853d0381451e5fd8d9b228b09147645143900e085c0088fcca283209441f513f873a10da89ec6e504c944ee6168bc504722f5a387c70f0e5a199289cc5450af944de09981a8a26b20bc41e510183f2151c88044ed887a13b2899c1ef00e603fa898c0df01f9442e305910aa16f1d2485b4763904220ec2b946738ce61ab20a8c0c3202d053e0a8814f05361d943b1434382fa0d0a897c63b1fee1f0432d512d830e0624015434386b60d0a895c15302ed44a60c681c0901f20bc40751278bbe01dc85250efa1de) (ReplayFast.packedGroup 6 0x131626484c514394eb609b868924054eae0248142893f0e0c1bf849ea753083c1c186790b454e9e46088c50b454e9649c893d0b4524c649789310b454e8e0d980d2a7430b646e9539f8592361a9cec4c303e204cc84c8ba8a73712b42628af482f304dc2ee873f09921a240bc5399a6da285c09c8a0aa72f18c425246c58992130451346c18d8a1c5c36053938e7a4e4a9cac68b027211ea9c9c52b0ad54e461108cf4904f1294413849ea71f02741314b43a0aa143258dcb430d122c6a593cb550d122c9a9c6c1f10a4a11e49bb4f219eb23be41da8f20901f43ac407911ca71714340ee84a68cf7054c33d53899fc22cfa9c3c1f102a64dda87dc0e102b643ea3ccc70103571e640d553858d162ab287dc38f0d3243ea9bec531070a04dc345937d02e5220e0b28882a7071cf48794e9b9d423a6c1da8e8ea7032a7c1978ab0a6ff10f47aa537d88fa20643c350db8a86436a92fd25f0171480e90186bea6f702c452a53798042006c07a457f89a615fa9bbd0990ad94dd672483c31c6d4dce0b28316a27307fc89c537182b612129b7c133026e29b29afc7290e5e4d7a9b6c133026e29429b5c3350d9941f683e8570a6d30ccc3665251a466371466f82c91b091d869288760a6cf32ec35b8cbe8caf195c97a86c4a6cb1cf4293856ea1f743ec2145363887a12129b0c1f50acd4d7e26c86caa6bb05549a5935b9fc205da9acc3db1e614ce60f89338a6af054c192933501754bde3428edaa17b1cfc97b482782be113a3c7c153071e1a6424388271056204c3c790bd039205da9aac15321e54d2e268815526954d4e0ee8316a6a3054c96c534f8a1614140c89054a69b1d04657534b871e4d263498486995f07c465753478e8615ca9a2c15302e54d0e3a1856aa68314ec28551118faa0bf2657ca47099e4442087ccaf021d4cfe7d98166a67b1ccc3978317068a079299dc695064a1b0a99cc74325e615ca99bc12103c94c76074931ca66b3eec0bb531d812e026c2b3931d08654cce37e86f91d594cc60cb818f089d4cbe267874102ee3eec35f532d82ca0c52995c01b010139162308e44a65313348dd51e9a3d21e9a07dcf9f01f5052e0a591b8a64f0764252532583b2184a30bc4d10c2d4c8e8d2844ea4a308449288bb9058a2fba8cecaa9233a285a0e3c72d0e521c2a0bcc6c510fe1e340bac179038e05d2990c1cb03551e5639e8794a63f018c11853159fa20c5a97dc74125f51d8e21e8762a617019c8044fbd80c64c2a525c6951f7a41e23b0d251179d0af634481370992357a0c2d3150982292a09ac6852351043e61d82bd1819024660e8c49076a3052036c6850e72037c2af81ef0d7e21fc43a878d102a07548eb884b02e605dc213810f01221b64098813500da06143b0531d80ca124c1d64a498986292298dc1f1099e1a540a987410ae620fc3c487d510f24b640b982c90d7d4c6669b8d611acd4c5e39c86850d7d4c562678afea627098c988c01100320212987c05b00b20c5a986c74103e2133c2b95269801e49a2985c30504614c26557860b15414c1e84c8572a60b0e3c2435303826e05ca980c119055d4bfe01080caa5fb469422852fb899649de93b857281771a5436140b78176000c05b52f985c206f2803c413200d4bde32b86c325eb21e443252f39082219c32b52f1850a194a977c099019d4bb634586891611334e78e8f4b07fa334a975c35915854ba60fa81bca5cf055487952e580ba0eaa971c66b02220a72970c2df06a14b7e00c8262a56b0284131529f86fa4a7a3dfc37b0f7d448e0f89122a0f707c483d4f618b623d8233dc4cd0cf5495628892b4a3971ce492a512b899a472a83cc1ef2255226e25a889a8f2b0d643ca4a4da0f22932963c1f3258d460e08391828ec712d43b152218b6248828fcc36b23f14476070911ca1d7060c87544ef8a3a13ba448c55911213fde1b58ff6a44f16e496f51c78082489a8a4c35b238d432e0fc90caa20f07e48a450d583da441a7cdc53f21a921160fd88449073081441c45638ac63e6a96fc04107154a362d5928ca5bb02342f58256a5b713d41f9515b83ea456a829c05d0796414a8b8c6ab22e149562609254a5b31a5417d52d7831a14222bcc1f90af119ee03c8321167d190e397872d0cf6190a96ac06507514b4e2fc83f4a5a3150422752cf8b8a0eaa966c06103c94b2e0fa80e503c9358623984791ac1305e9668c1725960ef477e4c17982e3022966d2cd182e3012966d2cb1dbd48ce91982c505b639da919d2331aa14b2e1e183b71e45305e61683b5182d4ace17081be9f27446415845678ace03a40f248dd84160dfc2e6900a91b7236c46e85a296af12d49594a4d9f2629347c984b116ad0b7614a82dca59319242d151658a720f9c8b2857d03ae076c285872d1f454b1e06e9185206d4b1606f863908514b0e0ff8578a583028c27e83f2a57f026413247098e521cb438452bd8e8a1b2a7f6c17d06ae1d040f685170ade20fc41d883d10f21f7480786c51fda0b240d551678ac6459a95dc1f5018e409a95cc1f706e54ade31c9262a56b12ac43d91350ad94ace3a091a88ec71d040f88763236d4ac64108874906b080441a903110714abe1e884dca55b011c10c52ab8086041c04152a985c2499a953c2e102324a960248146a54702641314fe780b6010c7f3410183e6))) (q (q (ReplayFast.packedGroup 6 0x1d0c97985709d4f46ac26f4e278b8e4bc26ecd03317c935d675381c697bb2f747138dd9046e311a5eecd75179a08e45ee4d75848a35d2753cf2f0e5246f43978f2f257a07eca388ea6a8e71774a2e537783e24dda753cf2f1d4e51cc3979449021a409c07292cf094a28fc6148f59047e3842797cf2f2931521ea2984e4a8eb50449de4f2f866a07eca39828b1d4e17c4813941128ea18aa1dbc3c3076e3cba9d4c2ef275233d2620c015290d30de39687290e1a0bbca49854e97b711cc22d8c3697932f6c5e48239188131fe637823718fd52660fd9056971b2e3411c8b9c9bab31bc11f8c609ae7375411f8d729d4f51cc14581fb204e3a9aa38c5c703f651c2a4bcd531ba611646a984551b9552562da8dda9aeb35d411f8dd89a37345c68f84611a355166178945905d1524e92b9336a44f489c3fc87ad1f4952462d885ab1bb1523e2d685b30b723c62a46c5c72011520e6e183fb1b6d4f362e3827f20113a9e2f893cd0ca53a46748847908c63a9a748ce9908ca3a42912c0550406024c8304bb9a44a2eac5d7846117714896912847908c630da912cc1508ca302a6fdc4631b95300600992249687520c5a1854e97ab37ec6008bc104722f526fdcdfb1b4608fc6b54dfb846e09146fd548b9b56336c2328db4a91310f40998d46a90f009c107948582860bbaa41c54f0a1a046c09282eea9031cb4385547d985236f411b8e10a8f351e4a3e547fa8fe091c11d8e14a8ff3a8411f8deaa8f351fca3c8bc4a8ff08ec1208d6ea8fb37ac6c7823717e551ee7508deb047e2fcaa3cc23517ad51cea3981c6a8ef3a3c5f983c31d4137b66f68ea9047e2fd2a39d3eb28e551d687884e4a8e719842f8862b0212161ca38909b227551c613f822d065e415a5a8c5e10bbe2d4289dd13b28e208fc1228d6ea8e3370411b8e14a6eb4dd45f1546f97f63b241e18eb481ab10ac06a543b841e50ea334c6690d1950e633c9438a8db1d0c930546ba2ea446a901c325240551a657384cf143d1cce3999467a34a112aa32c0150046034aa31d3470bb64982a30c5db0cb94c8e3999322a35f1cb4394870c949329248d7545f894a28fa9c5d38b09bd51769a1945ba15219629c5d38b0a9d516608c814284e30bf43eb8270a1ef1d0c87b5457818e152c86c91cea8ab07a489b54538e521cbc36653db9bf24f6c82c544983b2078c086541b87a250941eb47038e664cdc7d982ee879f0dfc1e741ab83561c0a99bd33705651f8e86a87e306854b6625494489ddf14ac2b84c9d8e6617ec133941b013a07921a0d2d903960d02439cc9d1dde21cc20584071de54e6e9cd810ea0f3134483c545189a25142036c32b097a1a4c0aa806ca8a301d40ba533582aa4cd48d448378a6a20daa27c32b099e4c82a26c399094d512e1d084a68faf1f143eb5449a72e28faa23c5192785511616a8d50a8873a8435a8ea4a8833a74a1fcf5d0d6e3d62a1ec8710dfd50ee99b802a88f704dc345847a81f703ec2b852778e821a4c25a9276a87304942275401853e50041a85327a64e184aa1bc043010150d60eb857ca3eb003c8fa54338bd63d82949c66b25254e2e396872f271550c651f8e9ca5f3062c97c8350a66f1ccc08e9336a8370284a0d49c589ca3a724c6c4cf09a226324c9c993138a133447353d786fe4f5aa17ce77057e3712a16cd9b1cba0b1c76646578bb61cfc32b42f982a60be2a15c60b1efd50a624583d0a84f17141d754258732137aa11c3fd1a714f5e1c093d7284303a4219541f8d124fdaa0ec0e500d1506e2fd8266a83330a477c83c31eb1505e8b88a3ea82b07f42bd54118b0e5042520cd3f1a9e0fec6974a3f947e29029cbc49f272d504e77c8f4d08b63d5aa08c5890ca514de29b8523168d4f5e2ca93d6a81f17e41f84f2b8bb6310479583b71e25503604b809503c9502e007801101e9502603083aaa80f17ec1315405852a45a2a01c0a103c950060ee8312a7ff003c00c80d2a7fb0124069802102854fbe19293eea7f71ce4267852b0add4fe6261856ca7c74f8c3c253f7887a20629fac51702fe3eda9f9c5fb04c14fc60aa8693275b132419593aca7df1ce40f484c902661a0c90153ed809602229f5c72d0e521c2c20b870c9f0f0a947c353e9a5b21f643e988430f1a21d4448817308ee1afa914d229079912fe26184bf14394f9e11091b8a4e71cf493943c7871e055426390e710221e24401882502e20f1c2318482a7cb495c2a753e382fe1daa9f0c5930b32194a9e1c55f21d61b849e1520382a61a54901521fa43e0d8a9efc38306fe46ac49447098c461c220b0c3130622058480453dd869e4ad695a8350a7b7064c13153218e7a04c429793208f3314d43cc46c58d8a28ac2618b00a7b304cc1c28d2ea7af166c329504182fa0d5c82053d589b246f2939c1f1098604dc2939272a7a7425c2b753d183e2472a9e7c5f10c514f362e283d0a797062c14f8350a793082c1078310a78f17ec95153c597fe1b02990c1e90ade20fc41e8789201e4c840b94819899246dc23d881910454f0e4178850a7831ccc0d8813f239207929dfc5350f2f45241ad817d0f2d4ef62f8862aa593193496453bb854a0d429dcc7390d061afa9dbc529026615b484b8170a76b005c01280d2a767151c85d53b18e663ecc0a153afa7362b442578ad8898b131456c84c71455) (ReplayFast.packedGroup 6 0x4d063a4853b286a4d02377c4910e691bae37586ef0b45544e373870caa2303a421b550f8e5e10ac253550d87621392a85c015004e050aa84c48b09ea4b6c2cc8448aa0f09dc98555058096032a402c11b0a7e112a0d5c13303550f7e01d83df100a0e2aa81c6610e6947c61e591f0aa030b8c93354ff8e9246f28f9c04723e553f63a68664a9f71d34a7cc69f0d9553de00d8142a9eb011c02e83cb010953ce008807ea9e3026c02480cea9df134c81443df8abe156c1ef54ed80ba0f32a75c269052153a697c8142a9cf017495554e5813600aaa71c09501363e8a1efc08f07bd53860238084a9bf1d4c80951418cde0a6a243d3472282121aa42c6f90b5e183a9f9c0e1290947f69f991fd1f45537629d91c4a9b71a8439a4a4b89a2292a938c1ef00e649c2a6cc4d1267548ee052923aa063019c81854d78d3e1b32a6ac0150046033aa68d4d105b60b1c68454d3946201cc4fe50318b9a0eaa610cbcb18422e745f385b7007220e4818821293ab01e403b89d4a9a3336c1648d82855b44641564b1ba70a2c6a6b1c0731419259e9c289cf0d12259a1fccd631a720fe46a253858d064e123b0c0730ec1533e33a86710e69533622e8daa9b9311846e454cb83d207ac4eb4a3d947a01cc50054c98db2146c37f54c7827a04fc077412786a2049c37886ed089121b6070886ca98b04cc25881731fc21212a61c69d0d36168aa60c5f7257d52fe3a88335257152f634984bd0d8552ee1cc8ff303c610da14bc29705f54d260aa84bd26913fe685c8ff8a30307bc8c054b98e56135c95e536b8e964daa8ddc743237552de1cc91968d7b1cfc8dd883f108221e443386bd0e3e1972a5ac319207552ce01183f2a9631d1c84454af8e8e1992252c69f094952b631d80dd224d52ae09f80c9038552a62fa83f4a94f172439a54a5a08a1cd27b9c45b08e63dca97bc5db25ed44266b3908326311f06884831689d33d247be84e91ee509d631d865b0f8209d2a30c73f28c1521631f911b290a09d2a51c51b087a3dc269ecd3d1a9952861c0859b0b1a18a420c549f8bb61b0a6b3cd671e35246648c891b005552762c385910c514bd697a865c81070174041549b8bfa0fb230bc5e10c2d524639687250cc9518e39f9462a62b05948b88fc326164c52a42c8150f8d51b63a78612a4cb1d0c9325411a4724ba42ab4d3d9a5e0ed469e4285850a0e4a713ce8f077e3a8244dc511113517ee2fd8e26a7ab16e4a48521d837648729a0c6e726814d461929350a1cf18fc87353c18e9e4f527c3c6ed1f0d436e37390daa65b1aac996530b8b9a4c2a7d6c37f1f591e8610387a0a25f0dac897414f82a6053a9d8d46d268d35c69d88243047a35c29d8cdcf046a387a9d4cea11bd608e46c753379d46323c2048e8ea6471d042b75297a52e0e2a000c001293137be6f782391b294be6009801b010900060e38661000142fe25584c31445422e2d193a7126212dc4934f23882642fa6bac6c525e530de4db843d137d2d0e2fc83ec800300040e347038e063b7c1dc8efc8e070efc1d98f22800335d43818b4321e21cbc00092bd05160e4c92c8a4925e52d0e38180010be235d439687290e5e4ef42c5858d0b1e16ec14581fb065e50449888107020a464c5a1908925f20fcc99193371be2128c177813f0c612d0e39491bd1aea32b461b4703800217c46ba8729237a01f414581fb066a0e4c7c28105276219348d783cd07321c0c312853f0a9632b439986c505de4ea4a4b908b04723de2381cd7500021ca48de807b00fa0a2c0fd832f27ae041c08293b1235e0f3421583991f0a1cb49de858b0b1e2d0c97c93370e060bbc0b393c096874ef42c58f850be21cb4a4293db2876064c5a15485a66e1c0ca4253b18be2194c2e283cca5e736f470882391eb136761cc917099c311646a9846f08aa356232bcee1083500066ba92590be235d40008d9d21e21cb4394870d0a7615240fe828b072612a430183190c660cd4197862b020a162c656932325e6524c67a838519c22b9c32b8ae4a5e733d4915cab104422a326f8c64d23de50823f5cdf50fd6366a6cec001066a1392656c04527611fae11c8ec88727016ca4640b387f232b2000cd75020a01f47c2807b051652349eb8335065e07ec1e583b125e617c437a80f70e5a1ca4386922b033615242a5854309be18ac23f858b0b1e504499190170846022c15a8d9d06ca1f943f587e9000e1dd43d480011f4a0e4c01d80b2872731ac2308c7280033194059800100720e4c6d34d9d9be2365c2308d9ca9171eac3ba80b2a4571cb4394870d1aea01f47c293d7079601ec2f8948b08661044315858b24564ec4177522b8e5a50ec9159336a9171cb4394870d1aea01f47c2807b291a50449f093bd276214fc9918df69d9f31940d08cd09bef37dc67a4ebb834234ba650c465194137de75d8ce11ace08e46fb4d679ee6118c6b34ce188c211e467082391aad3aee67a948b19a208e48418f1a9bf733846fbcdfb19d53386230847919c136767678df7047236726f8cedb1bfe08e46d24d979be2365c11c8eba99e33c6c11c8e0c99a3336c67882391a6d31ce6418c7304723342a49cda928e3380c11c8efc98cb31dc6328239194d4bce0838d759aea388e33081c69ae707f48134bc9979235cc12282371c454bc62e3822ca1571d0c855865a9e5f)) (q (ReplayFast.packedGroup 6 0x106a3ccc1390d161e62acfc53d22dd518e2659462a3ab0d6c8ea559d8bba4adaacdc0b102015666328837f070203cc21c559783ba07640df559587063dae7b58f0d08c23dda5d7c8bd0762007c00b88a1010201d45d78c33181e118c5d94c3388be116c5d54baf87062ebc6198475181545be0c6916eab2714c428c89c0ab231914218558fa2025282959c74b03ee4aca389c0f30e2556361a9834d0e4a4ace95992b8ab17061c09e81beab1319d422454fb89ae53eaac3c1f7037d362e30590aa9a2b14d453b4ceb9d4a37141658ecc99b3336416b8d1499b3362c67582c319b1362e16082d91b15561650b84cd153d560e38387050e6956062088fa2aaff3be47ae84791a9155f66a8957b88c63d52abcc0a307e953462e4869f23dd1f7ea6887deaaef17c42f98734aac7133c0a98325167d513e1ae944e9a23357c67182c71a21553e7ae8d491e6636f441a8e46a8d3553c6714579837615e29add46915c51a5e34c815526b61a5a092ce6d024a3f0aa47c15f2ac536cea4793d51b6555d66e786b71ba555ce3a88df0aae303ac05181e4aadf1a7c3558336aadb1d2c918556b9a7611a469a556984c6097c2ff8350aacf029420e5565a67e32eaab1c69f0945558669b84711e35480620a9200aabf339c1608d88aabb00fc1c54d93812a3e8a35acd930d6a3652004c33b001209629c4c4b5065a05549c49348aab74f0403f48038c8a509a1e4d347107e200c1e453738e9e13548de4ff98bbe1d0c2668ff8a2e745cc03b807913a545ce4f58073143939b635593728fbf39b46da476789ea50e221fc3992a210df614a91730fbe45a2017c0530b7e0df401785a7040a02342f588490f3e1ff43b3843f072d55662048e66a6f74dec4f555578bfa13ec1f9549f814a1804131549ba99e113a731c4fb293534ae27a844e9a2b345416282d51cc5345669582bf1a291ede25786c289731a4c25c949e8f23054c3c893508c2b18543db9048835b05f41ad81aca3fb097c07691fcaaab478c15f8fab0f4a3f6a351c5650d45554e88c82b2a0971cec82548338a664102409c3db0dc2060c87584f3106607244098426a63b09f4804464d83fa026c21a87290c9a4c748de523d83ea06fa3f7c277247a1fbaaa8c36902a61e6aaa7d54f08ee11ac6e9554f9bae11c46e651358a260f6c27950a781be429c96244f38ae244d4279554d89b240a2aa5c23b047e1b0a63fc24518fd4eee37693baaa93143c8e255478ea255160fd8372aa870e64a10553d8ea250d296fc22d0456164496f55278ea24ae2a2dd45b206d0b761ac82dca9e31d44a934ffd831a436c2a18ffd037e070420a94f0aa77152c388540384be0274a0154a5865e4cb2748c3350da137c619986a10da5346e2668572964b18ec58ec74324c246ea46bc4f708911bbe7488d1a8c2f1d5c95c8b1d164a40a43ab93b30516235c85b81f90ac20a3c0838105066e185c269807d00f6519c377952f070245041158949272225aa377c209041e0bba30bc10725d218b427086ef200a2b345728a8f15d22b9c50f873b1566088430b46efa0323e3c32485fd0dde544258ecb2520521d5c9d988d7095242dc26a93c1297e4be4a528319051e041c0828fdf25d2062c1558b1d20323e3c2c8864923de544258ec62d200a2c746f88fa2963b01ac9288b0f163a2c4aa52c75725712c963ab8b2525714f5ea9d8cbea5ef0c9c1968aac964f4e1459352eba87246aa592d02906664bac85b832f06321d5c9d9828b11ae07e42b0828f020e2c92975c07b00ba1384a9e91ab28724c3a592d2e90312062c0ee8f450c5a01ac59292eb0e5e54f403e83cb2a220fbc80288d512b62b940bc8ae692b7256c4ae952ea5d70c5c9e694a521c12c960c4818b0c5a083c7c982b127ae16640158f8f00fa40145928ae925d62a82592cae5159a2ba457392f71541235e0fc8561164a40ec082832f262d235646b88d5005555062ee824caa7f10f48db553d8d421aac270514187ee54dc80250a1822645026dbd0a11b6d54ee78084091ed14cfe77e84091ec9320e3978393062931ee63d8461190542d62fa83f2964b40a485a807b09a607e43ab857d0362158408289a2963b2c7458f8a330f1e2c9285ac56103f201143ab857d036242d24d1d33f03c913a64d189a1134a26742ee868309d152a620d94a9084139b610894d11cda0b1469d50238b62408aa4ac5ab292954e62048dc2a91700e4a458212a347468c58255378b3616343135535a2e24c2c99655338d420c4aa98c2a1061d54be89681bca9e700dc0d080b8a62f3ecc8a550fb8c7e43ea73cc5eb0c29343e92c810c8fa30814046875886830064a79431f863e34542308d0e863f11e42318e7885bb0c7c14a86950db61ce434283410fa221d444282dd262e11ac380552d8eaa19921a0c7d30fba0d0284fc52f03da427aa95c18d03f214f40df518d8a3621ea3c9c51d231a1e4c43d55298e2e1c5421e848509e24f8e41788228c9f4f8c0b941958c9e1cd20c8c1950321539602194e4aa4f0ccc95c5525865e40eaa91c1970de20d427f9c69f09ae3fcaa90c3d109c9547e0ec81bcaa3b19341d18436aa3706c40a154bb8e521c9ca5d4191832200aaa8cc1f5204d292e1928a4aa96752cc2d15517886210cc39781e3094d5456373850ca77f04cc9df50c3832e430aa1ac33506e5) (q (ReplayFast.packedGroup 6 0x25b61bf838312da46ac4d348ab86fe0e0c45549cf86fe0e0c0aa8153139d2d5e3a0849f06fe0e0c35f8b5722831a544e7494786fe0e0c4a391ab12993e860eb83529e5f0dfc1c186930d2a56a2664c9b3235625ba5f8d43d1079271e18d93e6932b19bc7d0498f8c6610c24c4c5dd0ff523a61b5806d12a1234e1c790e6895b26f4861897e895718e431d89ab2b32254224fc49f095612b424f44af81be03745f844ad895e12c425688d2895f12bc8af84a92309127e4c484a92b4a127c47489c71992263c2678994938f0dfc1e688d2937318e479748e98952569447484cd09a2271a474c4a92b4a238c26588e8931345044da84a90b3e16342cd859511b6132426389b9131246169e0939aa283167c2c6859b0b2a4502498c59f0b1a166c2ca8930a2bf12c447444ab895612c447151418986236a89bc029003e009400b88bd0a8e235224fc4a9093e1c9c1bf8383214b4c94250504b8c7626b20f0c1e10e693e9635083109f43044c14ec33b053a3e848244f3d83160d32165c2cb1f49189e15e86269013003440483e499c333841d883cf003e005c0424761802e0fdc3b04c25870230947884d5f85ae0b546af4dd5a0521542670c0250052007c00b891919930dfc1e6491b8bd20fec30843cf86fe043c1e7891a984b33241fe8f42983b18ec31c8bf1929256644cc4bbf87020e0c77684611e792e9e1c18d531e222d766af84631ed9273e4bc91ab1375203e289880e939714fc5c849af86fe0e04a10497787020e0ca8a495f895233824adc1f301f924f60f98907a30a15c247cc62f200923162a3958e883f4ed480242bd86fe0e04ac8421d8a762e42036c28b083e412c03682bd121e0bcc2cf8029055e08744524761804a033a10ec58d002e087401490690402051c3b042bd851a0af4452850f2b3208040f7893d11fa2424482873b20d201cc47c88c5066a241a49ec8a505e6566400f8595297e41a41188935211a16342cd862903de143c0398bdd1baa151c49e89b10e6e273a49ec60b12450af614682bd117a22940f7874b0a1e566415e88fd120a257ca1a8073120e1cde39f88c4857b1634012859b002e0dfc1c0854b019e18ac834900507a2305c4c3406da096107c452850f0b1a00942cd8017070201b415e87370e96256cacc832f051a257c1b9473786fe0e0c49e91ab065e41a41468977120a26dca5f92b900e605544e5903b0e6e12f419690f3138525deacc897716ba23f44d394bf248e26ba5aec97711f3037c0f7807301fe23e43be88410ae125de39b873b2572242247cc0df0c72449c46288f9297e40ec4e348f986fe240c47c890709b20f4a4afc1ef03ee07fc47e8903226e241249ec1ef2b3223d44b68979297e25dc39c8073118a0a344b948c581be18e42ee90a4857b107c825806d1196412c477832f083e229428795990b3e16342cd8595297e0a3481d8925127a0af449a406d80da2312479c30704610af6ace89308403167c2c6859b0b2a4e9a036c8a50b1a00942cd8017070207bc036820120d20af4479833312b723d4146854b019e25ac4acc62b200923ce2c68017043a00a488488f3028201cc1938ba7177e0b545f842bd914a143cacc89070a920a348af89c6840301b4452837f07061abc10091ab057a23cc1958073051a05e448242bd8d5e00a400f858d004a166c00b838103ee1524146854b019e18ac0a384df200a0af44ad420191ea0cdc884406d914a56644ac895f228241a448980730d0a163400b821d06fe0e045ae8c25183a2f3c1008375124a4f7c212806ca2830cac0f7959906fe0e0c4d8897901be46ac4dd8155097a01cc877817692bf23bc48994f112792566452959906fe0e0c479895f12ae46ac4b0906912b253c4556495980e607bc1bf84bd065a4d741e88958a0974504452819b004a005c065858d0b360e0482580b112460a34314841cab63055425b90f2a097566449280df128607ac2c6859b07020a3431489350c72412c20e892291bf237c86188cea283450420f4dd58b3e16342cd859522be24c263fcc7f1ba945061469141114a143cacc859f0b1a166c2ca893103d6457e2cf858d0b3616544928935274e44de06f915f206d1e760f589ab12fe238c2af80df06ce05f4ad8879d226d56c61bf838302a60554ad7c971235626d2ad6c99b2aa256ae8d5896aa283066c0128017051a151406685450b1a166c1c0862b200a248a459c381228122ae45591ab116549962ee9264ab2b075c1b9489fa61a227a20fc41f11494e6e83483ce99cb1364961498ba4c215aa20fc98b083d265e4cb89c70e86272a4cbc73f0e82270a4c5cce5221245bc00f859506fe0e0c95c903b0ea256ac11891ab06fe41a426f8a4d07a64e6caca89970a36262aad5d16f20d256aa884c1f720ad33968468029003e165400b83832b5a08c41979069028e2ee46728245221156b68469069227556aead695ab138214444e455ada11a24b428d8bc8883f009400b80cb083d56ae1c1906911d601cc62248c992ae257c46480df2aa156a647a91ab11fd107e1c0841b083d569e19a903aa4e31cfc923c5dd24e12e461c08383248d21ce31c90f6883f107c2c6859b051a18aa20fc381083e21cc47d8029003e009400b906911aa01cc0a18b90975f2ebc47c55a58d3e127aad1c58d0b3618bc33255a1a202009400b83810196) (ReplayFast.packedGroup 6 0x567c2cf859b067200bc379879d2b660e041c1896b110222bc16e91d109d10b7624f959f133a25ac34a88b51336220445782dd12ba0ce4014859f0566156c39c86db06ce0e0489b8325277221d44258633183a10d42b289a09103567c4ce81830a36156c3418739093e0e0c25788ab20e644dc34a81ef064a554444093b89157127c014801f004a005c09488d503de480a398c02f0956231436f44ab89561b7e3ce88ee895724c436f916f2b6622842cf8339005200942cd86830a4e12ac03682b304ce39fc729833b1db11b7e45095b306fe0e0c398899f116e46ac36f88aa916f127c458c4df19c122ae014801f004a005c1bf8383235625ac46a888b864a4f42398c54111560ce4014859f09560acc2cd802f0de656cc45089310e621a5448947318a1e1cc42ac87390db60d9c24f88b1109d1cc6036837f07020e0c39895172b72412c4a547318c66143c36d82bd0aca1cc41ac890e8e631a0c39c849f0e0222c444545658aca127c00f802500da1d54147873520d2423407a83cf05de125439848ab89562284ad9849f115626d48c289bd12e222d634893e3231922c6421856a89570dfc1c191ab22be56cc45087390db60d9c1c08683116226d48c289bd231a10f43f68f411e4e213c21284ab13560af44e148b186fe0e0c8d588ab925256cc44d892c9153143c8b79592914300bc4a14833912207c4475479d805e250c1ad95b3033600a400b83830d06050c83845638a6614d44d2402fab6600bc10e89cb1722143c3ce8833051e26bc1c18563276a16342cd83810c560a2c802899f133225244d0863f24c920ce0178b910a1e25dc1c18563043a0d9cad989030e82127c2b5883f108e21e43a08f2f02f6127c45e81f110660cb40e886bf260e1194ad7479d805e2e44287897702f60e0c2b1821d06ce56cc24f879d120622843a081f30ade211c47888bd106715641bf838320f65544ad4479d804a00bc4e5801712ee05ec10e83672b66127c014801f0f3a267c457874103da2ea4257884711aa15641bf838320f656b23cec79d00520e0c0178563002e050c4bb81d70dce0ce42cf874b06e60cbc15982ef1f0a1c2a3cec029070600bc2b1801702862e44287897703be05ec4e5821d067256cc24f837f07022e9c9c584df087246ac3ce85590e8207b45d4883d108e403c41988c911511e7645b80b10f39229e4a2822112ad229639f85db149515861bf83830bb63cac608845b186900be01791c5005e1db42b08922913f30dc798456180da009419c8029005e42dc0cc876d216e16342cd838120524ed4802862b207607fc2b0859f003e00942ca82bd051e198407a958303ca0c2424a86ac913b0dfc1c086330c7210c447e4851993e4fec65a48138e7e0dfc1c18c1d109e1a4c34a880fab56266a3b6c3810a8a4f7c20d402f805e24b22ebc72f094d00be017828f126256cc01785d703061b843a08923114a07cc89a8723857a24922ebc02f0702188c20c854b083a009400b828f019500be49a802f125a175c4984691887a4dc22ebc9970bae1a444d787230c7256d2391c9972b6614442ee849f13151a46370855b06ce56cc44d88ab0d2a1a44425883b113d1a4631c863b1162566445345d783061b841b381f324aa56cc24f91bb107620b40f9855b07ee1bd428884f309e21104391889d0bae1a5442586390c76269cacc894c8baf127c8dd884110ce20ec1ba880f1096196c93186910bd2175c7ee4723893e46ec423883b03e60dfc1c18723101e212c34784a7029a1e6c06e80df0ed9203e31c863b0edb25b4acc89468e47127c8dd883b0d2a212c31c863b00da0dfc1c083832a2e252a017c99706ce56cc1bf8383268600bc4cf89a1183a2674457889b0ab2144437090372516266a36fc69512d500bead9837f07020e0c40795b7005e270c4df889b2a2e26da017c80f2b6e56644cb83672b6600bc2ad86e10dbe46144a884ab116e1c8c428851901ba1df4433882f0cb6439420180fd03de238a36fc6e10ab656644cb83672b66127c1bf83810a2615ac42186df131e213a36fc6930d2a251c3b688aa805f0d9cad9849f06fe0e041c189bd129e332445a85250ab215ac06e8b250c7607cc963883b108242ac80a884b0efa100c20482730dbe03fc76e802f1dd5203e4cb849f00da203c31c8813137a253c45a852503e645dc96390ab01523fea407c9c3137e203c4a95343935e56dc9a1806d288e56e631c863f12a5511e4cb944699930dfc1c186930d2a33229a1c55f132e0d9cad9849f06fe0e0c4cf89a1183a267444d85110dc2266c9a1928ba35620ec945896aa88f24b4409d4470a26204aa23c3672b664614a2355b7932e0d9cad9849f135626b44d4855911361444370896d0ad61a54421884f2b6b18ec036894aab67167c2c6859b0b2a4e92ac6c1f703165632ad7c3831dee11e47aa55a1a3a25682ad2c14302665676a1e958f9a5e54562308d50a87b0e0c6a35435828635429fdc461197d4f7e0128017216e43c4065539b83e24c1a84bd097264523c606f80dd11fa566447851d783d207bc450514186fe0e0c3499140895b0e041c1884b23ae1b64256535d8aca079424a8734a64b07c49fd508183e64202923c755257146161bf83830d261a54ad7515f8aba156c4d948df87020e0c46f441f87ee16342cd83810c5e107a843c35b210d))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c1c0802f130a430c0ad89a52b663d3cad784e90aa105661c18381130a430c4e0849f06ea0dfc8d5829f137610f478f84851cde0e440ac87a08ac7056c0178381070625ec861899c857b158c01795b3093e0e041c18565057a3c047aa8f5d08b6118c7b1958f0ad61ce4313897d1356430c20f89a90aa220f40dd8871083a180ca64462786fe0e041c1951709bd15ae1bf8381070626144d890c32a2e270421e89ba857b158c01795b306fe0e041c186830d0e0e1c4c289b11392430cacc89af057a10c44e08955117627343198511258e07cc1f090aa8acb056c01795b307020e0c4bd89a5133e430c34185270a9a3d8a2b1c15b2b660dfc1c083830956545c2b189992202151c2b244ab82b600bcad98029002e0e041c184ab0d0626144d289bb11d6430c46289c10286522448444ab82b600a400b83831e023d54231845b2b1e3d8c0a184ab0a8e3e322b2c15b29422662255c15b005e0e041c184aa8ac70dfc1c0838308fe545c4b689b111fa4fbc46c44e986fe0e0c8d58979093e151c4e488eb106607c44e78325213112ae2a090c312f511f634a888a883f1d042b5415b82b60e0479d838787020e0c77484611e610b761c08f3a82b700bcad98029002e0e041c182dd02b6430c10e959f130a1a0c7808f5508c650d20adc15b07b624b20adc72302b50b7616e850f070e2e4425542dd85ba00bc1c183812186245a16ec15b005e0af416e88d907b6237a16ed5b302b60af420f82dd08fa0f6c3b1896c88fb127c1bf838312de46ac458441f937a0f6c4d542ddab661a5424f87410ad62cf4657883f10f2552a0adc02f2b660e041c182dd1302430c4df847d132e270c0ad8c370a32127c1bf83810706545c4d683db1dd215ac5ff841e82b70b741c18381005e260486189bf06fe056c4db951726b226b220fc37f070646ac4b98695093e23940a98325271a1afa0add5b305ba00bc4c083830702430c4df8519083e11f44e184e90d260e0c1c090c3137e127c3418689139a2594374918f27960a4c4b9815b0d2220ac41087db10760bec448831903ce415a274c3831ea911f620f8383070200bc16e8981218656cc23e8c37216e27343418f5488fb0b74274847d135913a616e8383070200bc4c090c3137e127c1ed84e9186e158c5df8f428ac70f6c1c084d321fa2642274c38307023cc220fc2dd07060e040178981218626fc27489ad07b6107c4e1849f19c2227c4828029002e134c0a188e527b22642274c2dd07060e040178981218626bc48283f7004a005c1c180cd117202c423e8c37196911f61bf83810706545a20fc2dd07060e040178981218626fc482817f0a320fdcad9849f004a005c2b487411752153c41d880d08fa254c88e89ad135e033445c841f01623294231889688fb0e0c1c090c3137e56648e089ac85bb0b741fb858d0b360e044ac42dd87ee009400b80d3093e0b7423e8761020e0f3c1bf85492a4111f61fb95b32a6e11f4341860b1ed111f616e83f7005e009400b837f07020e0c4c290c30aaa270445981bb08fa26c4a1080ce88fb0e041c183db1e7634fc2328f3085bb0fdcad9847d2a6e12ac16e894289570fdc2b185311152242223ec3f70b1a166c3158710886b00bc48b441f87020e0c79f8f0507fa33021c4c72b0e190e1e292851913790b76341942a805f0b74450859f067256cc014801f004a166c1ba859506fe0e041c186830a6210d4159806d04ce08cc1c395b311420b7421a838900da0ce4014859f05661a0c1fb802f0aae12ac1fb858d0702107c23e8ff103760bba255c2dd005e10d445095b30d0613a223eccd319663bd42018caa883f16342cd862e871356cc01788a105ba10d420f959f067200a42cf82b30a621a0c00f80250b360dd42ca837f07020e0c255847d00da099c11984e9070f3d1c7b88f171e5a39fc7298e250cde044c1c383890b8617bc91244e987ee16342cd838111f2007c2ca823300520e0c8ef907119ea0d6445344ab8d061a4c34a84aa88fb0ce4014859f056614c434187390db6127c2c683810eae4ae418c93b910fe21dc40e88710dfe180c8028ff105de04a40dd847d07f63d1a21ac2dd114214c4ad986830052005c1c1843509d245bc0a1907289d3159421a837f070646ac16e88a12b661a0c1fb87390db61e740178367093e009400b86272b3e23fc2ae84e910961b7c0698c248dbf18cc1fb8575113a568c482462786fe0e0c8d582dd114256cc34183f7005e155c26f849f184a06ec5d34565886a0dfc1c191ab2b661e7424f8f2f2b3e22c221ac2f305ba2284ad98683005e10d434984ab99923c041c08f3b07ee16342cd83db07f625b43138f68886b0b7445085312b661a0c1fb858d005e166c1c084351e8e3c5c1fd862f1efd10d61bf838323562284ad9868305ba0fdc39c802f093e15542a684ab116606ec5d390710aea0d6495c832f12c210d44b144aba2be1ce436d8367057a12ac4d489b309d2212c31f806d129d13a63418739093e21d4a5a91a8895714c4341873906ce10d44d393c30c7e01b44a644358a621b6c1c08383087a46347858f41105a0fec44286fe85bb56cc45087390db60d9c24f837f070612ac36f959f0e622674341855b0a360b748d5899b0d26528c21e918d1eda20b43f68575110a204c42786ff134218cc301866485bb1cc445084ab0dbe) (ReplayFast.packedGroup 6 0x83c1058e6d127e230448a89270e761b6c2ae873112721a4c42688790bba0cb4a5e4731841e082c3b145618412082c1068ddf0ac235e207dc0fb051e24ca35fc20f041608341a7834d0e564d4a343c1f7225103ee35f892f0b1a0dac107801d0412082c10680150e6224fc451864f0e7a03740f9807f0d0e1d84488822102a62eec5e98bd1057e0cec48689150cfe03ec79e8939125623b426793f48ec3005c2d0820f0b1e167410585971cda249c8458761274a1d8e1998fa48ec3055439e832d0d264cbc59f86fb27a51cc6451872380e6193a35fc6bf127d1b7e29c91c48d7f1afc2cac5950d0d1afe35f88ed06ba1b7c48646bf8b1a09a4148836b041e0074105820d002a440479e94d505ee441ca92867f00fe2454451892b1222230449c80dd0ab6060c110807303de1afc3c846df8412310235fc33b17a119fea5f867e8d23177432e46878412082c5ea415b83e601cc0ad467f841e082419a950b05cd0cfe486891506ae23b217bc90d127e0d6448a42f5867e0bd417b90508c9f16842c7859d0b2e4e9a313c74722990aee6c28d8f0576337a2c6c58d0516242a2cfcc211891166e29c83f48b2b007400a807e8b1b0074104820b002a01fc89d456b98fe2e345c545658b3a163c4ac4563a7c621ea2b0c2391c610c460398174861f0c441878727043913ae884950a89d301fc0398bc0895f17746d144ad9bfe369411b8c0281f7065c07d44ab8c960a2224fc32f257105b60f491490a5e1f843cb884302da0202242c72b0e4e56541a8438f871e203441084290e3e4c1222cd08f05dd115e0a987890faa05cc9a881292369114e1a8834d0bfe4a8a21ad4bd25624d22212c72f0e521b2a20fc69d0b9d0f766a9845912be2d721e7c23f19e90e467aa866f1ced0d5623684571e090b76234846708a63c2a100cc971d8e068c69140fb841e08343788354805f07b429680b101f500a628685070dce155a00fd0d90379005e00f802f0ea2005c19a954505b9005e4878201002e00a415a8147026e567215ec43d1a8d0096118913a803f005c00f80850052007c0128017057a24621c3c07317710e0e34c869087031a84119437f8a5241021bac0d708710b761bf906907a10af61bf8c1684671d14366421d83b20dca0adc0df21d90566350831481031cf42b7406d9aaa34d42309072805f08741c18381086a430c15e802f00da07c4ad987410102127c014801706fe05640a18f2f0466224441f87890faa21e436186bf1aa6137c8d588f5148e08fcab14159886a05648c78293005e01b4ad9849f05ba056c040849f0b3e00a400b837f0706051c1578ea7174d056e21a818b02b2463c374815b279625ac2a592b285bb07c43a0869502a64fa215ec21d2b6601b43a0802f0102127c1bf912100d654841e7421d805e0cb4ad942038ab60872036c081126100be01788cf02b2080c012859b224a01b413142338466144429489008467240c28e89bc840708cc101802f087a237a119c59f005216342cd8595002e0dfc1c182328407167c014858d0b36165400b837f0706080c119c8db028646ac465801f0b2a0e0c03682312722231a101c47f0102137c24f83831e9902060ac815b0052007c012801701021db446a408186fe0e0c10181590e9208cc04084d3214908ce0ac815b21e2248a040c37f0706080c8d5815902b656cc24f80810a8a15242b1896b115e475c47d855b06d2054c19284af043b04cc327408182b2056c040876d130d020600f8017010208cc0ac815b005e00a410e95a112f622bc15e807502860b7461981331765087600f8017010208cc0ac821d2b6600a41ba82bd02860b740998387137e22e428e807517650e1e1bf85db1e56116c69b4375805e56cc4c08375115908ce0ac876d04650dd603a856085bb00a400b8143175d0af637487490a921c32119c159216e08ca101c1590eda42dc101823382b623ec014801f004a005c46a8143026650f2101c15b1f16158a0acc20302b2242401480172b4a23aa0acc159040627240ad88c51349080e01783dd046614d41c882030ac60f741198535118a2402119c20307ba56cc34183868407080cad986830e720af42af815b06fe0e0c36c94c905ba08cc5c18885084a212c3498695101e56cc341851b1ec656cc34183dd0052005c1c1837487bb080cad986830e72056415e855f005e0dfc1c0838312fe23a48c290c3137a53247928885095a109479d439187020e0c861959f11ed0e1e2b18029002e0e0c7b183759e023d542a3846302865452119c37f1e49080ead986830e72056415e855f093e0dfc1c08375040623a48c2897111c60c949dc88751e763c9421284ac840756cc3418375003e1654036823320760b742f4802f0052005c1bf83831e023c947aa90211c32118c10185c31aa2051c17082b5253e39da1bac37506fe0e0c8d584aa86eb0dfc1c191ab2b661a0c0ac802f070225fc4da90c326fe26f20acc1590ad20dfc1c191ab116d056624f95b302b2149c20f883f10f2244c34a8323277105660ac95b3093e0e0c1c0802f130a430c4e08511083e20fc43c8b5706fe0c8c4bc91ab26fe26ea0acd5b30e8215a415e855f005e127c1bf838107061a0c34486870cfe259c4c2914121862704288841f107e210c412838707ba05644bc83690d2226ec1ba846109d63b7c212884e86eb)) (q (ReplayFast.packedGroup 6 0xa1a46fc8c91f7d236e464905c9133232444c464f9192193a46cc8c91f71235e4648fb291ab23247da473591921cd20f2c8c903c9233e46494cf25f9233646488330755228654088a091971d3c26a94f891932dc446588c916f1232e5c3846116e1232692e8b8708f22d8a463c22127e523160d0948a9183010c08388bda05a033a45dcfdb0072478245cc0df0fc103ee51480fb157522de0108264916b003c80448b3a12608c2458d26d07e922be17082ff066d14565538aa90a2a2aba456c0110042051a455c5270a222bf2454c6930e7e2622453c8a7168e146c5a748a78a4e14445a448a382aa4e6a450c89f14f2145453a489f8a2e14bc5a4489d8b32162c3154897801e485a449c4c11751224622786e30e19223e29d90ba890b1cf487a4313a1d620b441d9392843b0cbc242940106261c9410e488b8ea20874a9948858cc6540a440c61b0c42165a43dc335293121de021915290eb4c2c8b8484ba4ae0aca422c3ad182d210e3ab90d0906f42fc51384b115e120ce03292cc905742dc26f481d8e7e09d2409c74b2111203e078802a8fff030c97447eba6163ebc81847e183e642721cac7ff07291f6e373870a8f7f473480390c28f3b14ac6c5478183de01d43c094608f2f1714a5345638ac60e0a00bc01729c91bae00b86ea8323005c0c84791802e54ba0a8c01702a11e3e00b912c8edb005ca614763802e531a3b0c01721d11cc600b943a8e47005c9644643802e190a38cc01722b51b8600b91c88daf005c8d346bf802e455a33fc0171f81193e00b902e8c7f005c80b4631802e402a2d1c0171f39168600b86308057005c0154597802e168a013c4c3260500560138015028d165620184091c0116361f3819c8acb14e4422456184723d92275c1110cd61e82017c02f083913a628494a889731a7c26b925284e3130c13844698e76442a1bfc1ed06fd0d562348354895f03a4ac0445783e2346a1efc73f09710f1e0f88ff8852f0ff41ef415782ae0a5a135c1f104d50cfe33a88d685ef16e4a4a42f582ba54c2077c01704d2163407742e78c7e0f1a14ac4c726f909ce0f6907c84e307a49db426f89761e3a0a7c207029d09b60f4883684d714949fc425386ba4c820bcc32d02f1081631c933883ab08143df4141864a41e207dc32b263500be210854107e9008e17b802f01f6008c2a581410c061c420a0c02f028203ec011854b239e031c0ea818d125643c449787430b1a18ec32d886b0fda083c10680fb1bf22454370802f0a96106c1ec851121c9008e48f859d0b1e075432a862b041e083407d8df9122a0824011820b04a60cec6f38e751b0a55646458fd9046e2fa2129c91f0b3a163c0ea86550c5608347258253190e102471b4253841a08246be820b1bc6008c7ec823717c50756499828f028106760748fa28283228c01780fb04e21d1c0fb8ffd221206741298141127224ac2ad81830b1a03741b5801d002a01fc0ea88c08283163406e831906d6083c1058939125624442ad81831cda249c0a088c084a700bc0ce801d002a19fca78807f12221634107820b04422434460829500e62f4a0eac1ef0f220cec1294141897a05540f7807322c503e6267930d064a115c41f402f91da00bc07d80f921e2519400b80fb21e2247c2d0858f0b3a165c147862b028252cc2b240f9914603dc07c8594833b083c10680fb1bf224520a0c749221903e607d820f041a37e419f802f20760c640f5858d01ba03dc107820d01f637e41b5801d04160054a92867f00fe05044b48983119a1a54110807302a60bf45ad87d90efe07540ce80f8828303dc00e8015005e01fc33f952503d61634107820b02fa05044ba88e7044201cc129833b17a505060179525122203dc00e801500fe050419d864f04a71634105820d044201cc5e841418b42163c2ce8597274e163406e836b041e2da43c8402f805e24bc0a0855911da07b4107820d01f637e448a817d0b1a0dac104833f06760cf433f88c112721d04267825306320cbc488869508ae1e44137884c84a703ec107820909d60b9a0a0c92f0ab223b40f6820f041a03ec6fc891502fa00bc2c6836b0412082c0a08d6b1b0209b4135825312661d0c17a89110e6212bc49c42538412007400a828f114613a44604141925e23b40f6814104a6082c6fa42538b1a1584107820b1cda249c14789330e861cc44608939046a08dc11c8892828324bc47681ed041e083407d8df9122a00bc2c6825304e205042c682730ac308844884273841e082c73689270e62230449c8235046e08e43a088928283005401180cb114623b410780fb0dea009c1058de518ea02c448f86231bfa16cc7f182b5058a0502138d4eb0b1900be07d858d04e20a3c476892f1146037439185610f8e09cc38c8633005e189c48f4561851e228c391858d01ba23b40f6877f01fd09c6107820d01f637e42c68269052224cc0fd863b20ae09c419f856084e30c642c6867f065e230449c89110442054c34a827085ef082410587ea81f7163410780270416083400a80fb0d7e24fc110873b05ee3cf41a788ed0dae1d84327890d06ba04c40a0c14119dd0bde07d893f0e76163435f8221041e082c48a86db0ec20bdc48682951bc91d862c682210c760dac105867f127223042ee8695148e2d9444746bf8ec21afc48847619222163407d863b06d6) (ReplayFast.packedGroup 6 0x3c03189870e213e5603190089f2702f4061802a983b063460e4f8d84422a6a7c5c16302a12bc6474826495a32ae41108a9489672b442598af1144d12fe25f8a27098e2b527a6c7410d124f144494f47a6160f427a1c6e70e692bc625984bb15e13d0655a81729e7f4f9c5294f31945a14ac50f4f2f9bd2265a495c1e912553cb609e813f00553cae37c8c30983b07840c58c1c9e4f07d4063810c9e4b15a426e44b395a212cc2668a22992f3b2c64b84091d693ade23c84651d6d3c86515813314c53c7e473844e95a3287456a84b715a13c163498ade9dd70114a744edfa3d2084a76cc22105fa1f5c4364ea7a5aa3a9a76bce6d261646aa1d6c79707593a9e98591c3074d3a96332901325a521d643a8e6c8a37146c57b4e97997609145cb4e9583fa043273fc0230382070c022878e9cfb06442834e71868e43fa737d10109bd39660ee80a70b45391e051897a9c631e3c4844e25869204841594de98c3e186433189a68ebf0bbc70e82b28bc716ac3af85e29bcf43648138bbe9bbf235c0a1497b91c625ea6dbc99909bd369601f8c4c8d4f1a9c2e74b578d4e2d5a6c6cde91b1a08e474b4d8b847a090c6b64d81846a38a26bccdb718d1359632383929ab31544a544d558e8e52043324d539006538a6a2c727249134ee00780191f9a0862698ceb51a46347623c8ecc9a37235c9d547cda4fe1f3245ac217100e161c45a4d11a56a479a670c3f509fa1082669c4cf24f10cc619889809207097c4db89029993161c9044cc58a9e1f6c2ab434b82ca1aac1a581e4998339b481891709967373c1238bc6995f168c474434b86960782652c8ed05dd322e33b82e892fb1a7c0b342d392fa0b4c643c2d11aa131fe2fa8fa298eb054c8f68a4698bf108429c926a98bb1a9418b4c57892e1cd2629c0a104c9310639f86c2986f11ac6b24c3582d6353a619c76d0d95309668c8ea508f23a3a610c90f0c51054605e8150983b243c3794bd38682464a5e8c4950799167647c80d28b1f16742c78628936f00644db4bbf90660eba5ddc8f720a92ece1f48fa2924b1d4449243ad90660eb25d7c06304552e9e352873497230cc436649838186260a5c6c6a1066208ca4c5c807042e003c4c54b878952505a5c1c8db04612de639a88db0d4a08c25b8c3070e692d9623c8ce696c711d40364b5d80da11e483946ed8be61bb42cb46a38d461a9c2cb494d9a2225349cf8dd296b71394a6b84dc96af0e7c2e74b4980964bba223c44709bd0c4e29583128f4316fc3d04b4789ea49aa592c46308f2331257ec8f71503239c82a4a7598a2317c2308c569497508c6a249cf98a231741fd8c52939b465c93549cb939611d423b8e9893973a5423c8eac939311cc68e49c388f211dc786446b88de11c42358f1693831e5c1d546a58d521a942cb49bf8bfa1cd24dec4c9277126ee2c492be936f00840b349b5899204dc0ba49b3a38a137a4d8c8ed1f2926be24a8166935b1b1c364873493574a8c2c48ff0935300049e749a1882a06744d049a78eda1b324d2d367191d268e7d189a1a062305a4cfc13d0dc12676386872b0b9e18c24cdc90f121618ba4ccc3d109260f5a4cbc9850e5608ca4c8c09908a6097a065c0970195263e2dd927a9317161c11848f38b9623ca4c4c8ed061a243c2cb4987812e4e8a014c48f0052153a4c2c7450e15260e118878f0b4607924c0c72b0e4a1b324bfc1b9036607924bec2d319bd25ee0b381e492f33e5c1e8496192c23b324bbcfbd201223a49ff497591f2033a4b9c1190055120e084810303c9120641f883b104a20b424084830e36072c27849718dd6255a4b7ca19142a287451090fb144525b62d084a692d7028c0f24509832214224b4c01b08a1259e375850492cb04740b342d3859e0b4c6e244a18b4212824b1c5e51091052e34a814a8fa336f47ae82c71ce11dc605a87d10ee1258616d8d2292bf0b6c76b495d91da0aba4acc50312af17f41fa45018a02078230ac5eb0c2925567a68e711c8e3b144ca8f3292a71bac28549518696099a4a7c6e7033122ee04788ba817f1b840158451017e0fae0c883eb014d253668882db058a39f215cc94d059e0ae4686494d9a320b1472c41938326063c015494b81460fca381c7031e412526a3590d482970884191814a928f1b840864945a4ae50e24a1c1f100f20f2210ec29f043924fe83785f7083915ee3a4853b0af524e6077828880c7018c02f81e4926b077c80c8f8f0c9210da499c05900f6015c46f493182160792497c34503c901b6036892f1ab211cc698492f88b6117469d492d8dd21c32495c4c91f8924a6267874126763eecab1492781420792492c6a126d1248e2ee832d0d81247e36d835b213d246606f8639224d245e0fb8e1c922b2b5c566860b15b51b4e34f84d70da523263558165262a049401586e103260792419c8c91065244e464915290ef232443b479791921e5a442c8c911090ab646482ac92232324ab8490f919255da486c8c92935242e4649582921323244d1490591924562481c8c9280524064649552832b23240ca48ff91924c5a47ec8c928cd23ee4648f9291f32324a0648f79192533a47ac8c9216523c646494da91df232496546d591921b52476c8c9223123ae4648fac91d323248cd48e79192469235fc8c90d7d2396464915491c7232483342879192))) (q (q (ReplayFast.packedGroup 6 0x37b2749c11d055d324e9d78e9c98c7105c0684c05878a30125fac755202501a61d08068971f2e3c649824518c508ee368925d147208ec1eb8bf525663a4c61d91730516494a749c5df14952fd65fa8ea91d260f0c52552b394520cb45824a398da228e4147828d07ae45cc5fa823b24a74c2c0878a1d065a2b6251cc6c51472494a958cadd21534c348548f5a9d332b9c1968a1e9c3f14040f24d1b9a36345c2388e98864744b45158323143137b699683a725aa172418a4bd9a48a4ef4144423b9bda08ec70f8bd891a31944468423b847a08ec61d4e1f848e08ec70f48d181e60a2212fc277253e087413088d104bd128e2518a4ca543415c0eb904ea53f09dc96f528b8e6a1e5c356527f803206640315279801e53da936d19705213e862fb875106e642cc7d089008b5716ac2d88eae9a3711b42378d1e822b4eac94d8117022a120c8b040898092346c044526b83ea0432932c11d0565498e04c80d2818b01cc0f78736809f03140274d1b8212040c68d4f359e6a424292ec6d10d894926146930aa44b3a845f982451b1d485e16b8e8491ab040c46a520da4fa0ada904c5c10f45480e04c91ed84f6501a586ca1700e6279251cc69f106d0c6e586831b064e28e2521d2f714860ca45184cb3996609041218c3aa3d318ec87b51e7a5ee28ac1948a16a3c30c9c18d8a18a3bf039c9c74b0d961a0c8451851d7823a0ac251dd2f7065228ea767cecf1b2d474ea4985dd23a3489c6e04c6198c2068466a51cf931a238a3e2c7c50f152d8e5b1846aa3933b847d749578842107427d8956a0c716648314c5f98be10722b0c5611c2d470e39e9284a3830b5ca22496192c2366a470c6652026503a200c8e1016702cc2004835a44e20d28dacefb244e36fa8d9d0651c2701140db81b1122521f67af8e13047236fa3d9d5410bba1ecc43e8c409bf737ec6d451a7a44e46966dd84611b89466ea1c82eea2df33cc6a6823919bd391e8b78e470055283e09c8137141d46364018664a30b01f40828904a2df235c08e82eea2bf39a47818eed132a38ea8adcc1d037945666948da2a2af41bc10951558ca2509a8a9d23b1f5d20d67808ee91c6e20d469740b3880e02ca8a6c1dd2a3d45067d790908c9310cca888649258144de0c8850c917b010c45e4a2f945e2ab289ad2eb09bd44b61968321157944a608e802aa24f168425183cb094d449624c848f079944867e183cb23554466147908d0c59117e5ab863080db2d74036847708bd28be1968a2e94972b642ee8ad6939f273c5258403081234b2886c9bf07d9442e26193548a0314047df4121a19e3f4208ec121023a079287ecaad0bc2177458c4b518bba3fe49864b3796a22cda87ac9bf07e528ee18d8a3aa0a336a4a9c8c689ac34c646b090509e871d2c7a149bf8bf226fa876c5dd155543ae1c995108bfb17e42fe89aca1d313d42254401993e100477450a585860b5c6c242879dfa429479b4195832a3ef414350e591e22e0a327c0230c9d43565668ae315ca287c1e38a8e919323241078e6ca17f112c1ee4a2f864628ba859c6a1121d41be020906e8b2b165463b4d61a632358423a8f7ca15b1d144d34ec78e8a1c3265ccec7197206846a550a587fa32ea84fd5232475331e66381a11ab5427635184de9c1f380c63c83fd1c1d426677b845d1e014236000890aa1174c2c1e65085a81e41f6aab8734a0f30d1490682b2927f16442c48599127d41ce26f8fcb0ece46aa611c5ff184609927bccf0f1aba11e47bc4da580763692837c039007a3142834ca2909622bca833c72b0e4a1b2a762cd49196e068476249299f4e2b9c50f8ae312522aca5a3c41d168e108245ccaef11722c022cdc59b08413db622d8f6c9d733ae49138d9ea0c7162c3144dcd9e1a489c6e6505d9df2489c6de47238e4610da1afc7a90fd20d7a59bcb390bba2cda828cf1b08ee3c4a825d04511b541060099062a05f1774503502da8d2489c2354fa795ca17745734d299a520b5415f8d129a5339841628d28907320e47d383e2a0432aa455284b7142d406e16b92269267006449948c585aa2312451c4b71145405e29a9394804f07c4013479180461e427f1c1e91fc53ec62e48fb0938711c44e149b5865626d24a1c4cd128526a614789a8913f14b444f500b809a4a827e9c1ed1fa5401e3a5892c911f1d2444748938e82224a445c3331115220601188809c4b19dc7124ffb8c3e1864011859690130dec404420383d2080a265c4cb25b13fe639f91b28f330d743cc4127831e049a7f1c15529893d6e39f90ac8f270d5c3c9471980461c6236bd3c90dad3cd67d7930a8c7b18f49914d338a622a1a670c0f503c930de80d8f5a96c7119c5b1446b986e11acab54c379e1a3c4423b8d328b37166c20e4b6388da30da4c9c2d323a52636670841c91c33cd465c83fd1df5117e22f8b631e1523462c88019201119e633c93311fa11d869e487608997264c4c688e1099623427edc4a928bd3f3601186e09f8b0a8c1a64fc18e221f6c2a74c23868e0bba45dc40311752e7e3ed8198972b308c5ca83fb173d308e20483fd18451ede34987b696bb41cc5ae908500d93ee62928fb89f7f239c4864fb98a4e14a453c4bf18e7a2fc42b84fb598563bec1e18f5e8d471a8c39a4fb3809a5402664c22d199208aa7d6c64725e13e9605183ee9f3b) (ReplayFast.packedGroup 6 0x6443754673805603b45d9464f8b9219ca20fc41f0c9d42fe0098045217d184e0ed8612802f008c90a80169d4f1c1438386a30f2e48a25acce6d1d4d2a266978d4d07862eb2290cb4f0a422d62541d31b066d29ee03080f4942306940d38c548e6f01cc39b49df9422277c54180c514f529f60f98a7d10e62a22855c71d21554e362ee83b6824346ac0909134a71738647b3823f18614da60fb87909cbb4da46918ecd05923972718c13f1c614dfe22f86a298af23dc62b507d85c2548a2bac57520f945068a083d0a5ff423438392fea6fb4cbc93c537b886610c4078948c92a7416c92d859312a53386031830519c14dc62459090a6d34d64686936785b239da9acc2c10586354298bc1df03b606f2907c09f2481458645681470b46046418b43c5a83245841df83c51811458677e83c1185938a618083031ede07840f24d899b120b5c6e4cc49046e38a26c4c2d717bf091411c8bde9ad3483c6e482c3177a35a411f8d889cf70afc73d43a3874645c2391c02307ce1c8c8b09044901f4c5c39a40ed81da203a9a9cf671e020f0c618534392c249f4852515f823a24021c4c7270711265675c8995244e457a99cc1a119cd4cce2be84dea41f2f546e48d86875b0cfc90783ad09f223f2852d0a528594cc613e8305265f06dc0d881e4a64339b46e38fc2a637137c98cce6d1b8e46aa98bc8db0ca5315e83584f718ae117298ac73f0295412e7de8938928b0bbc4a283dc9ea33bf47a884611ecd3be67ab8f5d08e63be2596cb2d1e9d3dce318870c8cef19dc8cc4f6f83ca0d248eb4f6d8b460c5a781c48b25993a0637395888b6f0bdc2db85ad1e35117e396845e8a3314642b14dafa096402222dc45b1b5d372615f82d717de0914740445b88b637225edc24517b531166228daf048a3c0a6ebc4d909aa0ea222ec8f720b50d567b9845c85bb0b741aa4dc9a99a36d222ecf0708ba3c6a6d7cdd71b9236ba781cf7d1e2611847b74bdb97b6302c22e8c1485bb0b747b684731e053db616e8f6d1e212cb65968b210a222c8a7b8c72725fd3dae7e18a4c88ab495ca1c931486ab3dac1aa8f1708aa3dc298ac34f069a19d499853078bba19627a7cf4f1ec6118477d51a783e221ca84cc18d0a0d3fe62ee8ff89e531ba41564e07981a381c11b8dac9d8346d48d390989c4b4c2c1168baf25e2172c0ee81df0a02129a596c5250a322cb26e3cdc72871372e0e18f2924f9371e92b8fd09b7308b45d78e2511b5361e5e78ddb047e35da22dc47308b6372a5decbcf05862ef26bfcce705b2376a4cacdc71afe36e44ca8d869be73b0411c8df2a60b00ec63453039ba6489c78850a5a14a50ba97fc72b0e5e1a8a4a5c5f512954bf68cb8f9711a14ba64688f970e253c0e22e8f02928b25148f552d5a44e411e2398dc49b77489c2318dba92c3411c4b0526f884a25749285047a382371416c8cde9dcf3e5c1e64b8b9716091c6374d6782ca1aac70f91aa8c7b06d44ba46118c7a18424a7c22d11b61ba4116822b175e236c00c801b129d355e8238c1308162e4a1dbcd672106355c2308d36812302441db8ee7077a3c6a45bc5ff068e22dc4804ca18026008493782188dd71bac2864b2595662b7c561856315c129d653a8b25194232aa907c1df075945860ef834ca25b27d40588a5e9a2b3ee468a8b4e9c8b18c438548cd9066079446680ed0055249e71b8e451c99027604e8926a13b004c97f4fcf91f245827d0c11911f5079e81d81e69ea74dec5664ec389224a2a759c09b11c1347e7a984631a9d32d665a846318a9079ea3c81e721ba347a755c15309091bee9998eb30df63aaa72cd5230a99079e0f3802328a61d3468f947913023e142dd92870026269c7d082ea9a3f079c68bd45329f9322e52a835b15812ec675a8ec307f63b2a51ccc8b2409272e2048c0e93932ec423c8c3e92cb272c68b89c91a3d247604f83f283cf079c2728a388c7b3f3c1c541e7a8f60f5c31e891d03ce51e42dd83f707a2198c33092b921363e1494380111292396430c8ffb12ca0e6c1f884009cb30fdc31783f70bea155c200491d923a079c86e947898ff078c72c491da8f6079ca3c85bb0cc2198c943894907a24b541b981d903b6427414780231102165c63f891ca13b172418a83229a2350949204a45813e07924b2c3d70cc6198401189650c3e1c1484e4965a48e155a4a4c8ed05d518f631e8a3a92434bdc51983291489247650f8ae315ce2b744f680730e824a1231ed32d09bd142e4b2892e83cf3514907828d0eaa0dcc95c81e703ae076418a94791a22142c51d947a8a175244809866525aa0ad40e3850b07b251ec89689488a170d4c802841d0aae142c147865514ae2b8c48e8ae712422ba456189ed113e18f2688c7550cca190495c828d07a252441eb949f04c234ec688841d2ada46347d9855725bf122c03652d98e56173a907c7550476137c996828f051a0dcc95c81d7022a524433293c706a651e47f882152a0a162c90782ea93a307cc0f689d09293289c5168a15144225245054a3b947628ba4b8c9710d454b56254823a819b23e406652cd91ee1122902c2e9240a0bc2965c6eb0aa128d655684c1099228d293fc01b24fd4b262ef8b04a56b27b40398a1ea56727b450f8ae715ca031456e423ba05208ea92ec7c7222d494e46d8f949d53126c5404deda062)) (q (ReplayFast.packedGroup 6 0x3e455d49a594be51cc53049119222277c4e887410ae620fc7fc878913c20c4450949998a2e2ada497c9d3144228a45358a2686230cb41884927a94a137a488ca8514fa278a3e0d1af279d175e1598939235e418a1c3c5d72136175c2dd81f709be06541fb9287043249640e189171e8a0044016854b0a824a248318629089e0f442f2849118420dbc0cd829104d2095e1c389a5124e02348f2904d04ad0e1e515838713f1175e0fb84df024206540118911082e0324060958b0b4200ac1d087c107a20cbc1d081f72b1624cc43b836f05de45b40c689012872175a3e0c2f10f820a42488c12109be244419781f7032a008c49794ab0d0e070c60c8f910836562c76081c1211e17d41d08d112af124be0ca80230a96418c8a989990ec60a42488c121032a008c17882910ec652dc0fb89990d0e3e4420d891129511f06011876311bd04860ca90dd02420cdc3e08757238a07fc86885390a8a05141489063209624bc534cb51155924be92882ff1bed1f0626f892f0f8242747c19039032a105c96f83d0925f06543e0841502420cdc01180c9018207dc2d184df0d5624bc0d7916111be4c6c13e8ce0925f137c0648417037e062c3c794c107422a0c02d892e8f8342243e090dd0c06051426f84a924fa0a44a5b8a68a1131f04254819508224374301908924fb05144b047c182420cdc254819503ee137c0b286ab0f82070c60c8687115a235c847944d2951423e83590630e9622423e0c6ab02ca43740ca84110a96150483187c1115a41ac709932f289a46ac03080f5145f09f489d47c183ee43743018917262e3d1415890cd24a24532090d0dd032a40ec8478417082a1f0484e8f831326137c0368c250916048451747c1832a423c20b903b21ba008c06480c10522137c3e085a12522237c13e9478a11f423c81d84df24fa12a486e81451326180c14894b7229949f60e18c19222a07dc88492b9115a4a2446b949d20c60a443948289028e0ac40078fcb046145568d790070e9623ea847c4a9032a104481d90dd0c060b34844c2911f5e4532760c78f03813446a878436997342747c1412189be04847e54a6d94c62bbc58089f9160a29ae0f5887294d308045358a6d14d227444394c4587320f42497c1c3019206fc3c783a107a11f060e191090192565c0fb92b920c606fc3938187031a1e3c227944a8403080465c41218242137a117c119045d116e6c792271d1d08be9808677055506564979393125e065444e862d0e9608bc85b84d3238a549493c90650e0a0a441e89155251508be497819509be1f0483283d108b608ba5edd007251108be44e87c120ca0f448ee80d1250e0ad41d8822f08023b02117c7c120ca0f44248862d250e242c117913a8f8318b43a5889d004607dc09f9089052241ac3b18999235e0e243e08f910382129c1d0878e8f8307dc903862d25de1f024ccce1313324cba22dd29b1a210d5622d8c4517b60d524c4c5f727b643fa497c195240e2274316892f0e925374a929029238a134c14884490d5a243c485862b04fe16ec6fb492f925e2624611d25907ad26264978989032a227431682ef211e0f5c1e6874b065e0d045e9836d04f609e4611928922264a2c1a2849d893a07926e5c6c52a9d24be4c48195240e22743168023125e16ec92c93bd0c620f443a5832f1b961c32497c19505de2624903889d0c5a423c3a5832f092b0a441b6827b04f2444c8af86ad092a24ba847c62d113a06541778989065e491482082b3211e4dec8035245a6560f428a9cf450ebd444e45b8734a1ef454c4684dcb8e0e1c14761890a9313065417882eb0b763e140099245277a481c31680230e964a8482b890103b626241484a4593a243da0caca45032a0512596c3b71bf609145dc4a45913a18b452294dd165a2ab46e59028a09750e4224844f1cda09f44734dcb89a611245a8d38d15552cb686e8960948b180c86e8961146a2ab48f38a1715522d44555498993122f624e8c1f113a1252e4a58a4521691f0690c910912ea412c14841958f8206542a4c0492432051a0cac7c124322274316829122121d2c19b9089089e2cb40ca854900d906560369109066e1d2c0fb81b30e0a0f7426f8e6d0d560652596c74b22120ac4180938f0dd2401c8c5897e8f8318b485b862d0e9607dc7fe87c12226227493e8dcb20d64294596527d8c5a442419b874b05222274382933124fa39b426f9392a4fb49f49c7830123164cba28cca9d154a2a8455385191535485e1cc87128f831f0419b9216a29b285c5558aa9234e2a8a3e0d14d262e070c44e862d242e07dc48b81bd23ae0a440c492890f820c1c9cfc27f1215485e884862c99d752dc26f42cda42e33ac16682d11b354e567a39478a7270f341eb805d20e9481618a9204a72351046f994428a5b14b4acd521799d6485c6c74df38d721aec7b346ed8dda0d4a643c2cf190d357e08e82aa92bf257c6af93a119c514de2ee90bc8a4314dc2904d699ad22f526cccdf31b31407e80f909105114e3e181890ea6f746649f2495f9a4a257c6cf532b9f2e44ea98dcfaf26164dea92dd25b006e00f4634525b99be00e462a4a119ebe30ac1228dbe840328441004953a4b606344a94283850608aa69ec4791a7916de009932a85ef16dc17b8db50b5236c270fc48f091a387a90ac1f71cfd2ece07684368323) (q (ReplayFast.packedGroup 6 0x4e24554455384364964177832f08a21d54814834120820db4330828d2326240447683cd24ae017403f80430ebe154c353c3cd11020e6c6ac4553a16a154c353445184364104228914b04361984331904124b21c8c45984d3125f2eec6fb48b38e46086c228828d0682464c1e58a828e47086c2288337051a0d048c986610cc60db41e5925900d60c64870830705fe016c7f385932416236c8ad92510e4603d46b38aad155e27945528a1714a24e1439c81eb04b51c8e2c985870e465642228c21b06820db4820832f08a241d402288e5227e24cc08b8143031a52a48e290190d4f1004275ca1f15c62ba4559847d15cd114610d828d065e0ad41a091930cc2198c1b6904124b20ec465282ef109611444408fd9216a454c2aa91c5080213ac8da44518cc241043319259194a0a348ec83cb0d4e11446fb421b84360f44146930b0d47437489d439fa13a4eaa10dc9111166188430d83d1065e3e5c1eb80231f0a426c16f821b001e0044497839f0d4639bc24583ce873f1d541eb83d10836471426f839f073225c2351c02307a20f5c310800f125e004c30d8f970eaa2564269839f25961a8a4accbbb079f2ee41e783b692a708849a6492f8c86122c401491187a20cbc99548b3865e0f441eb875524221984450862f0b764caa450c5f31d86243a407c37706f23b7228fc90f101d13ae27588a114ee2a1c28f8a7e91534e441668aac913f08f46e04737a44a1cdc616824317891cde12382411b811a8620886eb0aa1175e1e8930b03cd0b166938da1058a397a2aed20d132514866f9943e8a0312a45b14017a3ea005a275c89f0a41045e08b951a89d3028483c40f181e2453a141c05f050512ae0518958841f083c4b944a383ea260a24ac3b1134500a60ee802888b30ec44d043958aba22a21a5c37907290ace3508b9084b712f499a41a7859213aa0c3c4c11e9904960118f2e81f324bc1b682b301f2061c09294c127260f5c8b69038824b0acc0c381a7125e0db407c8995024a41941eb41a79f0a263c0088bda824b0acc497836d030e0a4413d85f7212a0494197836f032a0bbc65288b72226457c386825b068a52740f286ad1d5252dc274418781f2061c4888291069623440c38125056a24bc18c819501f240a415983f70762180c22c81292506419436281a688b3116492c80f907ad11664978125065e03e44a2434b925e0494197836f01f23e5c84988b307a62e0ca4e9259208241d422c4187925e0494197836d032a03e4814829105660fdc01194ab2b1656347c28187018200ac84985d727260bba0c3d58b01de3e141d881c31f221a1c0e08ec105c2423c84988d1127212acabc872f09461252092c92f06da0dbc07c902905220cdc28085f7212a09dc13d8125149a061a092c125069623ec7364187830e051415980f9032a0fdc1d890dd0e6d14060c38145125e0db41b7819501f240a414882b307ee0ec42804911a0720f5a280c33721ba14049908a4d0e6f257c8164501866e437417f827d060e0c1413f925103ca2ab42808b50830f24bc19b836d0566065401181870bee425439b80c9018232bca604187925e0cdc0ca80f920520a441598023030e4c845268ef8830f0db41b7827d060e0c1413f81e5030e254c8318c1c834f4c0c75c8dcd1222381c80d81a718d9265688a81c103124a224a9c62522aa1c3481f86308a472c0c57b852314bd24be07c823b24b20acc49782f120ee011403f80591266419488492b9222a418c3939204925f03e411d925912a64e4455642b381f2308c07c9393125e03e44ca832f06da0dbc0ca841105223ebc134902900460bbc4d282b30c3a18941e68ea704f6372a159c2911f5e5274831855107ae0f3491483412082212c1598835092e430a4d2c4170a96418c8a94995847646cc178492f832a10441488faf01f240a4301892f272625824a9c23b2522264a497ca35229920d68f691128f83194412b86728e6f070c88a88ad251112563e889948243254c2c5905a81f3065407c913901f2134c0ca8121056a0fdc1d8949d20c60a44a92875720764714356826921a2104429c8c21089216ec39b906505de125441a8dfa8e6f54949224257873a2eca07cc0f90b76095c3e089a5032a008c497874b0712401c3868f430c62426c39b8290925f095c07c85bb032a18a42fa909b08350e1e37783b7047a33d212bc195134a03e492c85bb070e12a4301802304ae18743a5870509be1a8c3198291250e09fc4ef892f026635345d6823f19e5277e52f8a4514c1095e0ca8417134a03e492c85bb070e12a41fb8603131e527431485e51f0a0a44943800f005a09a41e883af0922122c610836f184a29b412b832d125d26960ca838701f226942dd8417082a54143e08d92934b03e42dd81950046269420d85f50c521d2c3868631073649b24d2c1950822431a4cec74b133926668f4887315211cde20d94a91dc2004401083411272116e2e683d081f30654090829119d60e1c15a84a907ee0ec43018a6d134a46d44f0892f065a07a422d832f06de277c38686e701f227d457f873715d503e60f480f91331278652f89d91416298452c89d10e6d269630184a914da0a4415a83f70762008c28789a5125e0cb40f4845b065e0dbc4ef861d0c4a1c1426f86a30266491413f906522dd277e1d882b5293a491482f91d315fe) (ReplayFast.packedGroup 6 0x35ce60c81449ab30e247a14d41899e07c484b81729a53476c7e18337291e051a693c1bb02292d668ed8337255213845ac91aa9a4b22bc690c1fb120934461d8808500ba1c0a67dc335028d2dc60fd84911bcd22be022828b115e4c2c026913a915f01140249449008a01240fd902719f60114145804d001e2dc46888d21065e45c41478959275e51f476a8dcf021e22bc73d8a9e9a4308ac262947c9a232dc467d8045051601340078333094a08aca3e902909652dc6022828b009a003c5b883331a412dc65b88cfb09c12dc667d836f00920a2c009828f1a22349419791ab028a441c5b84d25808a0a2c026800f1a4308ac89d4d11808a0a2c026800f09ca0cd419986c70456129c0e28d6912d933ee02283d092db0a3c4b64cf59f1a2a2a679c28f15ce2b9450f92b115c533be2f5825899db41bc6d2496d942e2a7c5458aab078e2aa23b2c69f12d91836806911a8b0b16bc3e587650f92215c2c2886f0c1a33ae2e8868c999f021c11d4ccb8a7a46fa663c683278a4d9265ec06d22f132be16492e2995309dc12f91429837124c03243c180ae03d21d9c3c10766306a64cc3070459322e3a485450c4a3dca45dd279117506a60f580b1035131b603188f298771394a3e44e989d23ec488945fb860e17ea2f7c4e51875169e2d38f1d1de634e47358e4106f617bc19d81a696b34c2c5ac4bef8e822fba62cc28f21e235cca4e88ba984f031c08a45ff8bfe098a0e0c1f5038204f409f8b509847308c62c8cc69847349464c81a31da52fbe3a18b0497db1c7c97d4bdb8e8a071c794898497a7137c1d084e4979b031c00f4bbda93a49ec3764b9587422e5200fc1f5003d17162e28cba91770eac26983ae8b8b370445d8f6481ab171406a406580ca059a4f0c30113c12e9e736816513c327840f248b1953e285c55284bb11612e7e2998a60972b1684a0e4b9189be50a42724969891e2a02356c1a1195119c64b483ae892f125c2e486710d591d7e0e3875e96e341ac9f0890c96c7463c72c4b519f9a4cba1f5c55107d6155a57bc7490e152b16a418da888a32e5422845039d9237d411f8bfa83c32ffc62041278546049a051c0a30a0607824a8c0a103c217fc4a848bb91763cda55bc5db0d812a4667c8e1b08c63822543d1c925f92a169758fca95074e149768aae94db29b4294852714c929fe7438e8d08c23a0a53ec20b00ce00aa536cb030a6a297a535cea3149730bc1238f648ddb008c3764a4581460fc2281c50307e528d657f85db1601284eab68b9e93c709fc5b849e181420d1492791d68577047415d49df85923b6a2fdc5fb0e69169e2d38f1b0b5e3c622d3c5a70b523c724e8cd3905b23c724d2cbbd057e0b5c5f7414b8bba052a4d1c41d200a2a824d0cd4d011a23124cecc8b15b50aee74993e112b90ae615c82ba930716442cc86ad137d25d64ac956492e72b9c56f8ae5151e4c545594971846a38224acca4b0bc24b2227fcd292abe4562205c4fd1f49101e2038ca7199e1014665440788163c642038f7a8817102c2048f128247048c27f48b195462a9454d90fb151513fe05184ff116116b62d685a90b4e3772163cbed179a0b1c62544e983ca04742744523a35a148a459cfeb0606548a43acebf1cb60b246904803a996274453b475f8e164b64722474794be2c0c1ad8ac48e4732f46a781a11d951b5611f8e0c8d4f33ec2048c4e8d4700ec5c4463d880a0fec6a044519826301c2018b92830b2bfc5828a29157606143a09354886303440dc8974883f33bc1648de4867f0b0c16c8cec84370344024863c80db086c19f87450aa6086c22884312522410419f874500da10945dd83dc80db086c228833308624a44820833f21ba0f2c363841f052201b4740905508963b1c29f889c80db37dc9cf806c883f187c146866123b2107a19fc21b0ea20cfc2a9c4d729f10cfe10d84510ea20ccc21892912082437419f84251dce24ba19fc75106664a4482090dd0d8e154c330833f177601b22a9d29120824374831949d20aa417c6fb433f851a22148ec833f1bed11461e8821b06663e5c3518431866a086e07c86610aa6114410d861f0c321d1c01184310d4e0e341e5939300d6437430f86190046410419b828d20521a94391890b22a91a9e19b899d0e0a2e9a218c55308a2086c311861f00b623cc44286d512161b9c46e8fe70682410419b921506da0a3485a8199086233822a9c21b0046154c33086190c3e3dc43a3888507a223749bf45538cc2008c10d845107ae187c30c8747066e0db4352890b26651146228832f1dce086c30f86190e8e008c2a9866126fd154e228939307ae4964177832f079a017410d87471006193c36a90411201114610d861f0c321d1c011866108a249641979041051a47649bf84df29ba42dc48690651bed11461e886610436188c30f86190e8e008c146930b26fe114441580d088a3086c3a386610c32187c146836d0c46008c1e8930b26fe44ec1e8930b065e12a47c282df001e004c9ed816709be53748e2894b1e06143c59282872716383c11f8c2708c2302210dc21b08a20f3402e8553008601fa2a9c21b051a2f4c1b6845120520f3402e838d0cc2198c9c9855324b201ac1a09041066e01fc3918303060222143af88ed22b63f1c353475fa4220ac492b8f6f2816367485f4723a4a221d45568a17154a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x296c2588427149e0b9c18c828f14c2072419a833326da294c0ba87c51fed0b9e18c84a513b24f0452a814114b612c42138a4f02b60b9c52c9511071a1a5c4928a52894b129418c8427149e07bc0a08a5b096201cc86f87850fa6249479f44a5894a136436844a5884e293c06e81ef0282296c258815514aa01d425290ef2301131e36686650d361a7444044a58e9e056c4c088f108f70c845294427884e0a34530847b14c605049388a5a88f70a34530828b13b201cc81484d914aa021c214c5df1859109e14589d887bf0ccca9a41418282232c53142f789a60e64a5d8613086d05060a094ef14a909ae6188479175905be3138a5682830ec40b7826b13b201d40f781ff05ee29841468a4f01ba03fc3bd87890282294c4da8a51010e0cbc1c7c32d17e50bde4ec80750e3e13441d885db114a18ec31c8a53149e29640798087065a1ecc5fb821f065e2e9c468426b851e298431d82618516293a0b7c16f13b20a3c530946110ca1e243d88879051e298439f85db29b2294c2688079065a5504127892302ea087c130416f80ea07bc0b78a53114a0504530878b051a1df412dcf99149d05be3ab81ff03de01d40ad816f043e4cb473694a511da294471480d701fe1dec3c489b482df01d41d886af02de0374527828d14c22564a30832d0f6a09320b7c1ef00ea1e0407f8a610ef20a3480a826a82b718cc0b78a5502b6298c12d8a61051e191432389d914b2293c505807503de3fbc3bd87790f12209480a8141269621a45298a5b043e4cb418c9451294a4db212dc25b02b6298c319816f14aa518443288790bb61cfc50594d914a613443d8878900f20cb4127954107be05d410f8a5b04c30b6ca528a5084b7056c531863302de2954a30886510f2282c2688922839f037c7f7838f0ef1056e394872f0d9a0cd4505815b14c205bc52a936d028a177c6a6415b82b6297c0b78a550c660a3c322864713b2296452780df141601d40f78fef0ef22034469842914b60e3426a84a503b251b20adc56902b6282a0b7c7290c66282c0ad816f14b2157c130825b14c21cfc264842714ca1a0c23d89d9237a134c17b8a5b0a1e073c52e853914ae182c32d886510f2248a0e7c6930db210f48db8823104a20bc42681cf214511ee505815b02de2964130825b018a2982213ca0b02b611ec4ec842714ae151417b447b84c2282c0ad8729237a0004269888f05ee29449b68a5b14ba143ca0f44279416056c0b78a5904b62984130842710d63d6a213ca0b02b618cc0b78a5904c207fc06f872d1052205421383d907b6297429d857b0a0a134c21d91b714b5096e505815b04c2132417b847b0a762994341825b14b6134c7ae425b8d061ce414789d903de0cb4039825a88f7282c0ad816f14b211ec52b82610992191c5278a5d16860f6c88e8f331022134c412953f14b511ee505815b05ee14e452e85451416056c1308647149e0dac0b78a590abe18cc53287390db207fc2bf8a5b0d2610f48fd42f7941647140ad426194c6282c9af815a82df0acc0b7415b94be09840ad8a6284c3297c23d89d904c20bda23dc1f10c660a3c0ad8a6114c6133c2ee93b088671d0c85c8f5a82df296c322816f14be29842198693096a282c986883f10f217741968c408867298c0ad8a0a82df1ca4505864514c2296c319954d14c61cfc34984bd24e2276485d80e90bba0cb4a5e8537086a21fc1c68829086646dc0b7843d14ae2974305853b14c90ace1cc82b285ef282c0f78a590ca2293c3228a610e7e4414986426183e609847f78073141509ae4348a4e84c31df4420930d1415056e2b484c302b6295417b89d904d601d4530864504c229648e18a6482b7130c2b4847b14c20a3c322826113b22964532873d02b511ee3a184c304d6276421284d714b6551c18c88a3066a4db217bc28f14c21d0c3198a5508ae177c930426b83e21d0c8dd88410efa01cc8828fef149e194452c426194be130c0f8828f0c8a276452c80df00e603fc3be88410ada09ac287870914ad05be1308a6307ce29742158a0b0566296c21e91b710464714417850f0a8a05bc53242b38e521cbc269932684c30984aa68a5484c347143228a610a8a299439d83e714ba1b642878a0b098e156c2158651149e0dac394863304c21c0c41887ed09aa206c4278a5b0d3210f4529847b05662942130c5450e06299426a8a5b02df0f641f38a5d0db213b2089c9d90a561cf40f985711082219c305883f0f121e7438e8bf1260e298c4928a0b14a601cc190815302de11c49aa4055915e07ec6b98904801b0a3c86a400586de008c4578d930c7e041c5ca8335000a06c43c78189031a471438c805d09ca4e5c250872f12190016145863f172a0cbc8ec82e1056a041c45780231b261b8423f8fa9033607ec07b86bf03ca022c98883b119f6123c82982f718ca31ac6cb948b1b06369c6da8dab1b6235b4103866b02260de42df80551fd220043fe87cf001a212494980050bca0ce41308d7a98d7522c8d24c6598e6319463d8461198608e46354cfb8c7e0a2c5ca832f23b23ea481483351ae92e566c988af028d18fe45780231b2607ec31f80bd128d18fe45780231b261b847d4836f051607ec31f85a1265e33ec0a3832f1c4a2e54262947d2176139267dc8af19f6364e7d4836f051607ec46b811b0232041476b8e252275) (ReplayFast.packedGroup 6 0x3dc2d54673a66e03dc33985ab8b563a3a339c08d1c5916ae2d587f286170c2c0b693a91f66309229ac4791a3110fe185816d27510c2eaa3810700f6042c9e6816d020a01f429a903b0ce610fc210841d06163f2c526877b212241cc1e6430b84160474185896b005512965568aa9094a2a923bdc43707963a7221fc10702da19cc81d954700f64f3410f806b051e4cdc6798ae515ce4d6c21f8f050f6519ce147810b05161dea30bc193209d14d603d828b04550fa6118859324c905b618c954702d90e5682882432ac905b618c810b20ae05b4515816d145a05b41458319021601ec03e828f06e61c9c8f38323142a28a410e86d706d618ec50d83e90db60e5451143e985160c640859535079614d20b6c32d02d90dfe30b82f58a7a47120b6c16d23cd06ae261901106fd05b618c949916120a3c03e807b020a042c18c828b0f0219cca4c8023160a0ce41ad873b06460bd40b68e99234606aa0b6c28b020e2a6419186730db60ce43c0831900f601f403583e915de03840b68b012052159425484d315f6197c57a416d8e7605f41b3831902da0a4c83d8fcb15e919ce3db91e687d347f41f442f580420bd40ae91670dae1c9c6d743e9805619cc1f48c7f19051e063c092f70f6f0c8c10e8ac88f030ce4083831900f601f497b87810646044c996936920760c3c41b84df201635c23c0c31900fa0a2c8ec807b21c2172c36b8021020e161c956810b0f0114d64418a8483571b6c0f4817d0a6a06aa1f5c3eb2ace155a3dac6f90d2d1e0617482f128b20c2c5a88e7e8ef7438482b949c8ef326dc04e47738e561c9c46d8c9886071c9c181895c87b70f6c446900d1eb51dbe3a28fc08cbf05540f4851d04b604cc32f471985be0bfc4c547098342044a366c32f20bd1aee3eb8a468d73016c95546b5856a494446a8cb88d474a1c175469d856a23fc928469b820a24c205cc08d0f721dcc42b8cb101720d6c73c469995362a7c5578aa913ca3aac50b4697a3c60cec3dd87e906c518f61c580350d45189e047922110ba443a309c0ed219917960fa807d00f61e422bfd32f0e2115ee31d93b08ae70cec666457199c22eba2adca4913890ffe52684df1d390fe61fc863d1a6a0ffc69645259a160fec684450592720a42279c96903c913b60118f8b1f2112e68f2885d1cf1129650b81f1094a2aac25c85dd24ed12e635791e6894b1abc8f3828f13ca285c267874100e64b9a242c36d03c911ee35a86bb0d72376a213c8af11b10f7e39492b8879338a474943c78386308c0894083808e020a17bc1c5239a45f2159c2b305ed09be0ee81f704de06f4173c10710ed09be02c81e303ba07dc484800511c9096e0bf90b0839b23c44be417589ee3efa0adc28f010d052e1ed888c8227282c0ba8a610282297c0a58a650e7a07c40ad825b04de2764089807314ae0b9c52c80f31f461dbc1ec8a5d235a1b6427981cd0fc10b9e0a08a5f0296299439e84c3250909be145825b84de298c3a8825b14aa05d4530814114be052c532873d03e2293c17389d9078e294c23d815304420f249cd9347107e1f549b691b9066a1b4c52d43c98282130c52f43c78666551a173c17514c2052c53281412312297a137c14b14ca05d453085dd0282297c0f88261899e0cb4663425b82ea29840a08a5f04b60f1c130425b84de05d614789d900e6096c0a08a5f029629940ba82e714a905d639e848502ea44aa173c3c914b60b9ca7d8a6284b7050452f814b14ca1cf41738a630792296c18c84b914aa115c420877d051e276403a81f104b50f260a0828f13b2297c0a58a650e7a07c425b857310821df4039825b851a096a173c28f13b2050452f814b14ca1cf426781f10ae621043be8073065a45ac9c141d390820744860416f82a60c74013414b829627640a08a5f0986056c03981d314c605bc52a82e70792294c0a9867b06421e149aa87d30e2e0bf4110828d149d0f263a58333130223c2173ca5504df2764039814114be130c0f88a610e8646ec1e4910512320e34527919714b105be0a581d314c62764039814114be130c0f8816f14c21d0c8dd883f10821e243be913303a243cc0b8832126da2e34529416f8296074c53189d900e6050452f84c303e2056c13784d714b60b9c3c4883f0ada14940b742e78282297c26181f121be0c64092426f83a6298c0a08a5f09863a449b681451a91074e196814b13b201cc0a08a5f0e82130c40f912302eb07440e581d302d1052e0a08a5f09860a3c530874302ea295422b883f10f209bc53184e50bb6052c99d8a5b14a645c41c6894284df05d452a814114be07ec1478a610e86130ca9e8a5126da01e4193912282eb050452f828f14c21d0c26181fb02ea298ca9e8a5126da0c9c145939b1146054c52d8a5309ae0f7a0bac15b0296296c21f8a590282297c14790a914c1052e0a08a5f051e29843a184c303e24fc4528828b29320cbc527814b14a505060a08a5b02ea298c3ab81ff04de27640f78693096201cc19690df0f0a1e34410887f236e26f421e8a6514ba14ec2be426f82ea298c2138a4f0282296c1478a610c761cfc2ee832d25ea1eda0bac4a513b24f0452a828f14c21d3c0a08a5b02b605d417389810d9a23c4529847b04de2964a8884d1a9a251da173c4a513b24f0403c8a5482eb12944ec93c114aa01e425289d90282)) (q (ReplayFast.packedGroup 6 0x19ac14e47c5837225a44bf47bb851e468228ec5b11235096e28e825a84af007412b46fb8e4a1bea3dbc00107ad0206293808086071cbc181405f80be4c720c7c18f1f891ece1bd880e8f430ad493744a38416128a3c0c1f71329005600a91608ebf0ad49a146118b6218423aec4091a3d1cc62048cb482a307d40a8402989a600a212bc00f04ad1c8e1928c748df71cb445b46f780463912324c1df0c9102060f884c301011ab604e82628d4701cc8b5881e8d3b40a44d684e08ce719cc2fb800105164c4a339c5f7212a19cc0fd810c8ce70a2c8ca4657a982195a338c48b0ce1194e7b8876d09c5185e073926a8c27000404245f189c250c22f2c5f10ca516de0fd8001255a4964a7093110b12473a050d09524864a7c0508305090900ce019803d175916964b88db08a371d24485857c8a0b1d4c8c644e9820e021a029c0530eba0e5a257c2010225127639692d725a50fae3aa828d1b5d0e7e1cf821505ca06bc0da83eb10ee08ea1f5c21505ca0fac923829088bf161c80443eb842a52fc011821505ca06bc0da804907d61d8c0f285a1087d0fae04c8023042a06d40d7876303ca0b8c17283eb05123fc42c3931f1f9652fc21fd03b09bd0fae04c8215027a0b94024827f06150f1e0dd871086174ae492387290a090a9601181b1036e384c00092f926221afa106c6fb1d1a3a2437b8e8a832722ac28d8b0282db07f40ba9414829b3efc227810b0b6d047695f8c530379035621783cc81733c2478e84651a71029e6c58d8c80fb127439a407b8b761a8c10b4001841a008c085810500f601f400080a7065e377c00287b2814f042c8c2400181724964106802306de041c0b6806b051e179408980a70b26418c44e8c8b000225841f5400180023292053c0d50172496410680230216041403d807d014e185c08e832f24ca0bba08ec0a701aa0a3c083820d0bca044c05c925906de0a2c0b6810b020a01ec03e806b023a1a740a6920721c20fac6fb94dd1e3d053605c9259041a0dbc0828107021601ec03e80d5023a1a7405385e5022605b403590f107d5029e06a828f020e08342f28113017249641b7816d0216041403d807d00d618b4053814d023a1a741f5411d8046047415883c90326440a0a6c0b9051e18b4145949d21c2496408581052052471429c84d311fa37da05fc8e7017d029e06a8107041a179408980b924b2008c085810500f601f419782ef023a49940158193014e104410040d58216083405c81070516464c04e802121fe527c14785e50226008c1b7810500f601f406a83011ce20c2c30982bb066a0a940a6947509d22f4439a414d8172041c14590ff293e042c8c9809d224a430c2fb80230836053431292fe829b15442698dd481ab042c083828b232602740a685f721fe527c1289259020a0a3c17789892a464f7434e8a17151618b4553872d03d2106c257817f154647e492e40b9820e0834145810b020a01ec03e806b076203541e583c71f5208647ef82df0bca169415a832f066a044c05c949f0616107480284d308bd02e6698843f0e4619cc204803b03420e2c3fa80b91a0919ce62a850b88f232fa21fc4251d7632246288c851936329c65581110cd617ac19d83790f4110963568d38878f03541068023020e05b4085810500f601f403583c7066a556c19984d7120a179408983eb0d3a04743c08d5e87d70a3c8ce8aaa878f0354106836f020e042c082807b00fa01ac14783c709a647141f58337120a109421f853911fa142c34e8a688a170f24180896b0e6110fe147810700d61edcab2850b20a2325c16b93d6884b0a3c20e90050ce50fae10683c701aa134c2548107051601ec03e828f065e109420e900507d51096082810b0046391a1f5cfa712e50f1e06a820d0216041403e84df087e0834082810b020e1094210807d00f60dbc06a83cb05160f1c11583370bca008c2de82ef0ebe04741f5802a884b08341e38337051601ec11580d500d6117c21284de88bf0a3c494442581aa0f2c106802306de041c0858105110e401421280010b7a10dc22f840b26b910962ab800528210f1e06a83cb041a0dbc083828b0216041403d832f084a1eec1e390048f7701ac3dbc28f0ce72a845728ae702f2287a212c20d065e03541e5836f020e0a2c085810500f610741e3d49f09be4c649e68d6681ab08341b781070516042c082807b00fa01ac14783cd20520e3498583c7065e0ccc4648fdf0b56293461b8425083a03541e4894d0949109656f8ae715c64e2450f43c7841a40a421283350d8a1094011810b020a01ec03e8673078e1ece7188dde878f1094339820d066a0a2c1e6930b00460dbc083810b020a01ec03e828f0bca0f1c0898c7d0ef203543d982ef0432162c94584fb119e0f723d9c11d12021e060c9897a8ce70834085810500fa10fc08385e51d8a044a212c1050216041c106828b079a4c2c7ef90290b561794339833706de10923bdcc611ad51de620e9005156608845474673822631f44af8cf48b57042c08288fe884b53e421283c90d3a40821e4c8ed0791142e8768aac887f00146ef430b8046240c3bc81930a1655a205ac039016908361069259087d08360b68107191e05b4185807b00fa0ec43bd810b020a041c339820d0b56022c01588d7266e1e041758fde8f03363c15c92268ef705b474745aba66e) (ReplayFast.packedGroup 6 0x561c0c6836f07ea3a94543829081c70db407140e1976e312c23c8c1280ab07ec0708055020a085410b8fdf021a161ca048c16820b01547d4828f066a25646a68efd08f23d9a02ac0e1003e0a2c14780f700aa0ad419a832f12b209d47648dc11eca01e42d98c2d020e47642e28cbb293e39240469555118a39cc170916e80ab0a2c02a80e1003e008c1b7828b03f60a3c4ac83371d9237047b285b302823924082913b185a0bfc03c8e73057e285a082cec901ee04140838d25134232ea0a0c14d23da17fc0a087350d564ebc27092f282830a3c0a6929f0bfe17ea070c24906320a2c1478a1d15ae2b3c54680e102822b542bd833506662a7c5588ff702a61f0c3c4802682830a2c546836b051e2b5c50e83192052471487885650a8e05042548adb15a607a439d817f0db2080c3cc81532701092600f828b051e287456682fd04224094124832f066608544ba42fd851e007c14582fd1b863d9411c8959048a385c19991d9185d0bf61478ad7159a0a2c17e89590c190bf6145833500ab015429b896c8577238ca704205860a2eba0e4c41d2052166c269898281c726ac8a1810d21b20b7c0719568829b004401093110132251a05dc03319be00c45e24055866a19b200fc45900aa07241b7828b03f60a3c00f810524b202ec0a690f105fa0ccc15d863e829b116400f92590176041402a81c906de0a2c0fd828f20c652742f290e1079249444b68565029a37da00fc1c903f60814086828f0a3e5274a04805f00aa007c60b850301762f5454f8adb06ba044a281c1c903f60814086828f0a3e5274a048c1700be015400f90d90ce6437416f834d133a140a28fc68f0cb6147c8a3468f8cb6147c10290d9051607ec86e832f175e140a32dc45903f6081408680e301ca07241b789c10e0a1b9ca54451f982e147a31fd25112d9147e339820521b2413c22c90f100aa007c0e4860305160a3c56a811315ae2b0456781ed10e615ec1ab887b2b0911660e4820503f60a3c90384591a1e437492c920f28120cd460b8acd12b20a1a22cc28f240e08140fd845903924c449208105051e0a2ca3a820506de07ec05d83c90a3e42ec200800c8a3f0a3c14594750c5a01540e4870512164944ab7869d12d91166086805f227501567d4820506de0a2c14780bb00aa349408280e52276017c3b993cd0a3d0726102836f03f60a3c000810d01ca07247d48459017601541e881450c7e152ca4e83ae88b307247d481fb040a000486c828b051e481c7ca913a839307ec102800121b20dbc145828f0392481ca3a8f9508b244ec44e90dd0b760f441eb832f114218aa0e4c001040a007c0fd810d01c64364011828b051e196c0e490dd0b760f4419a89a926161a3c20d94a90bea3564314468f935200041e887b71722137c5ab8491211a1a8232dc1fb00020434072902918b20f4222cc00107ae135c6f383d08393180c0e484a90f6d02ee19a845905fa40a425486030175147e485949c88b30cbc000924485fb180c52481c8840b426c081820484973b0c1e84205820e180c89d9201020e0dbc14581fb051e4c2c3b9851f0e5a451c125889d240e18b44bb822d0a361d7c1978333092a0f4451890fd162e2c5458c8b870409092e147828b06de1dcc28f872d2616041c0fd8417018e11641e882fd065e092a17ec1fb0a6e109c5089235034a299a126c0790499083ea6e8b0683930c64145828f0392083c19a832f04ea0bf405d8a9515d62b4458080e1103902ee147828b06320cd4197827505fa02ec8e242fd95da2a5c5828abb02a61a5476c40bb817609d617e8a2a81770c6405d8aef15321fb455e40bb86321cfc98385dd10ca21e405d89230d861a3c3418f65211a2afa107c20f051e14dc555420f8392083c18c828b0d8214dc5568a8b1546177431d90bd0c720cdc14587170d1e196c4358861102a405429b8aad0d262a2c55280e104ea439c88b821f071a094473681651b8e129a360c31905160ccc3368a9515d62b4455c80e110da09d40a987c68cdb0ccc145954d26e622c429bc6e12149083e18c828b051e289c5148a17041e28acaa6833326e625ba107d3070bba219443c86c083930c64145820f0e8626640e481f103da288450a81130c7244bc50c832f0666285c51585370d26288c0028960841f15a4145828f1452083c19a832f0cda2c12107c28f14522aac10786e192c2008c08c88af0dc23492107d251041e040c692420f82520dbc18c80551a4a143c082814526ee083c31f94f115692006986883f0fe721e42678741269a1a54aa58b3c8fdb054c11080e110da44bc3e3c7c30e2e4442336ca9715fe254c55d42fd851e28a45108a1514323d6c43082f9a02a1f4c44a4249959e2b5c5468ab106420922125c22d129e5272124c15301c208844638ff706f61f0c3e387b10faa2054125824905fa0be48dc90e70ba61c5c3368207072e44bc3fe85e91091015602a95448c1b1f3c1ec8ad9159e2a343068f5a8af729241478ad5143a2b5c546895903e215ea360c6890d8112ce524869f0965168e31d85df03da4ec22b3d0050019083e15a833700460a2c0fd88af000a1f5c02a81b1115a168c477820f0362008c15a83371f52168c2b38d6926160f445ac93af0fa11f5e05e81af0d23168c24143f18e7e1a42076c09f01da0fc23e7cf3707f63bf214ec2d90222))) (q (q (ReplayFast.packedGroup 6 0xa648508667067232842818ed1067639421c8c377012600fc08283d107ae080c81282df1cee081c7b18413023e3cec70c83910bd2482208fc48b1fe2162c22490550a8213e408f8483213901463e480e300a2386401f810507a2049c16f8e7702220ad47cb82f305364284333803f020a0f4498583d71eaa140e245937121a61122049c03f020a0f441eb8203204a038c09382df1cee0ec47c08f1d08ea3dfc209809300a238ac98d937108c63dd2049c3f7022211d47bf84131e9655743f883770062081c3ac80931cae08fc6548e2a81c70414618403f807e140c780403f8a063ad4093860d0a6e16a428183f705be0ad437c80e31cce081c33584771df6104c774837b0bd20bf42c2803f1c6d038e30681270c2a14dc28180e304060b7c64f863d883a00c42d482b50df20fdc25c8e671c6e18f43e587e706c918f665783391dc11856281810518111836281857b84063bfa29bcefd0a07049c23c82032046038c082935307ee140c6188113018e45ca281c1272aba1fe43bb8105197e30c405b80f722e5038e1fb81050406049c0cd902501c6140c29b857b26a63b6c7c0955d034a1fc43fa8f7d1f56215c2098f49242639542e1d3ed051626aa2bdc12708f2038a29bc127020a038c29b80e30af6169e23c81268af7038c1fb928d0fea215c3f88fab024e080c28190251d9a3da40d28f6308263cec9098e4d195208fc70c45039a3a068428540e39e020b7c73381270af63ad40d2820305be0b9407185031e2a3c642128e0b08261fac77285bf1952169a281c57b1d6a038c09381a5040640941fb86f90a063c4c6538e0908263bc417e8ca91c7d140e75a86f90cd6080c81283f7056a170c2c185032069170e2bd8eb50df2049c33580e30b8a049c75a81a5040640941fb85c30c0f104c77d45c38c0e170c1bd87b30fd63802303c5e910a632a470045c3840e3f72071c2031dfe049c0d28203204a066c1fb810505be1be43038f13194e104c778837b0bd20bf471f809927da3fc407185870b12162c7d782650672548c0d384710b863c3c77184650ce23c1a303c6f90cd6081c0d283f70b82171477d84131dd20dec2f48fdc8af715ec093403f995e0ce40a04037806e00fa300cbfd187e1be461e403f806200fc5c945ff9d6e41c22fdc1f7037917969d8871f19a517567728e330f6a326a2e2cc9f0af7068475a424f88d6270c28084751eed05ee7348f111dda0a7471d4105820a093ca7a833506da05ec0008055057619241b4d1c509c905ee082824f11820dbc1b694f50952011c10c8589065e01ac1018319010e01fc1a0891302f60da452288e124d90da6078900515662b7450f89ed06d2157c06f815303de458a292d02f1409093e17c804704220f340438d11049d0be6023805d23e609be000807e820b0be408382f9065e011c101903900fe09bc02b810512fe106217cc0470432162410182110a4a0be4000807f0682015c02c836d03ca15ec89f898c8af70db41088203008e08642c4852505f2000403f805900ae0794820834104120a443e0898c8a8722e44fc42f9810e093e1978ab100d60c641478ad7066a0a2c4ac8ad9151a093c17c87ae8a4b011c10c858b04060ec4042801b00b201742a1841d084216dc381869b09fa1494a88844f2a1d150e1d880868407080c0939259181214de23c8c308a4b0cd427042038406426c035851e8863358c4ed4127866a049a101c06d22e505364c384830861049e172814d024e353a0a6c14d2136080c036851f86da409c00f420385ca053484d8a8903aa0cbc101917312b22ed2101c28d199245cc9158ba283ab0db48138054829b0b9409380471f0a353a0a0c9bb1fe1049e1728d5103aa11b46a4851f03aa0b946a88141029a1184239840904060b7c15a8d4b1a8e3434245845921d2341408f81271dc1147e0ea814d0812080c0a082e51aa20b7c15a8d0d08b20fe4682414d829a0b9462a43f99dc2527ca9189cc849348eca918ee084070b9469f81d505ca354430181410df205344e785af2442216c3fb820304922a2431e424985ca35440a086f90bd2180c0a689cf056a53d469e82491ec2147c01d8c5a84073544236957e83ab0b94697414d829a012c1728d5102821be42d782df056a14dc10187cf0a4a081c33581d501322d247f880d3051e16240cd92bf0672463c1b18941160e1f94303928e83ab19ac37c85af056a0fe46968d0110a60cec00481d510aa21bc675948487f30fec69f42038a6e080c0a682e51aa2050437c85af05be0ad42a183f90af61164124457b99fe340c28f8d008a87012c16f8ff1130e2ba42c49059257d14de1728d4d05ca34bc15a82e51aa205041fb814d049234fc28fc3770cd6081c37c85af0bd248847ee850390b2217c2ea868c88b31be42d785eb1cf22154004cfab0f9200221fccd131a86341c17ec33b0c29002633580088407080c0a686030831080e0a682e50282180c3888d510df20fe4574414d8406053404d804b05ca3fc406780d30b123e3c91e427580963c8a0a6c2df0406053404d9557069e092402582e51aa2050437c8d0506763fc40698acb0b12150c7fa424985ca0b7c686420385ca34bc17284131aa211cc6a5414d8c02427c95f41058682012c172807f06da3fc402c805703ca54142c4818b020905061728d22820b0cbc7ec81070826) (ReplayFast.packedGroup 6 0x1cf453c406580ca16ac9484065808a0db4011833500ca4be498886bf022e0da2032c009056a022c02283b100020194036811720ca06bc443949325aa21f21abc1af1e5a06d4419432b945a130c58142fd852604a409d42f3a53200241b9412788ea049a177d17312b2479c5fb42eb86ae348a172c1ef21f10b7e34a829b1f76310214dc1e926890a665508aab154e27941ed8aa284eb4cf464e4259a8c6176c5f6420983e207bc0f48a03216e2772103c1311a45080e0a28d22834f1e347a0417b833604cc5078a3282eb0f9c21c416d88da11bc6a8414d88f22ed2001c33b057e16cc37e85eb06c61f943f48fab0f520964001821282830ec4422413b85de0024175413580124312093c4731aa1047ea4c829082230004036410980124372082c58d07ce4932070c32b0269034e23d95751b2102e61e18f64816f002410a4093a61643aa045c05b2502000483a4077866608aa028c07700a23ea40048215122d01460048fa900a239ac7e880b880a3022c0288e411d7a002419d8a9c80ef3ea475e800900ed022e7d489d11d7901de10a8425022501961b6891280a300dc6098f19195208fc705403780123f7a018cc811bf9002e51e807700f2275a004c11f00ca05d409382b500a2022c01886f90b5e19ac19d85eb195e00243e5885510de1ee4307868d19de174400581a6806302dc093806501c2022c23c84771c7a024c0cd8031009600dc4c380d11fe208fc2c38de11f7a120a049c0b7024e01942328093056a047c0ba805108f211dc018804b006e041471c8e3d0222261c06880d3012a3fc42c58483021225a2088c0b7024e019423284791c7200c402580370222078c0a641118062024c02587c50b160862082c6f9072102de093806508ca024c070808b08f200c401b82df05ca0bcc5a481411fe207d40c58f8708a6161c8b680e7047e25fc3e28fbd1c09024e15a812700ca047c0ba80510df211e42388477006200dc16f82e51e1a0f74049819b036602dc5a4814116c63e2422992e101ce1cb40b640b7872238ea049c2f304ea05ea045c093024e019423b808b08e23c3a049c5a700c9022e0328031009600dc0938f1308ca3c1c7f8814d0b1607640f1896880a3019409384790af500c61018031024e019423c8efe8063047c0328175006e049c17282b50062014423c84711945014637c81a10d2e014c23c8471049e0f7477682991c7500c60ba80650df2047c01b812705ca0ad4018805103421a5c02984792106358471f82991de1014623c8ca6806305d403286f90406409408f80e1006e049c15a80b7006211e4642833b0b8a04ea018c6f9006204440d084650d2e11e423b8e391c7a014471a80538806024a028c66b040e13d402885d500a611fc8748449004216641f940538b7e0de4029839701161ff44b183f280a3122c02840b7816e049c032817508f2038401b82df049232a411f85950126380205bc065024e11e40708ca9047e31da032c2031ed201940708037040602dc9eb92b4816f019414d817501c2049c08f803705be012c5a48ff10b16033c06880951e7a024472184751ca6118c3e28e5081230cec4f480731435019678080b700960244093820908ea019405e81f51ec606cc08188eb2af5019605b80910536012c01b810918021674249832f00c902de0ba8127016e068465f40b7824e080c08f80e102ea03dc08282fd204a32fc07b8409016e1ddc3fc935300690bf60188f1b195606842b98e4319521b52048c1050122080c147803707a224540e3951100a90a6e780812708de3d720bacecd0b4e3ad2071c4b526450386101810501c60b9407040e3820a038c601812708f22fe2071c11f006e04141018127056a0a6c07186f908f205d45c981a10d2e11dc5f08c0f053211440498c0682eb049c071811f08f200dc08281750336069460782f317c20a7413a8c0682eb038c37c829b023e041409382b508f20bf40ba8be107230cec09d4175809600dc16f8ff1169205041798589130e0d440dc8f8923be1cb40ba42fd820a049c23b8c0e85e7012c931429b820a0b945dc429989ea48ea08fc2df1cce0b7c2d38e7680a343a40109508806f00dc093847900a100de028812708ee00da01fc8e9023900de75a8efb006e00fc082820305ca0f5c1e88299023e02e214cc0510df200dc209829907ee049c16f82b505360bcc73386f90b520bf471b42f39c6a1164732429b9fe2162495f83391cce3ba42f4837b040e19ac2c28cae853300dc01f810505ca3c4c1eb83d1023e0eda01bc0371d6a049c0d08c9e8277487c65740379d6a327c1018eff006e3bf2049c5e9011e40d442e94f2806f080c81283f7024e041401b80510df212e4232803f05be10741eb83d1084218f46058be1168e13d4245842d085623f4ac4844921d215dc4d6844680a33c0476682b5024e080c16f8e770222038c812805107ee00fc1d8955d0ff21ddc3c18031197e068409d8073016d0146028812708ea3c02028c203204a038c01f83b107ee01443f880351e010146049803f020a0f441eb8203204a038c0288f1b1e2e104c77a837b0bd20a64785848b1e6a1b5214cc7c905be39dc10382b50cde42843d182f30b823e5c70640518f9200fc08283d107ae012c09380e300620b7c73b8111040e0ad41bb80510eb2022c7b3839126163e5c53e82f30536)) (q (ReplayFast.packedGroup 6 0xa5c5bd85af0abe2d8408d8b6b0df20f845ba876721d22dbc5b4848b08120b0c22c83f916cd0a5e2368b6e850311845b7427589f213ca0e0c8f708ba41ac24684f70e6905065b78b8508e62df40e08b61028203945c285b508c20a5c13a8b7705d60b9414091dd0916201483142eb970a16d40a080e508c22ddc14b83fd0ab20b94316889d20d6537457142e58cc6198462b828196fe0ed45b940e581ca2d7a13acb8516de11b45bd414182822dd20e0cb8502b311e45b74141970a2dbc2fa815908e62df4208870708c205045bb889d09ea23dc32283ec82b311cc5be84112422050623c846116c2488c5bb40e596de2e14239846108f22df45bb921d16c1019e5b7847316f900c601d85b1245d003618c806701ca0504145837f0002041c0fa800d010a017447189350acd00361bf8001008e00c4006414181ca0a2c03381410632019c03281070b6e0be41ef951082830004988810721c2024c0e040e580ce0c64884828b051e4964a4e90e100c9019e0ac8067063209d4a3c81f506320434a2490d901ca057451d82170ea2535c2c38de702820f4418d427582b2019c0fa828b21b22eba0e0c591005d05760e085fa82b3019c18c828b0e6e07d408680e528920c6411d815d265a056418a87270d522dc424f814107a2290a0aed30b116a0f44a5f952509c9019e18c80c3017a019c0ae87610e4e4ae20aec3192a8e0c8a09ad3091555019e06381f5004609d409a8067051e0c6460b873721363e7448a8a4a826b02f4061810309461e3c7c985cd090604d460b815d063509d60818275017a116c251427580ce0f42111d4911fc908066a88a8916350726443894b080106f602181b311e906160878185077e0eca0c2c18507760ee46084185980a3b8a0bbc07503de20fc42087890efa05dc0e882e4809f00040274069844a01a209ac1f51e5a1ffc894813a825b1a147584123866a551a067d259019d029e6c680a70b49033e01480b5a7520196032823504863852032c89f1add00c61ca9336805b07744894029816a021c03683cb068200a4197833500120ad4032836f06da0c64067802d025a0a448cb92b3110e55948029051210a102c1f7823918da06f427a8e030246044c3988030825b432433288e10c6640143bc8a1f15ce2acc4f68a8f0d7621a2016cdb3010e0ec41a0904107ee04b480990c90cca19041e091d9131a00bc489897b022600b423f8ecf0716489c3f8877b000e3fa46cc8c6703423372096c4210a1e0fdc04383b1068201ac148919712ae072444c9493030a489c2a185dd1b81033e043806d06820dbc1b680431fce21dc067903903be06340c581b308323a94770829125fa4b4c14440b580ca00a405a813502260a2c19791d9001204b48b74135851e000419a895900aa0a2c08385fb03860dfc324800d09c6124488c9564825b0a3c0008029066a256405a828b00aa4c440749151065e4be40838065025a5594143889d216a212c09d412d8266287a05ac0290516000402a931106de03a48a8832f23b2041c14780f7066a002415a806507ee13944ac85652766044c7678ced01ea16e48ab87ab0eea02d48cd812d152102d609a80b51a0d04b61bb813308c604b450c8cc31c9e088c3b840f598de4ce46d1402980520a2c0008fdf00ca03d40328029000201547ef828b01260dfc13a4135989e313411c8c5a82473344ab2905104721a9a07ac96112d903364438401216a544c316402986de021c1e5806d0052465c809829080530db4014804310ee01fc0ee81df01ea00a406691c506da21dc0ef808707960dbc09183331ace137a091c36d10ee021c0368337135a12ac20c88bc819b0db4014887703be0774021807f010e01b41a0904100461cbc09a91c504024c3c19b84d705021ccc091818d01990a06021807f068222f420c849d24d1080639781dd008601b433c912709be0ccc15582f703164b4c066c419019904d61b68029022f21dc0ef81dd008601fc07ac97f24d100a6043806d068201941b7836d022e04d40de80290e5e1cb407a827b0c960a041a981e50402044c199816505d503d6014872d0e5e0db409a88e300ca06f41b78341010e01b408b80f503ca0804199816506020d4414881130c820bae175859b09bd0bae8429005143e2a84561813105d50806820808706da080419b402980ca0db409a81bd06de0d04043806d022e410418b8c6d0ae21cd413e895703ca4214182802912f50c5e1b681351226011c03281bd04eb4e648b7420189ae25ea09ac36d06de01941a0808700da045c1d8904103be0804aa684d306d2102c80281350792199457e8275006e524c8b792511b7509d68368378826b0d8c1b681dd03be021c03282012a9a0cdc13a872f00da0dbc1a0811720820da42698317089a0e44158858b026a37da1c8c91724ae55b42aa4285a7ee2b8213ac28504f609d21bccaa11f4e13fa1b4c1df0a7243444c68957083a317c0cc85f907920d3a100c1df010e01b41a0836f06da08044c6841d0b1217e42fe89bf026a0f2419b86ab24a21292100c36d06de021c036811708164014100833706d2137c2a784f922410da60ef818d0796137c89a8d671cda0d8e13f83928403143c254833309ae331491c8bdb1c3a063472e8b1f16422c442b18b0e822f12a403591c503861084443820113ba29cc53b92850e22) (q (ReplayFast.packedGroup 6 0xba403142298e9606843864227803e5262066c5c70b96242c3a588db1e860a2c90380cd044e3f2435c94a8844f03e4036898082b303e404340cd844e171c3a588db0dd205642e6873706da0f44066415982b24372066c22904fa089c2e385cb121647143a588db0dd240c410f860306e60fa408490a5182e03348e28316819b4af49b584a9162a2c5c51891a7163102ce148903106da1d2c13f8109019a17cc2fa861d121e278c479905f112e305c5668d79050e02cc14c40cd84fe09dc1b68fbd00be07943a58023019a189431885970e6a2de447683890032006c6fc82e98a7e152c0cc40cd821209fc1b68fbd00be07948188a45019a1cac18388f30712417c44b850f182e2b346bc8287053309144f58ad712b22b3c06f89ad28da1f8456a40cd913a042413f90310e96242c7a190070ebe0a6482f8231182e006444b80cd15990a66199832f05322ab2125ca4d28f908ce036828f0c5a309c1fc40b18162044a0d0c623293206841c88cce8343188c312861d2932008c383819f934e03e20acd2871f0a04ec009890081cb0684011870701ca187431289a702b203e40ac870701ca18740118625134e152c2a280010f6e137c97f814505d1056638380e50c3a008c31289a70a8a156a072c233033e092c0728f5318c6323a072c24b01ca3a74a7f81588497039436881a1074a06520cfc0e50da23a740d0819f0f6e06520cfd0b71491039688480e504963254646845d04960394646819f03421c1c186949903290c3664a9453038214d2125d49901a1067e383903b16b503960d082330e0e0394a6b819f04950ba65c886ee83eb0004622419f8e0e0394a6b80a9034242dc0cf81f516b60004174902707a251d4248890a85d32d6c0008616833f42dc0d0821a81cb442417494530e0e0fcc0e08a7f05d20fcc0948381095208cc28794991ea6136408980e5033e15b441f87891e820c321f9cd190e123a3423c8e8285d30684119882b049752640ca8f528343008c382861f1bd218644428f71034242dc1ff41a187e610bc30c861f00461c144428f710d4a37a423181a104960bc4174864f0232467c1e8424b8046186430f8705110a1a943308de90e0e496411d92871292092a0d0c1451a32044c0d08e8d08ca3a1a231c42f0c32187c0118705110a1a943308de90e0e23dc24b8ffb07a20f342e580ce87e7186430f80230e0a22147b88661051e1c1c231846b18c611dc23d8c9103820fca23dcc9508c2323223bc44708d7118c30c861f00461c144428f711bd220aa231d0291d3a186430f80230e0a22147b88de9149910be30c861f00461c144428f711bd2324c30c861f00461c144428f710cc237a4311828f04661c1c217846b18c63d4c231446ba16e136a231cc95191a11762308c90885f23dc96691ff2682136a119c3b1046642dc38387051d3651dc22e879723e247bc97285770922146c2178cad0ddd08ce119845d9c4e3a72119c2332a19116e87b845384ee4bf2119c3b10466134474d4447a732051468c4439870218b2215d3851aa1080e9b78202884b43f47ac4403986237141228f6688030aac33b82ae82830ad40a08992853b3b2c73a8e4b1a9e3da414e8f3887fb4c2c5e4436583420d921fcc0010a3d0fce226813a87db1c9496b43e798aa34bc2048d4e87c3011c69d807e87bf07dc8b643c1828a35421bcc4c1198d0da61b4837914190efe81481ff0d8e146a1ddc57d09b90ee60aa9362876b008c85640c38366030c05e869087670c6488441cf82aa07bc03a81ce874b000411d43978eda242a1cacdef1d610e4e11e8d76872340ec10d837f8ea22d6a1bcc133027228c21b4c133026e299a1aad31b09f613f4929435180ae01649be431b99c611e46e9407793f2279c03b89f4862f287456c8ab1269a2b5218ac48b12cd072e374834f04f61cd20b4c1f30e8201cc267832d2762207c891872103a2072c0b4430d943e02c44e942f791b64022175c4a91ed50b9618685cb0462006c48042979f3e46ea033c0670ff50a06033876a849f019c3cd421b81f213920e6c103073d049e280846b049e049c6ad415989521b4452440778e82274c26781f102a60c943f9883f264601dc4fd8159273a044a0acc74b03ee3ff428889f280ef1a548e5402b8e9a0a3c0118661213601dc20b861b098e1884036876d110a021c01588810cea0d52015c593051e19843a68077098e01b430d80230c421db444283190c46105420b802b213624941b68335051a47148ca81590192307479e81bf0de6476c84c41598d6a1a6203bc28f112e05640e6828d00ed07360ac8335039a17cc3958159051e01b418c80d1243200ac84d86610e9a24941468549232a494479e821b0c5e266c7a188911bed086e147861f208654ac34c41cd82b22304147806d2432225c84d86610e9a221447889ad078a0cd40e68a9f04361e820acc28f112e19843a68280805719843a6828f0056225c0ac82819302439446081e682b30a3c01592190cc21d3419a8158805719843a684c7066a0a3c330874d098e00ac84e815986662572015c28f0046186c310876d110a1d346198661098e01b447688810c46105420b80c92202030460e815905fe173c26e848b074a39f401582a7208905664d8958682830f2492840e5a25a2b8a033c0e5170a019c5c28159170a05045c0828116ee) (ReplayFast.packedGroup 6 0x15e401181bb035e06d40cd828d297e0cbc4c88baf11ca000c1ea8357013623e424c90990325000e5249173187a2f1c61c8beb17ca000c5fe40cf827a03b4147839f00924aa40af8579004606bc0da802b00da033c524810f051a2ebca3e410fa2e2059466083a3119903b614780ed0a9206d40d78049255203b4456890503c6043c0a3824d2a59043e14780230056186c3108415066e317498d828d19c103b614781af036a239402492a902be008c09e824b021e01b407683571066354c1d440ed8af200ac52680230376012418785f5240203b481e430f8242504a087c579021e492c526410f878e0ad401181bb021e0d5c04d809902422552087c28f021e0c3a125c28f035e06d4472839f02be15e401180c11e5a018ca5f824a861f0f5456d91730c01057e187815f037626ca187c30f02060c3c01180bd020e06ec364815f036a012469083570afa4aba187c30f073e012495481af036a23941e8888b26550c3e0af86c9037606d41dd415f809206ec241830f00461684247809b2132057c952849d094a01b41e384aa89071274024848323b6128c252d4bf09c9128e0d78483036a046c26b802311f21afc24e8b908327064c5e44483809206bc24181b511f2079424e802309461d9425384e500da12943b18d45052112ae0c98f4e894b128cab784a6894706bc24181b5106641d40f28fa9227609f4985449d8376471224bcb9b1396310a248c4b523522ffc07142c391d2357a160c2c11aa2348c1618d1285830b049b38e6085830b044ef44598586116222fc2150012491c10a8009051e49a41468ff108be11ec0f3448d819203ba23fc6b71b890fe61fc81d483971d2c0e543b989620ee20b4c5dd02d1073e25d81ce805b0764016420583ba0812050c5f701410c3e0ec830e814726fc051447b820e40e212bc01b04ad0936147824c838348b40e387110382137c253870b0b7a23721fdcdf10f410e563a58a1287271b44454435187f6189a1a0c4b10cbd0c3e0f184ec8223387c57e40cf997a015c02c801911bd029e1c9847b08f2029a03fc11100fe021c147828b019e2494270932d0126438403d949c819f01fc043828b23b2033a03fd25907960004820807f05e20c3c1a087250e5a260495c895d14760d421a0c3cb00fe0c3c92c800120820d043a886d328a622644974341879601fc187925905e2000482080f914761d54330924712ba0d42187d25905e240ec00090410682249407c8755051a19841b9919303ae07641ca8353110a23ec35490e1061d0e564c982f122f60e52231c27d05210d46176844680ff0004022807f06a224cc045904124f21e041854395950a12921c9c39508c6090c1c9447b9a3211ec121823d19a911ee673823519f10446088847783aa021a235d2650275118e6c08dda88bb02c44fc44578e7a3bba21cc9d529a510be1d880f700ea021c624442791c606521f9d0dd0e210fa63a5956d227a1c2a1f1d13b0212079a0e1c1c3095d0f062998d328757346c74e43a59ab63ddc23c8f0c87030e040208039193d0e069828da886f34b5c93c850886ab004400c88ad0f2102ce81d80b2861b4b0487a891d136e0792183c3ab09ae0eba126c6470c8a4de207dc4e707c5030e39e8327099a094c08980c301f60c1c0f8824d066627e42f08378849b0ec48b9873d060e133474e824d265a087c92389f708ae177c8ae883e849b0ec479240fb87620754a938457107e1ec426683b103aa3a74147856909c64cb410f89590499030e26683270e7a15a415a830d051e115c41f878910f20d5407d80c30cf62af21aac3b1062f0754aa3430d864e1cf418389e702a649ca183c4cd02ee4ca2174d399078103ee57f8b0501f62aaa172c1f90a8e06fa0eac05500123f7c10a81d481871a1455b405583f60dbc1458055060e0b948e2864d06aa349c147830d12b213a401182e9066e030c18b43558ee64c6c1aa841321e90c5e9cc8bb519ce08dc67c42e980aa0c1c07484e905160cbc174913a85cb0c3418384e900aa03a41458a49062e0b941c04317861a292418384e900aa03a41458317065e0e061748c3a862f0a3c4ac84e9066e25b427f82ff22750c3602a80e905160ccc174830709d244ea183c1d5060e0754186833525f20a2c1b7896d062e00a40ea4317866a0ccc2d587a0861b07541838a49051e25640148f58860f00a481442e9a6164bc421b42e5865e008c0fd88af0fae109a14cd0fd155a2c6451889fd02d22c5a143c341272e2932137c05b032908a67648d9b04863a12105c3510329067e026800923b50656137808482b3011c836805b0c25033607c8291207602cc3a580cd0bee17d485992e8819b40ec05982910e96008c4d389250da216ec2298291232e0f2ca3c40b380f602cc2dd80b48167089c06680b3199d033603d9057044e076c1488bd90c3a1d2c011819e816701ec82b82270046076c1488bd90c3a06843a58653290e0a2439a86e90cad0076007801d00364ffc4a3407b844e082c3a5829104fe01ec02d80b30c3a18945bc80cd0c6102ce03d920720be02cc21c8195010d02ce199815880f70a1c0598291050e08a43a5890f04fe162413b905703ae1bb4172807b0e6d0a1e0668290845308a431585bb0e6e02ce03680b284530a4413f827704161d2c31285970c6223b45bc8019003608a41b6870d1bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x20a41dc407980d22bcc3498a2902aa07c43a08079160e020455d874b093e4eb4555408180f22c1c1d98741145207c403a8ae500d22bcc0aa881315f2144c6a0849106ae04a414982c902762aaa03cc741145207c40348af3097a01d45728155264a14ac41f887901c22aac03c8abb064a0d5c17e8d4080f328a403a8ae5264a01a457984bd0e8220fc43c80e1155620949a4838d107620b429581f102aa087424f8ac70e520d9c03c8af9062646440c18aed07b20dd4140407980d22bcc51484bd0e8201d45729325107e21e40708aab093e1c94197882526920e348db843b0ad21abc96b923720e60cb474e4075945201a4579807515fe07c425b80790d261d040618b0701021a0c23e93f1239620fc55d8aab0632209410e91b707722b1c21d8af9123e044c95c854107d9030e061874b2a2601e40348af300ea030c57f8af91136401c56340c380d22bcc03c8693145201d457f84b703e2143c29f932315f220fc41283b880f301a45798a2900ea2bfc25b8155160a1d4403c811301862c1c0738ac7125a143c29f8af902fe54a45d4883f1076209441680ce81cf030c5838b0500f2044c3a8806915e628a403a8aff096e05540be813101ce54a457c853f2a2504c65828079022628a403a8aff026206ac5554131960a01e4089817d06ce030c583875100d22bcc514807515fe12dc0f8815510f654f44fb81d701ce15bc7db883f1076037c412882d15da3e6c0678af881cf143c28b870d0dce2be2061cb0500f2044c0348af3145201d457f84b71fa620f480780c302fa0d6c13640c380d22bcc51484b71fa620fc3c4875102aa2b1c0618aab066a0874aa28abb13ee0c840398b3e818701a45798a29096e0c9c1294079a97e2aac514807515fe030c583832700f1030e06194bf15561d440348af30766152c8848813125a0ccc57c8ac706fa2aea061d4bf15561d440348af3145201d457f84b703e2549ca7883191576030c583854b07e624b48d78ac7055a501466c87d90252069a061c31900ea2bfc03cc06915e628a40aa927280eb01d456b80792a9a2c1203cd139160e28a40348af30eae4714868850f0a72044c57c8133087a1a0c40c4075908644e4583811300f201d457c4079945201a4579856522ca27dc0e78aec80eb28a40348af30db201e41a04069945201a44fb80c3160a04c457f81f1261a21043be832d0d4501a60618b0502622bfc0f8807500d207548848b0712b20982034c0c3026201a455d8b0510022bfa034c00101862c140988aff00ea008c0b2930d10764054406817702a62bb40b78a9701ce01a40a8417780020a2c54b816f2a322bb20b7d0e710da445c1c6821f04a2529498c415380024aecaa18399126a4d82061c0750262054c57f816f15ae52fc0ea8aab2212030c583416f82622bfc0a98ad7099a07c403a89f7297e2aac061830f160e05dc409856d0a222be20a9c7510aa504c6a7780750eae42dc81484d5026227dc0ea92b882632c1c582868315ae25642174075822601d4583813115560d741014131826240ec03a8b0702260cbc19a8abb27de2c12098caff022601d4583852f03d202042618133107e20f43c4881b201e421c56381311556513c061816f202e2c1456b8abb0876135c7e14131822604cc10e8abb06420a6a03ac11303d201d4555813102a61d1419a95a710f61b3c57f89f70952135c8b9852904e2074c2b6415385f62bfc5828131022607a409984c906f22aec39181530f0a1e1c3e9900f26a20a4c89c8ae5173e088454b828b039627dc18e8ac686f30bec57f80752a4a2aaa18ec11302fa515489c82f685f72c1403a8aab0226133c0998893107e1e240a98abb065e526418889f682a70c9414d41318d562aec34f8b05064a054c08981e902622bfc89c8ae5173e04cc264892b0e461e1c3c58221201e1df454b828b13ee01cc17b90e3035104c6582832502a62fbc9ce4075864e044c03a8aff09860ad40a28131088e0c741998abb02a60a6c9ce878504061c5c3e9935905f50c7615a837880eb0ad41c48abb063a111c0a28113026244e4a7781d515ae27dc068808700ea0bdc5c44389856a40ec1998379960a1a241744357a2d246c4071430f864e28a217bc0b115c909361fb862d110d092e1e6807f07a10736010801103f600044a341bf9f720f0468a41b59b92361a0c9d063215e18b20afc5bb1841051e8d18ae6824349fc17b411ba4fe0faa087c1f7031a1a1c00181be81db09c40e887e0819f096c38d83b8817b355c24b40038092000ca5f815f23b606ec16e400382be15e401181bb035e06d400180bd013623e4090849905ce0f545248ef8817b012400191db0012046c0af8579004606bc0da8f2d06ae1afc03183d5149251f2001c04902be15e401181bb035e06d400182e7017a141c1bc809b0e560d5c1ea84cb1df102f60af8579037602f45249412817b000c05e81b5035e0b9c197800902be15e40dd806d07aa0f1c7cb8192817b06d40d782e702be008c05e81d506ae0f52001c1b500922414076810302be15e419b82eb036a012448281cd115a000c95480230376033c1c484631ed903b60af8579066e0bac0da81af05ce012448281cd115a000c9548023037645fc7b687d104fa4c2c1ea8424819f1f4428a8f568007057c02480ed1a52033c1e380ed051e0e7c02492a902be) (ReplayFast.packedGroup 6 0x73e74e8f59047a38420e5c16d19b611c46da41c98f76287a0d5c0250e6d01a60348b8e83531b449c882b71559069e0229279032906763ef816d1299066643a93591cee0b6468440338066084a0c9c27b2225060e0c181931aa20b5c5d0419385aa0b645e741839a4612b416d8bc082ff0064008819482ef0ad48f3417183320b9a0afcbc7187a37645cc41318b663b7a091cc35185d0486197846a823744cc0e8807302e1042626c8dd519c902fe39e852b120d028638a871d0cb901ee012823a80db49a4a1b402580f6009489c80a1240e01b40af807b004a42dc05f902909aa04247a980e105220e9c19994dd08b5042605f815f00f601b40508025216e03440438109077e0a4413f856a817f01ec01290b702be03440509207113a01b40ff902929ba0a4405f814520d60cbc22d88bb01c23d4c42840bf810e02fc8b98bb8817f412ca1c80be804b01ec8e280a100f6009431688cb02be01b404381090326151c19a8145165900960af806d014201ec316884302360cbca4e80870212048493c8024824301ec050806d0c5a210c8e2853902be046c0438109027650e4596411b810e05149cc82008143057c036817f00f61d4c0ff828d02461dcc48782050d5a028409090b721963cf4908811a824301ec3a981ff051a048c098812082470bfc6dc412180f647143a9828d0ee6243c0ff81230e0a53749ed8120824702840af80d100da01ec146930b0ea647140708acd0ee6243c08481ff241608b47ca832f258235e49198a9e82371bcc44240a180f640a403f812300f64404050828d026207fc30d82050d5a40a403f85390212188c08d8455165904c693c81452a4a08aa050d1c500f701b40af8087026205dc0af829104fe09f41b6836f0142042418c9173185a256419a833307924bf4852807b0d3104c6036813082ff021c091417782be01b40438663021245cc89d8177097e30a20bbc4e506661374146836d1c4905ce2ab92390bf505be001814482bf00740ea4153a06e21043be81f31fde091c95b415186ba081a08ec3910da100ae884802b023a0a44199815108a601ea0a8c11d026311dc091c1092275047608e89851302002410a80872a761c440cd86f506da0d54aab9005001630bc5cb8c0906a2307a08ec11d245a1d1491892bd130a1c4437181b70ebe54f4a9d87110a1e26140e384a907660f1c0948745246242dc4568fa12aae222c8028a1f16464e1c587411d930a1b948848333297e2f6c015871112c20db42a5874524620a44543811d1cc60a740138aa1153e177c3e7402b804600ac71181308057008c111870f1bd2021c0158f9118321984a58836d07c6252c0e48495024504c6a57861f0c320e5a091cd550c462b32082d1ed0cc903c654182e881d30db41e440e7801e0064112876081c30ec40678087182d033e38183b103aa03841bf80ce81c7221c205900481c30ec460b81d5021603843a7837281c30ec40ea903b019f0ec42728702818716641548266817f04ec19b406d803a01b2040d065047501e63a894d6809f01140ca893309d1007e5d08479179d0076000828f003e013c00e87250e56057c05f404f8002013c2dd80c2809f000400e823b00f20a3c00f858f20c6527402786290bea0f4407080cf250e426c20d8081179a1542070c00107a2038418a934e81c3013c00084170a7243645c886ea819f0004061c01d017f0a2c9ca4081800253bc0fe8de680f30074aa3404f851e18b400fd499003b00041478109003e013c0fd8079240e227411381f501d20a2c28f801d20124ff45408df680f30fe420a801f044e4fac0ce404f851e007c027889d0212204c1fc8227000647dc0fa931b089237da027c00128ad007e000828f0c5a013c95d801e809f0a3c316804f082e0fe2027c00107a2013c084828b07f9013e03c828f0c5a04242878233009e163c831867303f60fe420a801f0206433407880bf020901e628791c50a4501d60118f7280d32e2c12182411739009e01380812b4e01e45148133033601d40a2806913ee034417b8c5480d32aac013808100f2066c51493c103aa0c9c2234027810201e40cd806915e628a40aa8aff0186033c5558327004e111c3c283330fa60a2c55d89c7152d033e06181230101030e57f807515ca01e42998a29026601a457984b103d2066c4fb82f70ada20f4420900f0efa3ffc0d4408180ea2b9403c8533145204cc0f4806915e60554582808115fe2fbc071939d27e220f418c83251556403c55d821d158e05f484381a9160e52644fb4081960a28a40348af30d2601e409984b103d205540408fe302e610f43c68af910fe26f41074081865a28a203cca2900d22bcc0898079160a52fc5558081160e42dc1d9881322122bfc57c8333157612dc0aa80271fc20e0a040c11300f22c14a5f8aab14520c9c514811300f22c14a5f8aab00ea2b940348af302aa020456b829503de0c5c4fb4081810228a40898079160a52fc555813700d22bcc93a8aff0d1641a43a884d92782332c4fb8af903de1b6421e8073102d020603a853115c901e6089808100f22bfc3ab831925710206089807915fe0bd4089807915fe42dc5838af90d06044c03c8aff01021d5c24f8abb216e2c1c39c806915e628a425e91a910fe20a41c1408180f22bfc85b8b070e7201a45798a29097a1a4c55580e110fe)) (q (ReplayFast.packedGroup 6 0xee01d83b102b500ee0418127033200ec00b9539267e090c99b403b810606640938655002e00ec9ea838b0ff21eb40fe82051b86363c308858308fe178a102c2cd244d07f66e08ea1059608a2041c28d024e0a3c32a819903fa081410680172046102404180310fea215c7ea83e102b23924716823d1bc5020e14783b1010508360fe820b824e345c146903b0476175c272420583fa049c7518f650eaa19941028363047a385a102c12714d507f60fe8fa900a107f67d48199002e102401d8009051a19548a1803703f217ac0e5861083f3341423c8e4c83cf01140ca4083810603820cfcfa918aa142c00b419d808a082a0ccc199033a32dc0148cbb0332323c1218c6902b208f463c419983323a5c6344199997e06640f38c55033e21420f3c479002d067665f846d002d05b6093862c829b08144a881e4824f049c03f816d029a03820b6c14d07a20094147873708be06640b692471ea506660fe8cba82db00940a681e707a21cdc86e85bb0432003c33180230cc2186c5bc823b20760a34664833109c90536093807f24920f8a093c12724b201ea093c127004a0534178828f272505360128392824f0a3c0128cce805f24fc017410d88f211846a3410382064d6418f8198820717fc691401f803e040c0868245014d04360868c15175611c4606401f803e00a409383dd014e33dc1b1805b11e605342e6901d1f2e1b340ce8333155a17842ee9249163200041b7873509ee4104486414d80520f3423b40a79ef205b4ab0401f843e007c0a680a719e207e411c820d1a6d04c637c8130841b11c47bc41f9847208dc0148c1083974d4c23c8a88829b05b400f8239046e087c0a680a7843e029a0a6cf79005205340da410d82da272200fc10d020600a400f823f1b62040c014801f047e087c0da81030052007c11f8b64821b388468c410383960c6c6d6401f803e2f0a07cc03b252d03ae98580b4817302e46174085a1562fc2030c3691a4501562a78f430aad005613a844e800b0014829828b261600540ef81e30206057494c913a800b00149238015000a008c829829104fa1d8c94c9478800b00148298fa9002a0154517829080ab0dbc012828d00aa52fc456901314f50156012802309be122c5fa85bd0cca502c9548642802b00140fb8055000606bca93801503c901560fb800520a6043401180550ea21d2c3aa836f002a0794474932f031201845e98f2c80c34a641268061010a03e4831855d053101862108921041a2ba202ac1f711ae0bcc02a94bf00c2009419986c7115a306c16181e5265e063421090f5214a268a030d52700ab4ae40fb8023000a009400a857f03ca4cbc0c4818d09ca137c1d0888708423cb44538b271ec5005624984de800b414c0fc8757093a001446b903b238a210c8658e95004a06c499788331836124c1828309065e0ccc28288ad052243d487b8220800b078c0ef81f90eae0bcc829903b0006018402a80052a324f046f3815d115e424419b85c900290186421903b000600943ab90cb00c2083c14880eb01e6375c1f78221a00a4aca107d03b004a1d5c030820f29be4b3c332420f89a61412042c3b1010a40ec2724085876208ec022808500ba0382087c623019b007401280cc80af10b41fa4019832a016402b801908ee0004832937d050e2934087872f1f7e1282103c47700024a42101cc2f1e562fea100cbad1a9a091c68c41fd991e091c5cb41f58b66084a0e6d0d71ec9070e72482391bc50696148826325460732082cbfb048e3b22045d47f28f62f5c11e8c2c80cf0bfc1b6836f1b71014e3aa8104802f014c6d480171c6e3bf403382450486524c6048e8f04ee4764a83808b00520ccc19782ff079a48cc87e406780a636a477e8067048a3022033c06700a61d543328d652925019e77e80531b5200941218e8e8073007407c401780a636a400b8eff004a00e200bc0531b52005c01cce8f04863bf200bc067181200e400b8003034d00e675a803900a636a464f838119623eac3d28fd71e01019e0298da9048a3bf201ec28f004d005e77e80171812014c1228da8802f34bc00b803900a636a401e85b31d6a0b5410987a51f5632c464f85eb04aa09a403340fb80ba0652033c0530052524c84586b8802f014c6d48d2f007a00e42d98e8f059e084c3d28fab1962412464f8ee91d6a041c697806703360694303801680cf014c6d48d2f007a0b3c1af821280730ce403380fb0072070c77b8fd100a60bc20e1cf0108ca34ba01cc039193e012407d8e8f00a636a41208235181209bc70140fb80ce00e464f92a71a5e3c04033833908ca3bdc7e8832f23d5019e733833b1d6900e6780833900a636a40e18d2f03ea399c08c803905c20ac42c9858b1d6a180c16b86f9155e0dbc37b403983ea399c0298da9007202a42f585b30c062db474782d1042640cc3d287a90f4e1d6c42f885711123bec75a833d0df2521431d80670cd203ec77b40678d621acc35b806683eb014c6d495551d6903ee3b394391dd2401407d41c380a636a475a923f0f521fa416d86f906c9023604687bd25b9014e77e80531d1e070c604823d02b2380a0e1c0531d1e091c77e4053804a00247d48eff042a201c10b8d2f1e02327c00880130b12162c75a81c300a611943848ee91dee4b4496d4051804a01446a784791ed1074e4469175206d) (q (ReplayFast.packedGroup 6 0x7429f812720c608140c8905b089a009417681a2840b007429f8127293a081411a80dd02b6434c914423580f6081600e853f024e418c82a8411004a137c4c0850d03ae1d441b941ab804a0bc20c8c01d0822430c29f8127293a009400980210036064410285bb0e56068c36b8a388353049c012811c8347068c012807f21ba1cda0d1c025047600940d192590351068e0d58235055e0aac0938025003a068c8314235804a073411d41ab81ca049cab980388347068480340e5804a08ec06ec02500fe0832066d0812375007606e807f017605b401280cd02da06ac9438199004a007488481fb02262a240d18fb4803b009407283b3003a07ea06ec16d01ba066401286d122124e44115c22b15cd037601280cda212034205dc1270c5a049c06640418082005a04ec36b01ba093a017c279013a25fc0174077943e01cc05d402393c62e0a006c00d00ed0066011801884670034586422d801a10e208ec00d023900ae006802a81030034040422b801a1172114c00d24d9089e00692b2805b003401641bd801a06f210dc00d043508260068208844b00341774223801a1492110c00d0861087e006839e841f0034185420d801a333a105c00d100508160119136840300349c941fd80462eca0c8c023032107ee0068f5283f3003484e41f5801a3f3a0eac00d112d002e006800a839f003493441cd801a41020e5c00d2a09032e00680ca839300348b941c3801a48620d2c0230ec5067e00694ca82d70034a05416180464e5a0aec0230b41034600680d082b70034148414d801a27ea0a3c00d13c904c600689f4824700344e9411f801a27e208bc00d13cd043600689e8821700344f74107801a27aa082c00d140103ee0068a0281f3003450340f7801a27c2067c00d1409031e00689fe817700344f640b9801a2822049c4dd047502467c492b8810f36541228eb0802b0eac4b286ef11ce0052000c001010d00c61bb907f0061022e13b8773065e0db41b7828325e20532041ca49153e2b0456a8ad91fda2b4a036c47b047501860a2806080a30094a3c403d8a4615445e4400d807a003400482170b1202dc0cf8fa9004a005c8118023051e03dc14581d5034a0ec402881f9081203e201ec00d000201b489d401d95121c24a37400d80021cdc147828b023e00f400e800d01220a3c3168093065a551c0a3403d81223ecc94e858705165514aa3872702c20c8a00ec00d0122000400e816b04020074000804d2532020c90d8091048e3d4200ec001003a0fdc617808b19522f8c01e8fb317f630c422c8be8807b00740008c2f0bd600f400b902307ee2eb4aae87f510ae2fec81a8c30803b0a3ca4c801d0b7600f404880011fe24374a2490d902ba2ef44ce8104807b00f404883b1019e00041e281fb0516409c98582150172551c27040b9a94a02e201ec3b10122033c01e8ded074e02e603c8322807b00f40008091001a161c94e8a8902d610a2006d499001a005c000828f0176072431680b88177003405d8017000203ec063944921b2057494c81ca81f7000411d84a9001a00f4145903b144e044c2d18a14801b5264048800d017600040458105051622d49858cc9043a0f444ce40eb87ce11e49eb40bb80021cda049c00102450246000808b2a8e087c7508deb00020a3c1458f4712b1000600081d52a8e40eca4c80bb012203ec049828b01d5024e8cb8093016903ee000804705f21f34397951081770244000810b0516476405a82f9057654440ee872f1fb613940e74091812200f414591d90176177c1918ea081770004083810b051e02d492c82bb0b6e24540718b371ec90246000803d1bda038456c85dd1d420cb450e408380462f344cf8f2680db0a2c7a381d480cb00244884063820e01b2021c04301f5014e03187ee80830434abe403b82de258201ac28d0106010401a80830076005c02984671eb100ee09387550cca00d4764836d01060a3c7af803b185a0194586832f1f5a44ea032c0350106370416b8f668083005c01a8dc10e6e01040e6403b851e045c01d4053806a0a3c014913b185a4c2c1e891728083010c0294035806a010403240538106049c3aa866506c602d4014815b29da0652020c017006a010405d809100a607f409386550eaa19941b181c30bd623041fb8610817702ec00b8035010609142018473185502ee69380830176024401a81fd024e16b432a896103ea1eac3d387f710ae005c1c5851d07ee083400b8a4108f23cea048c053026203841d881fd29ce4dd42f58090826303841d8803529ce4d4c16b946e812300d400b804103fa19549a9813128dd014e09380910132014a048c03500cb073400b40358106049c0328199006a54e400b4035802e020c6cd812700ca00ec5e281fd0b5a19541e180350fea215c2c08dc480cb020c1028065041602445e2420b851e40e40dc81b305cd019610580831b1e3f9c032420d8eaa3aca048c127010608fc6b7952d0106049ca48828f0c8e4f1c0338d7d1b0a0d3c0488d9a840b020c6df8083208e005a0fec083024e07f46e1408388be020a0fec017039a049c0fe8fe721ad07f60938560839b073401d808308050736041803b051a06640e681fd01c1073609381cd0812406c8a341fda61644ea01dc03b051e07f40438029272507f6093808300761d543328363002e00a48b7846f25e5) (ReplayFast.packedGroup 6 0xb400a8521005a321c00a80378da200a41788aac806b1774096402d802e005474e83ab08da119c0ce8eac8053005401b802902b2069c1d580a7047a33da014c037008e08642c4815902fe07340ca81ab01de083c02c81f715e1005603f8029006a016c00a92ad0b1600b420e842102b207346958386805b00540ac8015255a1624023802d006a016c01481ab039a11ec07781f7007e083a00ac029002a02d202dc07f009e0674210401580b6079c03f80351fce108420e81ab04fa00a41e59197013e03743ab837120e6417c19185930029037601a817f00fe255c210841d00520f2c44c903b20e5027e03f8029006a0f2c26b817f03561d448cb809f016a016c7f3836312ae439204fc751039a3f7c0ac9453297e2eec0d38386813b09a40d54035805200d400ec74b221240ec00e403591820f2c0d59197013a00d48e2819b2a4e287c0d381bf022604cc6a5409d918240ec0ce81728137009c5158a270bba07cc04e402181ba07dc3a58813024e48b40e3910d014643d412b80110042026c04f936903fa22b41cc849f1211064601281908367465c0d5417b8a8a05ea0d6c5df004d06a60898139162500d601a824c804f00d401341a1806a2fba09ac0350269066e01a8226816700d40594189806a25620b8c035166d058601a91a282b700d45a0414f806a2cba09fc5230aa20e92090c2bf1ced03fe5ee86f901f7361c5ef81b481f3036c07f40cf994a0482011c0230511031e8a28bfa8087010c1e640b9806a031c05c94a5065e033c7e5800f02ca0f5c1e884d717224c2c13e801714d61cdc204840505c606645ae897f01a1033e1978fcb294a003c0b286ab22423f9c1b19439110e3d0c0a7405f865e3f2c15094a502ca1aac0fb813f00be07940c4818d14fa44d40b040c7865e2494272820c8173529419780b9018e033c0b28017143e01cc37a814f01f206fca5f80fa829f155c91c81f703ca09f40ad40fb8a4e11d45a58125169903e674f8c2b048605646df40cf818e287c03994a5056a033600b8c2d000205641d891d0818f02e41978fcb0526087407d80c7143e07c406694bf277e044a066c1f101f2088c13040b9865e033406780fb0172442450f81130416039429480f904460cb426785e4819b05940a78b4f16a605c40cd8b45143e037c0398169019a2d54254957283373fcc5aa8169143d05c65a98b4f0e8607cc59d94ad12322c2c5a29197071a250c50f414f8e960cbc884801c824b132439f85dd065a0c443c5878d10ce21fc361871f07e102ae18c801e813b2c749a3871f03c1014625a8693090e0744028408d8a5e40dc41e8871201e20ec3ee88470e7a0d9c8ea914902fa06b436d87e301561c04335814f013a023414040818246049408f84c9026605c41978117006a009c2ee808082e3048c092811f099204cc0f48319033605140a38035004e1cfc0bc85dd27e207240c38d5d01ee134c09841258246066c19a8145028e054408ec0e50299023606d808c82070344058c0b1033103960728125037204744cb40e5866a06a4072898513020db449294b91d0248b495e86e50e221d143ed8103061a049c0a2802912f20f3a081c103035203944c2898106da52e4740922d257a136437487110e8a1f6c0f681710342049c02082a508a2287c58f8b2316422c441049254834306a43a280e50fb61c4491692bd130a260437494b91d020db40f6817109b208120b8c1a1028a2ee40e6817f02e106860d081b305ce2ee20f6c1a901ca2614a5c8e8103da085410d81a10289086e1db82451bf507b60d480e5245a4af426c81ed040b10743b741ed820606a40728985297248b495e86e90e8a1f6c093892509521462081c1a901ca24945ed898529723a0491692bd0e22040c0a281c1854a001600283d0835306a44928bdb005605140008e5d045a09ac00b417b82f6044a0dec0dd0afd06e60728996835700d40ad4149800605220d0c0dd078d064681d800e824f0374a9d410fa052003a072d54d001d037685b800e8037006c0e040b380020892040c32505bd007600e8fc080f706e40de4075a6a62a2416c946e807321ac1f8400f801e01ec03a812709ae00e203ac07b004a0dfc03a81130102024e0f681eb0261020600d807514da049c013860301022b5456c8adb0d060212040c07b003601d453684a9024e180c0408a3516022c0c3418f668103009c2ef945c80f701d401280810346009403d925905e101d60d194bf00ea039406e4075824e009410d823a8037009482b81db003a1d2c31281a1001e01d4a8e801a801f068c00781270126263c2dd93cf293a18a42fa80b302b63ebc80f40b38496003c92c84dd00f5014614b895a801f024c0939063021e137ca5f81ab022a00940598093021e137c0938981001e52fc2a89453003a49e494d8051079608a4a5440518ea24394028410f8166009436880e5824e00e2059c00f089213740598a3f01ba009465985f08167024c00794bf0aa20b72049c01d021e024c26f80e481270074312861d004a0ed200dc127004a02ca007c01d024e00940ad800f21a602ca007c025001e0374049400f824e52740ad8191003a434c1029229219e049c0ad90d3293a01fc093815b004a106c125865722820ebc007801b041e073a102c127293a17d43149229049616ec03f909100a1064610280131f0a)))) (q (q (ReplayFast.packedGroup 6 0xa8c05b903b043a3fc42c58589009600f41ef94bf25721c940d5918b0cfe25fc0b184de805f014c0178039010a0bd401dc1c3008100e606c8039066a00ec0624039805e137c01e402f81b2014c1ef818b007200f426984d7005e031419b925102020a9c0d5848d00c500be01e803909a60364012805307be07dc0d58063296e0324060815d11d200bc0c780ee80c706ac069803d03860754031854c80a7034402981f900721b7c01e84d30083112c02040538356073c0fc803d00a60364031c36d06de02fa029c03d0072005406985230aa2284201cc1ab00720f7c029806308aa0102031c07b03aa1fbc89d4053807a01ec0fb80c90182021426e815d145e23a201cc0d100c6434c01c8faf0826471406883f7007a014c069913b0e6e3e5c80e821d1116043c92881c90199018e01e80392062014c89d4039a32e02a406980270226038456d8107159e07ac31c918701be2b5407e80470efe00e456c4053802a018a01ec07d00a6065c0c580d3012e460c81481cb007901f6029818b00fa073c3f7407d81a6014c0c5809703ae07740fa81cb03be06ac03e872d06920a2406d843701123e5a06dc05303be062c0eb81dd03ea034404b9183039608ec069807d0e5a0d240d5828901b61cac81483f7020633f4044c21d0111043e06280270226148c162835d0bba2c22081d03124a23f6c0c2905c81b70cd4044d251018901f60298197012e01f40d581df0316073c8c1823b0046194496980d1021e375420c407d80a6062c04b918306de08ea029c053047601f40fb82e680fb01b4029c07d0206014c0ed81e303ea40a406d80d324ae049203ec0b700a601f404492a7069901f606d8101018a4eec1978053039e07e40d5836d03ca059c03e925706a61cac39682891f2e209a03ec05303f2073c06d8101018a0cbc1b681e502ce0dbc0d5813b2052034c37d92030326097403e849b086e1efc092c6c5027d040615a9251066e0c04242405380a60402081c2790355014e0fb82e70206014c004913a8207040419780b700062512080c0c5016e000c4b040db8ea2036c19a810103ee040c8339198820706ac0b78215018a480c13c81408203036c19a816f042a07e419a80c50ea20fea06dc751257201b206cc99305e20312069c6e90e9600fc007870a817f495c3788197240609e439a88b3135e079205ac027161205a458140af843a0312056c03f01e102160c5849d05c900ae0138123020600ac5138085008e28aa042c02b144e00fc516860b260e218c438873b05ea552451286d90d061bfa015c123005622fc46180af015a04940f983f7016a28b4798860b08ae02143ce945b107e21042d4871f0c6e18d43ea877d0bba01bc51594bf29e2031450c91e10d02055c83040b5824a0ecc05a812303e615a407288131456289412c83db013628745108a4d0042485a05ac123024a07cc3a18a150c761e745168813144a144c88f402b824607cc1fb88bf005628b4798860b08ae11a441f883d142a2094405840f081a0f64069812708461c4c1c68399144602fc042879d03a2036406d85b50e3e18dc31a8489020201c405a4127824607cc0158a2d08ae2104433860b0e8640ac51040d387ee00ac7988a2d0c16048c0f98457107a202c20683d9081e20ec4068469142a15a40078a1d03323ebc0ea92ab1442400496283bd137100ae092812303e60ecc069802b143a096451540d3824a1d0c09180d30042289428992c7127a285406f8faf14410496091810387ee040a084d4b7035503b61ae8ec8818b0644084812501da00fc0238843164e2ab43418a3701da00fc0a78047155a051c00b80c524e20e145948b2b05662b6a092c0ed108600fc09a8f68821303b401f804701e103e63058c2e811b02340958272811b40dc41e900f03e60234097908681db2aa40a3802701da2ab40b48a1681db03b40898aa9004e1d0ca9394f1142e08cc18c910b153503b60a38aa9004e14a411980ed142d01be03780f8820b179c36c86dd1fb903ae0008bfa81bb10f424040d38042436a05ac37b016a0f944048769088a1e7a05ac44308824182058c0150001029e5f9809f805a0002040d0d3035501de1c68434808f40ec8e29029008e00fc03b85390a8e042419a814503fe1d5c26a83ad0081011e01f80770a72151c0848335028a000401f801701c234c4023826a80ff08b41ae822080ef553481486c7007e0cd48e28001001600940ff875700ee0bd403f8149016e02045d89003158a470411640818bfa3fd203fd00506aa43d203bc025028a1554068900509ea01da023c22d04420d7456d400b801600040138429159900a60148000807f44e4814803f216e0514023819101a203ac00b407794ea1d7400b404783fe00fc02384d900b7287c03b8aa115ce05e40134047807e42dc0a28113033e1d242be817b143e14ec023805b09aa2a240138b39024a041202dc11315122c4c59a8b3300b61e4c47e94391662077c82c405b83522cd415e8b32808f000400a9028807f064457b9139216e03448e2850f29ba1ba401f90292a4a40eca7784a9164a044c0588080807f039437486e50e5644e485b80d129ba0ad43a4803f25363bac87a8265200a40ec0d5817100163ea4134859e807f039409d943901a2066411581fb004e176c1db4037805200b41698029002a00fc0698036807f) (ReplayFast.packedGroup 6 0x11dc0218007000217ec0c680c50012466ca4b4007818a00240d5800502fe460c18c8335065e023c03584771b663b9c00f902900020fdc92d80270226003407a8ecf009e1dec2ee838b14562c043f881a12b62001c57a8fe9296e01f200fc009066a05fc8c1806b0002009c08980f50bba047c1158ae718e214b40b0803f160100160628335011e0cbc1eb8068800700040c481c9179500060c88005000208ec00182b5000a007c108800b0571000e01080c5000a000410894790356097c134800300bd0086002801f04220122002c021000a0ad4005804c800b0314047801f027600840d58269000a000c03d80548043008419a80848043022c1b7836d0356084413e827f0042000c017803c8043008403c81ab04ee023c134806300020844062832f00723e5c1e981c915b213240af408b8002084489d407b800201ea031c01f000208440d5826900c608ec024800300160ad4a3c827700bd018e1fb80010116000c02680c5066a0cbc0478069244e018a045c1ab04d20fdc042808f00ab0ad400091c7042236cc10992270f4a51c47d5808b00a902160628079004101f68538aee80d3009c0c4810715b2072450e8ab10e7e07bc262935680c725e4a38405f80020844034806300be2fca03cc01f05ae0482031c001048609045f39033188d017e000821100d2091475790331c5d007e0d5800100c6007c062836f0042017c03c89b104fe362203cd1c10189017e00f80c500420b5c031800104220bfc07d40218002031a00fc21100c6009418c81ab00020ad4170836d06de0cbc010827d04fe2cb4088801e80ab000402f824500a9018e00082110e6d00ce13c89e0804300041088db300661ea43f48bd500420d8419c91eb1659017e5c98c1325ba2f8202acf19010a329a000c055000202c41004057816200041a383450e6a079406a827b02d6109a02ac211016201f2026c21112c101061ad8062804752fc062401d8732010405c401b83e607c409140059a4e006c00283190046039400e843e8047001418c903b0036155ca9384df003b0c8c81d819d001600742ab8b9100bd001602b8023003601340d58057017601e40e3922d033a001402a407989be002c05d819d0aae06949978165004e01c401c800d09d601cc07c404d80160cd400d903b009a0394a938556809b0674005804d05c61cda026c0572076006c05d933707fe3f2c00e84ea8037015c04a903b00f2067425481ab0226024c026855101ca10fc3a59057296e0764043801b001a0c8c04c401b801603947e5932d05c6006a043c027144e28ac2198a20809b02540ce87370356015c869809724ae14fc04a8079033a04a40268fb30432161c93c8087060e0f42043d03b0952137c7e58323010d025e04a903b001e01e40ce800b04be51e40268fb3012e1544a918ca10285025e94d83e8812b015c011807906de002c19a929b004a015c26f80950a7e1c2c37281ab296e0fd420e4095801601e419a832f0632067425481290aa241f4043c027001a01c439d809b00e62fec891874680f3070402b405fa97e4cb48d585cd00bd016e039809a80af016c02b84dd00f2139202dc05709ca0cd40054057a076023c01f8adb033a00940e48202804303fc5ea400b810e0dbc0108145115a021c7d4816f004a002c00a80c5214a04641818421083a0f4404b81b7036215044df830100ae0792011c0230355008601c8145010e05bc012800b0252008401f84d309b22a0c17a91c527ae143c573828515bd008601c8145115a021c7d480250632002c00a80c5095204a401084d70d921b1c02d81310666039404b815b00e60b1a02dc0270e864e6c4928ab48043016c043802502de40140a2808702de009400580210129021e0a291090016028454180152532479c0438bf28147289c0988327013301cc5f9400b80160264050d5270289026600586c70d9205144568fa908ee03140e4892517f6269404bc835045d002e272803f0346000c8e281450a8e002c04aca8327ad023e04783b1000206b46164091876206b4000803b011f0ec40e4408da38235fa020c175150900ee52485ee8047008c26c8015007e210c81d806501e1008e26c803f03fe471401d80f3232e0e743288faf0736008c0f2903b1f7a234487b80410a7a03c2011c757014613f4395923b004640ea01dd1c50eae07fc01f84d309b205b401d801503360f4480280e31cc61e5c5df404189b2134c05282491dc215d414f864e8077134c3ab8003007603440fc86df008100eea9590d1007501c651680b5029901be420877d00de219c41d882d04b613bc06e80a10dba17b42ec85d30bbe01c41a540898bb2182432c4071887a144481b88410efa01bc433883b105a20343a18fef2262074c0a5902b00e2023c082825b09e2060492f4085a06638fa03ec0ab01b101ee20382450179018e0be873b0a5e1e54046405386de03a2027c1eb03d2048a025c02f122d012617682b9018900f60a080cf018900e60158a1e8007000c0b780c5043e00e408c82b680734a94001c1150006549c09e81ab035e127400181f7009203bc02781e5047636dc272402f807a00bc08a804903ee000ca938091093a06ec26f81ab0232499cac680ef01320574474402f805e3fc402582150b0e087401c81cf0b86072c065823106a602543968289035500e601782150276)) (q (ReplayFast.packedGroup 5 0x46ec420877d0e8601cc899816917e64a1406b832315de001401cc01d09bd00ae0e48ad9071e2872011c03d005200ec015814d0952008c0898fd3107a403c2978093024600e426b80f70266421c93a810d064202bc08b4039804e07242148106805700f4014803b013a12a40118113012600fc01391bb10761f7441f87d50e8600e401588c3117e28b4297804309ae288c0378a250102288431c9177256e4a140a98839047e46e41a18a19015e286a021c027039210a450e403f804e46ec420877d107e1e2401181130266046a01ec0b10e6d00ee513813100e602c45f98321065a2ae44928b00800f00a441b800680170ad4005401d803a0312019c927018900be07381aa8003000407a4021856a02ca00fc2b5273100660008dc080270004671400981e606aa002c6510355000e00284770012000c15a83c5001601d2004c005001200fc07281c9031200ea004c013000a002400182b515b64a640e4804b17f60d645604013800a0dbc00182b50632004c01f80e502260624ab687db0105004e002800306322b6c009804706660064254801f004e1cec15a835d00fe29bc53893551419007e00182b5000a018200cc013008e001456d836f03921b2c25986008027001456d8003022606240764009800200140e48bc4800f00046de40058006001415a8207000e0dbc0e680150052257c92883fb0012371c200902905d5001e002847b00060ad40028207002a00a41d88007001307340bf836f06da00a415a925107f60c0c19b830100ae0ac447d827b0185001e00082b50226001c02380e52732338c691835d0655001e000925b056a04e46748c4d19b6335c215801e800b00240028003056a0f5c0058007016e0db498b89170032475c2c582168013000c1eb80070e320ad40058e5c800f0f5c001800900060ad400383d6802309fc0d54009856a002c004400580060ad41eb800b000a00640088333038a0f3a008c003000a0ad41eb800b002200642548021002606aa010c003056a02b2009c2b506da0cdc10b8807022600cc2c58013009e234415880872ada0544038401f881250ca00cc2c100324d6473b82d9067e08fc5d2401997f608fc20f8dfe8023004494a800280230014001800980022f54046818301f608fc16c8cd4800b000c15a83d700160db400292510582262c18283331e8e0ad413e81e5100e009c0898011002617741ca8a2b02a22c22003c00b24a20016033827d04fe014a001c0c5000a02c419a80090006001406280b100c9001600080c5001206ac1b6836f066a00140e68007008a079c077805900ba069c15281bd258600646e88d9f1ba61be40384007800a) (q (ReplayFast.packedGroup 4 0x9c00084a9002a028c0f991bb107e21043c4877d001204dc08d4011800e003c0008003004200040e480a7064e00260728a2c800f003c00380130012000c00880008013003c00184a9000e0022009c007001e009c000808f15b2000c005c3290069001e00780010006549c089835d0026001c005801f1a45004e000800f0006549c089835d039203aa006c001001a004611d8177005900362548009800205dc02d80a6800f55cc11d91e1005900060008005804a000a000d03b004e002411d8029000a0394884806d0226069c00086c50bba3c8400940058012003411d820d000e01c4008811f0246133c00240118052009c0088a2b0bba0062008c027013e0c8c0578169126e24ec564804102264ae4393802f03ce00da003c23b041a1d443698006801b002411d8a27013e0c841968ab92ae62c02004c027095200ec00480e520ae0244058801b0056076c00b811f001a10cc019810b002200e200bc01b002e009c3a1807302d24a14a0d8aee802f506c0434009807612a401e80230122005c0838005804e047c2ee87430246006c006832d0866042c0028009003a06cc03b80f6802f02440148027095246ec420886703e601c4044802b007e28ac45f80870bba4c1c1f881b302121af43028a230c6e0e3400b867d0062014201fc0270952) (ReplayFast.packedGroup 2 0x52076003c00180070262009c0008009029a4424089800b023e0ca42ee81868017001c08e8009800e009c00080090016047a004c007013a04c4000875100261b4c549812302aa0c9c9394007801e000c003800d0021001e00780030da200440078003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32106 : (runProg 6 (evenMask 217) (s32106,get4 s32106 0) p32106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h40 h42 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4859,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1933,(R (R Z6836 u94 94) u116 116),Z1933,Z1933⟩,⟨(R u113 Z2745 113),(R Z7354 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3864,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1165 88),Z5186,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2210,Z6930,Z2210,Z2210⟩,⟨Z2972,(R (R Z7631 u116 116) u122 122),Z2972,Z2972⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4172,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1370,(R (R Z5413 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2340,(R Z7072 u98 98),Z2340,Z2340⟩,⟨Z3200,(R (R (R (R Z7753 u40 40) u98 98) u104 104) u122 122),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z631 15),Z4504,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6647 u40 40) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2510 49),(R Z7216 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,(R (R Z7852 u116 116) u122 122),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z922 20),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z6860 u116 116),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2791,(R Z7391 u122 122),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z237 65),Z3980,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1264,(R (R Z5331 u22 22) u86 86),Z1264,Z1264⟩,⟨Z2237,(R Z6995 u98 98),Z2237,Z2237⟩,⟨(R u127 Z3051 127),(R (R (R Z7670 u40 40) u104 104) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4279 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1402 20),Z5554,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2357,(R (R Z7118 u94 94) u98 98),Z2357,Z2357⟩,⟨(R u63 Z3245 63),(R (R Z7777 u40 40) u104 104),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z688,Z4612,Z688,Z688⟩,⟨Z1800,Z6731,Z1800,Z1800⟩,⟨(R u113 Z2538 113),(R Z7244 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z984 20),(R Z5017 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u42 Z2089 42),(R Z6878 u116 116),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z2834 127),(R Z7451 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z282,(R (R (R Z4058 u22 22) u76 76) u86 86),Z282,Z282⟩,⟨Z1294,(R (R Z5353 u22 22) u86 86),Z1294,Z1294⟩,⟨(R u42 Z2254 42),Z7023,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3095,(R (R Z7702 u94 94) u116 116),Z3095,Z3095⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4311 u22 22) u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1470,Z5784,Z1470,Z1470⟩,⟨Z2383,Z7148,Z2383,Z2383⟩,⟨(R u63 Z3270 63),(R Z7807 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4708,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1833,(R Z6753 u94 94),Z1833,Z1833⟩,⟨(R u49 Z2598 49),(R (R (R Z7275 u40 40) u104 104) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),(R (R Z5085 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2144 42),Z6901,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u88 Z2889 88),(R (R Z7585 u94 94) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4106 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1317,(R (R Z5385 u22 22) u86 86),Z1317,Z1317⟩,⟨(R (R Z2292 u76 76) u106 106),Z7047,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3140 63),(R Z7736 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4400,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1522 u22 22) u32 32),(R (R Z6143 u40 40) u104 104),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7167 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3321,(R (R Z7828 u40 40) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z750 79),Z4765,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1894,(R Z6783 u98 98),Z1894,Z1894⟩,⟨(R u20 Z2667 20),(R Z7297 u98 98),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4875,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1943,(R (R (R Z6841 u40 40) u98 98) u104 104),Z1943,Z1943⟩,⟨Z2764,(R (R Z7359 u98 98) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3875,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1181 u95 95),Z5190,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2215,(R Z6961 u98 98),Z2215,Z2215⟩,⟨(R u42 Z2981 42),(R Z7639 u94 94),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u88 Z393 88),Z4188,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1377,(R (R Z5417 u22 22) u86 86),Z1377,Z1377⟩,⟨Z2344,(R Z7097 u98 98),Z2344,Z2344⟩,⟨(R Z3224 u122 122),(R Z7757 u98 98),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4568,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u42 Z1730 42),Z6713,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2526 113),(R Z7224 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,(R (R (R Z4949 u22 22) u76 76) u86 86),Z962,Z962⟩,⟨(R Z2002 u40 40),(R (R Z6864 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2801 u86 86),(R (R Z7396 u116 116) u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z247,Z3996,Z247,Z247⟩,⟨Z1274,(R (R Z5336 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2242,(R Z6999 u98 98),Z2242,Z2242⟩,⟨(R u127 Z3062 127),(R Z7679 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,(R (R Z4292 u22 22) u86 86),Z459,Z459⟩,⟨(R u20 Z1409 20),Z5565,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u42 Z2361 42),(R (R Z7125 u94 94) u116 116),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3250 127),(R Z7788 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z693,Z4632,Z693,Z693⟩,⟨Z1813,(R Z6737 u94 94),Z1813,Z1813⟩,⟨(R u49 Z2543 49),(R (R (R Z7250 u40 40) u98 98) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z5045 u76 76),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R Z2130 u106 106),(R (R Z6882 u116 116) u122 122),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2846 127),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z291,(R Z4068 u76 76),Z291,Z291⟩,⟨Z1298,(R (R Z5361 u22 22) u86 86),Z1298,Z1298⟩,⟨(R u42 Z2258 42),(R Z7030 u122 122),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3116,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z3116,Z3116⟩⟩,⟨⟨(R Z510 u106 106),Z4336,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1492,Z5810,Z1492,Z1492⟩,⟨Z2390,(R (R Z7153 u40 40) u104 104),Z2390,Z2390⟩,⟨(R u127 Z3293 127),(R (R Z7816 u116 116) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4720,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1843 u40 40),Z6760,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2634 113),Z7279,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3553⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z1129,Z5107,Z1129,Z1129⟩,⟨(R u42 Z2148 42),(R (R Z6910 u40 40) u104 104),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u49 Z2920 49),(R Z7592 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4116 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5389 u22 22) u86 86),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2300,Z7051,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R (R (R Z7741 u40 40) u98 98) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z569,Z4422,Z569,Z569⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6423 u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,Z7175,Z2454,Z2454⟩,⟨Z3326,(R (R (R Z7832 u40 40) u104 104) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4787 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1901,(R (R Z6811 u40 40) u104 104),Z1901,Z1901⟩,⟨(R u49 Z2706 49),(R Z7333 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z4917 u76 76),Z864,Z864⟩,⟨Z1958,(R (R Z6845 u98 98) u116 116),Z1958,Z1958⟩,⟨(R Z2776 u22 22),(R (R Z7378 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z212 1),Z3881,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5319 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2223,Z6976,Z2223,Z2223⟩,⟨(R u63 Z3023 63),(R Z7646 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4262 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1389 u95 95),Z5523,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u42 Z2349 42),Z7102,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R (R Z3228 u94 94) u122 122),(R (R Z7762 u98 98) u122 122),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4580,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1782,(R Z6720 u94 94),Z1782,Z1782⟩,⟨(R u113 Z2530 113),Z7233,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z4969 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2024 u104 104),(R (R (R Z6868 u40 40) u104 104) u122 122),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2805 u86 86),(R (R Z7441 u94 94) u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z262,Z4020,Z262,Z262⟩,⟨Z1286,(R (R Z5342 u22 22) u86 86),Z1286,Z1286⟩,⟨(R u42 Z2246 42),Z7014,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3075,(R (R Z7686 u116 116) u122 122),Z3075,Z3075⟩⟩,⟨⟨Z471,(R (R Z4300 u22 22) u86 86),Z471,Z471⟩,⟨Z1424,Z5663,Z1424,Z1424⟩,⟨(R u42 Z2365 42),(R Z7131 u98 98),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3258 127),(R (R Z7797 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,Z4648,Z704,Z704⟩,⟨Z1818,Z6743,Z1818,Z1818⟩,⟨(R u49 Z2547 49),(R (R Z7254 u98 98) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R (R Z5074 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2135,(R Z6891 u98 98),Z2135,Z2135⟩,⟨(R u127 Z2852 127),(R Z7478 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4082 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1303,(R (R Z5376 u22 22) u86 86),Z1303,Z1303⟩,⟨Z2262,(R (R Z7035 u116 116) u122 122),Z2262,Z2262⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7722 u94 94) u122 122),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z517 15),Z4356,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5814,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2397 u106 106),(R (R (R Z7157 u40 40) u104 104) u122 122),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4733 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z6764,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2652,Z7285,Z2652,Z2652⟩,Z3563⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3847,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R Z1151 u24 24),Z5153,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2152 42),Z6915,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u113 Z2952 113),(R (R Z7613 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4132,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5404 u22 22) u86 86),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2318,(R Z7058 u98 98),Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R (R Z7745 u98 98) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z587,Z4456,Z587,Z587⟩,⟨(R u96 (R u88 Z1652 88) 96),(R (R (R Z6544 u40 40) u98 98) u104 104),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R Z2478 u40 40),Z7183,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3372,(R Z7839 u122 122),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4793 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1920,(R Z6818 u94 94),Z1920,Z1920⟩,⟨(R u113 Z2727 113),(R (R Z7343 u94 94) u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4939 u22 22) u76 76) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1971 u98 98) u104 104),Z6851,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2781,(R (R (R Z7382 u40 40) u104 104) u122 122),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1256,(R (R Z5325 u22 22) u86 86),Z1256,Z1256⟩,⟨Z2230,(R Z6987 u94 94),Z2230,Z2230⟩,⟨(R u63 Z3037 63),(R (R Z7651 u98 98) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4274 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5548,Z1394,Z1394⟩,⟨(R u42 Z2353 42),(R (R Z7111 u40 40) u104 104),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3234 63),(R (R Z7766 u98 98) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z669,Z4592,Z669,Z669⟩,⟨Z1796,Z6726,Z1796,Z1796⟩,⟨(R u113 Z2534 113),(R Z7239 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z974 20),(R Z4981 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2029,Z6874,Z2029,Z2029⟩,⟨(R u63 Z2814 63),(R Z7447 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z272 u22 22),Z4040,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1290,(R (R Z5348 u22 22) u86 86),Z1290,Z1290⟩,⟨Z2250,(R (R Z7018 u40 40) u104 104),Z2250,Z2250⟩,⟨Z3087,(R (R Z7692 u94 94) u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4306 u22 22) u86 86),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1447,Z5759,Z1447,Z1447⟩,⟨Z2376,(R Z7135 u98 98),Z2376,Z2376⟩,⟨(R u63 Z3265 63),(R (R Z7801 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z712,Z4688,Z712,Z712⟩,⟨Z1826,(R Z6747 u122 122),Z1826,Z1826⟩,⟨(R u49 Z2551 49),Z7267,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1048 u22 22),(R (R Z5080 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2140 42),Z6896,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7571 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4092 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1307,(R (R Z5380 u22 22) u86 86),Z1307,Z1307⟩,⟨Z2285,Z7040,Z2285,Z2285⟩,⟨(R u63 Z3127 63),(R (R Z7729 u94 94) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4384,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1507,Z5865,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7162 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4752 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z6774,Z1871,Z1871⟩,⟨(R u20 Z2660 20),(R Z7290 u116 116),(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3578⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3860,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 Z1158 88),Z5164,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2156 42),(R (R Z6925 u40 40) u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u113 Z2958 113),(R Z7622 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4152,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1362,(R (R Z5409 u22 22) u86 86),Z1362,Z1362⟩,⟨Z2328,(R Z7065 u116 116),Z2328,Z2328⟩,⟨Z3195,(R (R (R Z7749 u40 40) u98 98) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z591,Z4468,Z591,Z591⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6632 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2502 u104 104),(R Z7191 u94 94),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3392,(R (R Z7847 u116 116) u122 122),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4797 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1929,(R (R Z6829 u94 94) u98 98),Z1929,Z1929⟩,⟨(R u113 Z2738 113),(R Z7348 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4872,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,(R (R Z6838 u94 94) u122 122),Z1934,Z1934⟩,⟨Z2753,(R (R (R Z7355 u40 40) u98 98) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z190 u84 84),Z3866,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1167,Z5187,Z1167,Z1167⟩,⟨Z2211,(R Z6931 u122 122),Z2211,Z2211⟩,⟨(R u42 Z2977 42),(R (R Z7633 u94 94) u98 98),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u88 Z382 88),Z4176,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1371,(R (R Z5414 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2341,Z7074,Z2341,Z2341⟩,⟨Z3201,(R Z7754 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z634 15),Z4506,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6649 u40 40) u104 104) u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2514 49),(R Z7217 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z925 20),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1977,Z6861,Z1977,Z1977⟩,⟨Z2793,(R Z7392 u116 116),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3986 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1267,(R (R Z5332 u22 22) u86 86),Z1267,Z1267⟩,⟨Z2238,(R Z6996 u98 98),Z2238,Z2238⟩,⟨(R u127 Z3056 127),(R (R Z7671 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4280 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1403 20),Z5555,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2358,(R (R (R Z7121 u40 40) u94 94) u104 104),Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,Z4616,Z689,Z689⟩,⟨Z1808,Z6732,Z1808,Z1808⟩,⟨(R u113 Z2540 113),(R (R Z7245 u94 94) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z985 20),(R Z5019 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u42 Z2090 42),Z6879,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z2837 127),(R (R Z7452 u98 98) u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z284,(R (R (R Z4059 u22 22) u76 76) u86 86),Z284,Z284⟩,⟨Z1295,(R (R Z5354 u22 22) u86 86),Z1295,Z1295⟩,⟨(R u42 Z2255 42),(R Z7024 u116 116),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3096,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4312 u22 22) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1471,Z5788,Z1471,Z1471⟩,⟨Z2384,(R Z7149 u116 116),Z2384,Z2384⟩,⟨(R u63 Z3272 63),(R Z7811 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4712,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1834,(R Z6754 u98 98),Z1834,Z1834⟩,⟨(R u49 Z2610 49),(R (R Z7276 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),(R (R Z5086 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u42 Z2145 42),Z6905,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u88 Z2900 88),(R (R Z7587 u94 94) u122 122),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4108 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1322,(R (R Z5386 u22 22) u86 86),Z1322,Z1322⟩,⟨(R Z2293 u76 76),Z7048,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3151 127),(R (R Z7738 u98 98) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4404,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1525 u22 22),(R (R Z6144 u40 40) u104 104),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7168,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,(R (R (R Z7829 u40 40) u104 104) u122 122),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z751 79),Z4766,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1896,(R (R Z6786 u40 40) u104 104),Z1896,Z1896⟩,⟨Z2668,(R (R Z7300 u40 40) u104 104),Z2668,Z2668⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1944,(R Z6842 u98 98),Z1944,Z1944⟩,⟨Z2767,(R Z7360 u98 98),Z2767,Z2767⟩⟩,⟨⟨Z194,Z3878,Z194,Z194⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5313 u22 22) u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2217,(R (R Z6964 u40 40) u104 104),Z2217,Z2217⟩,⟨(R u42 Z2984 42),(R Z7641 u94 94),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4254 u22 22) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1381,Z5480,Z1381,Z1381⟩,⟨Z2345,Z7099,Z2345,Z2345⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z7758 u98 98) u122 122),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4572,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1735,Z6714,Z1735,Z1735⟩,⟨(R u113 Z2527 113),(R Z7226 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2015,(R (R Z6865 u40 40) u104 104),Z2015,Z2015⟩,⟨(R Z2802 u86 86),(R Z7397 u122 122),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z249,Z4000,Z249,Z249⟩,⟨Z1282,(R (R Z5337 u22 22) u86 86),Z1282,Z1282⟩,⟨(R u42 Z2243 42),(R (R Z7000 u98 98) u122 122),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3063 127),Z7683,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z460,(R (R Z4294 u22 22) u86 86),Z460,Z460⟩,⟨Z1410,Z5576,Z1410,Z1410⟩,⟨Z2362,(R (R Z7127 u94 94) u122 122),Z2362,Z2362⟩,⟨(R u127 Z3253 127),(R Z7791 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z694,Z4636,Z694,Z694⟩,⟨Z1814,(R Z6738 u98 98),Z1814,Z1814⟩,⟨(R u49 Z2544 49),(R Z7251 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z5051 u76 76),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R Z2131 u106 106),(R Z6883 u122 122),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2847 127),(R (R Z7472 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4072 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1299,(R (R Z5362 u22 22) u86 86),Z1299,Z1299⟩,⟨Z2259,(R Z7031 u116 116),Z2259,Z2259⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R (R Z7716 u40 40) u94 94) u104 104),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4340,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1493,Z5811,Z1493,Z1493⟩,⟨Z2394,(R (R Z7154 u40 40) u104 104),Z2394,Z2394⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7817 u122 122),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4724,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1853,(R Z6761 u116 116),Z1853,Z1853⟩,⟨(R u113 Z2635 113),(R Z7282 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3557⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨Z1141,Z5111,Z1141,Z1141⟩,⟨(R u42 Z2149 42),Z6911,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u49 Z2921 49),(R Z7595 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4120 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5393 u22 22) u86 86),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2312,(R Z7052 u122 122),Z2312,Z2312⟩,⟨(R u127 Z3162 127),(R Z7742 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,Z4436,Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2475 u40 40),(R Z7177 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3327,Z7833,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4789 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1906,Z6813,Z1906,Z1906⟩,⟨(R u49 Z2707 49),(R (R Z7336 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z889 u22 22),(R Z4918 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1959,(R Z6846 u98 98),Z1959,Z1959⟩,⟨(R Z2777 u22 22),(R (R Z7379 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3882,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,(R (R Z5321 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2224,(R Z6979 u116 116),Z2224,Z2224⟩,⟨(R u63 Z3024 63),(R Z7647 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4264 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1390 u95 95),Z5542,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2350,(R Z7104 u116 116),Z2350,Z2350⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z7763 u98 98) u116 116),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4582,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1787,(R Z6721 u98 98),Z1787,Z1787⟩,⟨(R u113 Z2531 113),(R Z7235 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z4970 u76 76),Z969,Z969⟩,⟨(R Z2025 u104 104),Z6870,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2806,(R Z7444 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R Z268 u22 22),Z4028,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1287,(R (R Z5343 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2247,(R Z7015 u122 122),Z2247,Z2247⟩,⟨Z3084,(R Z7687 u122 122),Z3084,Z3084⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4302 u22 22) u86 86),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u96 Z1427 96),Z5755,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u42 Z2366 42),(R Z7132 u98 98),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3260 127),(R (R Z7798 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z706,Z4676,Z706,Z706⟩,⟨Z1820,Z6744,Z1820,Z1820⟩,⟨(R u49 Z2548 49),(R Z7255 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1038,(R (R Z5075 u22 22) u86 86),Z1038,Z1038⟩,⟨(R u42 Z2137 42),Z6893,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z2855,(R Z7485 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R Z298 u86 86),(R Z4084 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1304,(R (R Z5377 u22 22) u86 86),Z1304,Z1304⟩,⟨Z2273,(R Z7036 u122 122),Z2273,Z2273⟩,⟨(R Z3122 u116 116),(R Z7723 u94 94),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4360,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5815,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2398,Z7158,Z2398,Z2398⟩,⟨(R u127 Z3298 127),(R (R Z7821 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z736 15),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R (R Z1868 u98 98) u116 116),Z6766,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u20 Z2654 20),(R Z7286 u122 122),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3572⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3854,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1153 u24 24),Z5157,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2153 42),(R Z6916 u122 122),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u113 Z2953 113),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4136,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R (R Z5405 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2319,(R (R Z7061 u40 40) u104 104),Z2319,Z2319⟩,⟨Z3175,(R Z7746 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z588,Z4460,Z588,Z588⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z6575 u40 40) u104 104),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R Z2479 u40 40),Z7184,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3375,(R (R Z7841 u116 116) u122 122),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4794 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1922,(R (R Z6822 u40 40) u104 104),Z1922,Z1922⟩,⟨(R u113 Z2731 113),(R Z7344 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z914 u84 84),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z6853 u116 116),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2782,(R Z7385 u116 116),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,(R (R Z5327 u22 22) u86 86),Z1259,Z1259⟩,⟨Z2231,(R Z6992 u98 98),Z2231,Z2231⟩,⟨(R u127 Z3045 127),(R (R Z7653 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4276 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1396 20),Z5550,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u42 Z2354 42),Z7112,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3237 63),(R (R (R Z7767 u98 98) u116 116) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,Z4600,Z671,Z671⟩,⟨Z1797,Z6727,Z1797,Z1797⟩,⟨(R u113 Z2535 113),(R (R (R Z7241 u40 40) u94 94) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z978 20),(R Z4989 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2083,(R Z6875 u116 116),Z2083,Z2083⟩,⟨(R u63 Z2815 63),(R Z7448 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z273 u22 22),Z4048,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1291,(R (R Z5349 u22 22) u86 86),Z1291,Z1291⟩,⟨Z2251,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2251,Z2251⟩,⟨Z3091,(R (R (R Z7694 u94 94) u98 98) u116 116),Z3091,Z3091⟩⟩,⟨⟨Z480,(R (R Z4307 u22 22) u86 86),Z480,Z480⟩,⟨Z1452,Z5760,Z1452,Z1452⟩,⟨Z2377,(R (R Z7136 u98 98) u122 122),Z2377,Z2377⟩,⟨(R u63 Z3266 63),(R (R (R Z7802 u40 40) u104 104) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z715,Z4692,Z715,Z715⟩,⟨Z1827,Z6748,Z1827,Z1827⟩,⟨(R u113 Z2574 113),(R (R Z7272 u40 40) u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,(R (R Z5082 u22 22) u86 86),Z1063,Z1063⟩,⟨(R u42 Z2141 42),(R Z6898 u116 116),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7578 u94 94) u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4098 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1308,(R (R Z5381 u22 22) u86 86),Z1308,Z1308⟩,⟨(R Z2289 u106 106),(R Z7043 u98 98),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3128 63),(R (R (R Z7731 u94 94) u116 116) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4386,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,Z5967,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7163,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,(R (R Z7825 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),Z4758,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1873,Z6775,Z1873,Z1873⟩,⟨Z2664,(R (R Z7291 u116 116) u122 122),Z2664,Z2664⟩,Z3579⟩⟩,⟨⟨⟨Z174,Z3861,Z174,Z174⟩,⟨(R u88 Z1159 88),Z5168,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2159 42),Z6926,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z2961 u122 122),(R Z7624 u116 116),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z375 u40 40),Z4156,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1364,(R (R Z5410 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2329,Z7066,Z2329,Z2329⟩,⟨Z3196,(R (R (R Z7750 u40 40) u98 98) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z618,Z4480,Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6635 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2503,(R Z7192 u98 98),Z2503,Z2503⟩,⟨Z3394,(R Z7849 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4798 u22 22) u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1930,(R (R (R Z6832 u40 40) u94 94) u104 104),Z1930,Z1930⟩,⟨(R u113 Z2739 113),(R (R Z7350 u94 94) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4873,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1941,(R Z6839 u98 98),Z1941,Z1941⟩,⟨Z2755,(R Z7356 u98 98),Z2755,Z2755⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3873,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1168,Z5188,Z1168,Z1168⟩,⟨Z2212,(R Z6936 u98 98),Z2212,Z2212⟩,⟨Z2978,(R (R (R Z7636 u40 40) u94 94) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u88 Z385 88),Z4180,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1375,(R (R Z5415 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2342,(R (R Z7075 u40 40) u104 104),Z2342,Z2342⟩,⟨Z3211,(R Z7755 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z643,Z4512,Z643,Z643⟩,⟨(R u42 Z1723 42),(R (R (R Z6651 u40 40) u104 104) u122 122),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2524 49),(R (R Z7220 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,(R (R (R Z4947 u22 22) u76 76) u86 86),Z960,Z960⟩,⟨Z1989,(R Z6862 u122 122),Z1989,Z1989⟩,⟨Z2796,(R Z7394 u122 122),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3988 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1268,(R (R Z5334 u22 22) u86 86),Z1268,Z1268⟩,⟨Z2240,(R Z6997 u98 98),Z2240,Z2240⟩,⟨(R u127 Z3057 127),(R (R (R Z7672 u40 40) u104 104) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4284 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,Z5556,Z1404,Z1404⟩,⟨(R u42 Z2359 42),(R Z7123 u94 94),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3248 127),(R (R (R Z7781 u40 40) u104 104) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z690,Z4620,Z690,Z690⟩,⟨Z1811,Z6735,Z1811,Z1811⟩,⟨Z2541,(R (R Z7247 u94 94) u122 122),Z2541,Z2541⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z986 20),(R Z5027 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u42 Z2093 42),(R Z6880 u122 122),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u127 Z2840 127),(R (R Z7468 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z286,(R (R (R Z4060 u22 22) u76 76) u86 86),Z286,Z286⟩,⟨Z1296,(R (R Z5359 u22 22) u86 86),Z1296,Z1296⟩,⟨(R u42 Z2256 42),(R Z7026 u122 122),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3097,(R (R (R Z7713 u40 40) u94 94) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4316,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1490,Z5795,Z1490,Z1490⟩,⟨Z2388,Z7150,Z2388,Z2388⟩,⟨(R u127 Z3291 127),Z7813,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4714,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1838,(R (R Z6757 u40 40) u104 104),Z1838,Z1838⟩,⟨(R u113 Z2632 113),(R (R (R Z7277 u40 40) u104 104) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),(R (R Z5087 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u42 Z2146 42),(R Z6907 u98 98),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7589 u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4112 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1328,(R (R Z5387 u22 22) u86 86),Z1328,Z1328⟩,⟨(R (R Z2294 u76 76) u106 106),Z7049,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3152 127),(R Z7739 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4412,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z6283 u116 116),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7169 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4785 u22 22) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1897,Z6788,Z1897,Z1897⟩,⟨Z2700,(R Z7321 u94 94),Z2700,Z2700⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4911 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1948 u40 40),(R Z6843 u98 98),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2774,(R (R Z7361 u98 98) u122 122),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5317 u22 22) u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2218,(R Z6972 u98 98),Z2218,Z2218⟩,⟨Z2987,(R (R Z7642 u94 94) u122 122),Z2987,Z2987⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4258 u22 22) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1382,Z5511,Z1382,Z1382⟩,⟨Z2347,(R (R Z7100 u40 40) u104 104),Z2347,Z2347⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7759 u98 98),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4574,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,Z6715,Z1765,Z1765⟩,⟨(R u113 Z2528 113),(R Z7228 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3437⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨(R Z965 u84 84),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2016,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2016,Z2016⟩,⟨(R Z2803 u86 86),(R (R Z7427 u40 40) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z251,Z4004,Z251,Z251⟩,⟨Z1283,(R (R Z5338 u22 22) u86 86),Z1283,Z1283⟩,⟨(R u42 Z2244 42),(R (R Z7009 u40 40) u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3068,(R Z7684 u122 122),Z3068,Z3068⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4296 u22 22) u86 86),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u20 Z1414 20),Z5577,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2363,(R Z7129 u98 98),Z2363,Z2363⟩,⟨(R u127 Z3254 127),(R Z7793 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z695,Z4640,Z695,Z695⟩,⟨Z1815,(R (R Z6741 u40 40) u104 104),Z1815,Z1815⟩,⟨(R u49 Z2545 49),(R Z7252 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z5052 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2133 u106 106),Z6884,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z2849 127),(R (R (R Z7473 u40 40) u104 104) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z295,(R Z4074 u76 76),Z295,Z295⟩,⟨Z1301,(R (R Z5373 u22 22) u86 86),Z1301,Z1301⟩,⟨Z2260,Z7032,Z2260,Z2260⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R (R (R Z7717 u40 40) u94 94) u104 104) u122 122),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z512,Z4348,Z512,Z512⟩,⟨(R (R Z1494 u94 94) u95 95),Z5812,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R Z2395 u106 106),(R (R (R Z7155 u40 40) u104 104) u116 116),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3295 127),(R (R Z7818 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4728,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z6762,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2636 113),Z7283,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3559⟩⟩,⟨⟨⟨Z146,Z3832,Z146,Z146⟩,⟨Z1142,Z5112,Z1142,Z1142⟩,⟨(R u42 Z2150 42),Z6912,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u49 Z2927 49),(R (R Z7596 u98 98) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4126 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1338 u122 122),(R (R Z5394 u22 22) u86 86),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2316,Z7055,Z2316,Z2316⟩,⟨(R u127 Z3163 127),(R Z7743 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z581,Z4440,Z581,Z581⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R (R Z6541 u40 40) u98 98) u104 104),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R Z2476 u40 40),(R Z7178 u98 98),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3335,(R Z7836 u122 122),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4790 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1918,Z6816,Z1918,Z1918⟩,⟨(R u49 Z2717 49),Z7338,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z4937 u22 22) u76 76) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1960,(R (R Z6847 u98 98) u122 122),Z1960,Z1960⟩,⟨(R Z2778 u22 22),(R (R (R Z7380 u40 40) u104 104) u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1236,(R (R Z5323 u22 22) u86 86),Z1236,Z1236⟩,⟨Z2225,(R Z6981 u122 122),Z2225,Z2225⟩,⟨(R u63 Z3025 63),(R Z7648 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4266 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1392 u95 95),Z5543,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2351,(R Z7106 u122 122),Z2351,Z2351⟩,⟨(R u63 Z3232 63),(R Z7764 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4584,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,Z6723,Z1788,Z1788⟩,⟨(R u113 Z2532 113),(R Z7237 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z972 20),(R Z4975 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z2027 u104 104),(R Z6871 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2808 63),(R Z7445 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z270 u22 22),Z4032,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1288,(R (R Z5346 u22 22) u86 86),Z1288,Z1288⟩,⟨Z2248,(R (R Z7016 u40 40) u104 104),Z2248,Z2248⟩,⟨Z3085,(R (R (R (R Z7690 u40 40) u94 94) u98 98) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z473,(R (R Z4304 u22 22) u86 86),Z473,Z473⟩,⟨(R u96 Z1433 96),Z5756,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u42 Z2367 42),(R Z7133 u98 98),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7799 u40 40) u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z708,Z4680,Z708,Z708⟩,⟨Z1821,(R Z6745 u116 116),Z1821,Z1821⟩,⟨(R u49 Z2549 49),(R (R Z7256 u98 98) u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1045 u22 22),(R (R Z5078 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2138 42),(R (R Z6894 u40 40) u104 104),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2859,(R (R Z7487 u116 116) u122 122),Z2859,Z2859⟩⟩,⟨⟨(R Z299 u86 86),(R Z4086 u76 76),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1305,(R (R Z5378 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2274,Z7037,Z2274,Z2274⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z7724 u94 94) u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z519 15),Z4368,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1499 u95 95),Z5816,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2399 u106 106),Z7159,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R (R Z7822 u40 40) u104 104) u122 122),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4737 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6768 u94 94),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u20 Z2656 20),(R Z7287 u116 116),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3575⟩⟩,⟨⟨⟨Z159,Z3858,Z159,Z159⟩,⟨(R Z1154 u24 24),Z5160,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2154 42),(R Z6921 u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u113 Z2955 113),(R (R Z7616 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,Z4140,Z349,Z349⟩,⟨Z1355,(R (R Z5406 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2326,Z7062,Z2326,Z2326⟩,⟨Z3177,(R (R Z7747 u98 98) u122 122),Z3177,Z3177⟩⟩,⟨⟨Z589,Z4462,Z589,Z589⟩,⟨Z1659,(R (R Z6603 u40 40) u104 104),Z1659,Z1659⟩,⟨Z2492,Z7186,Z2492,Z2492⟩,⟨Z3378,(R Z7842 u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4795 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,Z6824,Z1923,Z1923⟩,⟨(R u113 Z2732 113),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u86 86),(R (R (R Z4942 u22 22) u76 76) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z6855 u122 122),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2787,(R Z7387 u122 122),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z3950,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1260,(R (R Z5328 u22 22) u86 86),Z1260,Z1260⟩,⟨Z2235,(R Z6993 u98 98),Z2235,Z2235⟩,⟨(R u127 Z3049 127),(R (R Z7668 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4277 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1397,Z5551,Z1397,Z1397⟩,⟨(R u42 Z2355 42),Z7114,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3238 63),(R (R Z7768 u98 98) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z679,Z4604,Z679,Z679⟩,⟨Z1798,(R Z6728 u116 116),Z1798,Z1798⟩,⟨(R u113 Z2536 113),(R Z7242 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z979 20),(R Z5012 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u42 Z2084 42),Z6876,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z2824 63),(R Z7449 u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z275,(R Z4052 u76 76),Z275,Z275⟩,⟨Z1292,(R (R Z5350 u22 22) u86 86),Z1292,Z1292⟩,⟨Z2252,(R (R Z7020 u40 40) u104 104),Z2252,Z2252⟩,⟨Z3092,(R (R Z7695 u94 94) u98 98),Z3092,Z3092⟩⟩,⟨⟨Z491,(R (R Z4308 u22 22) u86 86),Z491,Z491⟩,⟨Z1456,Z5775,Z1456,Z1456⟩,⟨Z2378,(R (R Z7138 u40 40) u104 104),Z2378,Z2378⟩,⟨(R u63 Z3267 63),Z7803,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4696,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1828,Z6751,Z1828,Z1828⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R Z7273 u40 40) u104 104),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1064,(R (R Z5083 u22 22) u86 86),Z1064,Z1064⟩,⟨(R u42 Z2142 42),Z6899,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7581 u40 40) u94 94) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4100 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1311,(R (R Z5382 u22 22) u86 86),Z1311,Z1311⟩,⟨(R (R Z2290 u76 76) u106 106),Z7044,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3136 63),(R Z7733 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4388,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1519,(R Z6025 u122 122),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7164 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3319,(R (R (R Z7826 u40 40) u104 104) u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z747 79),Z4759,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,Z6777,Z1885,Z1885⟩,⟨(R u20 Z2665 20),(R Z7292 u122 122),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3589⟩⟩,⟨⟨⟨Z180,Z3862,Z180,Z180⟩,⟨(R u88 Z1161 88),Z5170,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2162 42),Z6927,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z2966,(R Z7626 u122 122),Z2966,Z2966⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4160,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1366,(R (R Z5411 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2330,(R Z7067 u122 122),Z2330,Z2330⟩,⟨Z3197,(R (R (R (R Z7751 u40 40) u98 98) u104 104) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z621 15),Z4484,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6639 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2504 u104 104),(R (R Z7195 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3395,(R (R Z7850 u116 116) u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z793 79),Z4816,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1931,(R Z6834 u94 94),Z1931,Z1931⟩,⟨(R u113 Z2743 113),(R Z7351 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4874,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1942,(R Z6840 u98 98),Z1942,Z1942⟩,⟨Z2756,(R Z7357 u98 98),Z2756,Z2756⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3874,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1174,Z5189,Z1174,Z1174⟩,⟨Z2214,(R (R Z6939 u40 40) u104 104),Z2214,Z2214⟩,⟨(R u42 Z2979 42),(R Z7637 u94 94),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u88 Z391 88),Z4184,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1376,(R (R Z5416 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2343,(R Z7079 u116 116),Z2343,Z2343⟩,⟨Z3217,(R (R Z7756 u98 98) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z645 79),Z4556,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u42 Z1729 42),(R (R (R Z6652 u40 40) u104 104) u122 122),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2525 113),Z7222,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R (R (R Z4948 u22 22) u76 76) u86 86),Z961,Z961⟩,⟨(R Z2001 u40 40),(R (R Z6863 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2800,(R Z7395 u116 116),Z2800,Z2800⟩⟩,⟨⟨Z244,Z3992,Z244,Z244⟩,⟨Z1273,(R (R Z5335 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2241,(R (R Z6998 u98 98) u116 116),Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R Z7677 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,(R (R Z4290 u22 22) u86 86),Z455,Z455⟩,⟨(R u20 Z1408 20),Z5558,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u42 Z2360 42),(R Z7124 u94 94),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3249 127),(R Z7786 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z691,Z4628,Z691,Z691⟩,⟨Z1812,Z6736,Z1812,Z1812⟩,⟨(R u49 Z2542 49),(R Z7248 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z990 20),(R Z5043 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2125,(R Z6881 u116 116),Z2125,Z2125⟩,⟨(R u127 Z2841 127),(R (R Z7469 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z288,(R Z4064 u76 76),Z288,Z288⟩,⟨Z1297,(R (R Z5360 u22 22) u86 86),Z1297,Z1297⟩,⟨(R u42 Z2257 42),Z7027,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3107,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3107,Z3107⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4320,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1491,Z5807,Z1491,Z1491⟩,⟨Z2389,(R (R Z7152 u40 40) u104 104),Z2389,Z2389⟩,⟨(R u127 Z3292 127),(R Z7814 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4716,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1840 u40 40),Z6759,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2633 113),Z7278,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1075,Z5105,Z1075,Z1075⟩,⟨(R u42 Z2147 42),Z6908,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2912,(R (R (R Z7590 u40 40) u98 98) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),(R Z4114 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1335 u94 94),(R (R Z5388 u22 22) u86 86),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2295,(R Z7050 u116 116),Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R Z7740 u98 98) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4420,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6323 u40 40) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7171 u116 116) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R (R (R (R Z7831 u40 40) u104 104) u116 116) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z758,(R (R Z4786 u22 22) u86 86),Z758,Z758⟩,⟨Z1899,(R Z6790 u116 116),Z1899,Z1899⟩,⟨(R u49 Z2705 49),(R (R Z7325 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4912 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1950 u40 40),(R Z6844 u98 98),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2775 u22 22),(R (R Z7370 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3880,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5318 u22 22) u86 86),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2219,(R (R Z6975 u40 40) u104 104),Z2219,Z2219⟩,⟨Z3018,(R (R (R Z7645 u40 40) u98 98) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4260 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1388 u95 95),Z5512,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2348,Z7101,Z2348,Z2348⟩,⟨(R Z3227 u94 94),(R (R Z7760 u98 98) u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4576,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1770,Z6719,Z1770,Z1770⟩,⟨(R u113 Z2529 113),(R (R Z7231 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R Z4966 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2022,(R (R Z6867 u40 40) u104 104),Z2022,Z2022⟩,⟨(R Z2804 u86 86),(R Z7431 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z260,Z4016,Z260,Z260⟩,⟨Z1285,(R (R Z5339 u22 22) u86 86),Z1285,Z1285⟩,⟨(R u42 Z2245 42),Z7012,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3071,(R Z7685 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z470,(R (R Z4298 u22 22) u86 86),Z470,Z470⟩,⟨(R u96 Z1421 96),Z5585,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2364,(R (R (R Z7130 u40 40) u98 98) u104 104),Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R (R Z7795 u116 116) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z702,Z4644,Z702,Z702⟩,⟨Z1817,Z6742,Z1817,Z1817⟩,⟨(R u49 Z2546 49),(R Z7253 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3508⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3773,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z5073 u22 22) u86 86),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R Z2134 u106 106),Z6885,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z2850 127),(R Z7476 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4076 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1302,(R (R Z5374 u22 22) u86 86),Z1302,Z1302⟩,⟨Z2261,(R Z7034 u116 116),Z2261,Z2261⟩,⟨(R Z3120 u122 122),(R (R Z7720 u94 94) u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u15 Z513 15),Z4352,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5813,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2396 u106 106),(R (R Z7156 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3296 127),(R (R Z7819 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4732,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6763 u122 122),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R Z2645 u116 116),(R Z7284 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3561⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3842,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1145,Z5117,Z1145,Z1145⟩,⟨(R u42 Z2151 42),(R Z6914 u116 116),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u49 Z2932 49),(R (R Z7612 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4128 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5395 u22 22) u86 86),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2317,(R Z7057 u94 94),Z2317,Z2317⟩,⟨(R u127 Z3164 127),(R Z7744 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z586,Z4452,Z586,Z586⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R (R Z6543 u40 40) u98 98) u104 104),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2477,(R (R Z7181 u40 40) u104 104),Z2477,Z2477⟩,⟨Z3341,(R Z7837 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4791 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1919,(R Z6817 u122 122),Z1919,Z1919⟩,⟨(R u49 Z2719 49),(R Z7342 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R (R Z4938 u22 22) u76 76) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1970,(R (R Z6849 u40 40) u104 104),Z1970,Z1970⟩,⟨(R Z2779 u22 22),(R (R Z7381 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1238,(R (R Z5324 u22 22) u86 86),Z1238,Z1238⟩,⟨Z2229,(R (R (R Z6985 u40 40) u94 94) u104 104),Z2229,Z2229⟩,⟨(R u63 Z3036 63),(R (R Z7649 u98 98) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4268 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1393 u95 95),Z5547,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2352,(R Z7108 u98 98),Z2352,Z2352⟩,⟨(R u63 Z3233 63),(R (R Z7765 u98 98) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4588,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,(R (R Z6724 u40 40) u104 104),Z1789,Z1789⟩,⟨(R u113 Z2533 113),(R (R Z7238 u94 94) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z973 20),(R Z4978 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2028 u104 104),(R Z6873 u122 122),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2811 63),(R (R (R Z7446 u40 40) u98 98) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z271 u22 22),Z4036,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1289,(R (R Z5347 u22 22) u86 86),Z1289,Z1289⟩,⟨Z2249,(R (R Z7017 u40 40) u104 104),Z2249,Z2249⟩,⟨Z3086,(R (R Z7691 u94 94) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4305 u22 22) u86 86),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5758,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2368,(R (R Z7134 u98 98) u116 116),Z2368,Z2368⟩,⟨Z3264,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z710,Z4684,Z710,Z710⟩,⟨Z1822,Z6746,Z1822,Z1822⟩,⟨(R u49 Z2550 49),(R (R Z7265 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1046 u22 22),(R (R Z5079 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2139 42),Z6895,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R Z2880 u40 40),(R Z7488 u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z300,(R Z4088 u76 76),Z300,Z300⟩,⟨Z1306,(R (R Z5379 u22 22) u86 86),Z1306,Z1306⟩,⟨Z2276,Z7038,Z2276,Z2276⟩,⟨Z3124,(R (R Z7726 u94 94) u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z524 15),Z4372,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1506,Z5858,Z1506,Z1506⟩,⟨(R Z2400 u106 106),(R Z7160 u116 116),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7823 u40 40) u104 104),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4742 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R Z6772 u40 40) u104 104),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨Z2658,(R Z7289 u122 122),Z2658,Z2658⟩,Z3577⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3859,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1156 88),Z5161,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2155 42),(R Z6922 u98 98),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u113 Z2956 113),(R (R (R Z7617 u40 40) u104 104) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,Z4144,Z353,Z353⟩,⟨Z1356,(R (R Z5408 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2327,Z7063,Z2327,Z2327⟩,⟨Z3194,(R (R (R Z7748 u40 40) u98 98) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z590,Z4464,Z590,Z590⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6631 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2493,(R Z7187 u122 122),Z2493,Z2493⟩,⟨Z3380,(R Z7845 u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z4796 u22 22) u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1924,(R Z6826 u116 116),Z1924,Z1924⟩,⟨(R u113 Z2733 113),(R Z7347 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R (R Z4943 u22 22) u76 76) u86 86),Z917,Z917⟩,⟨(R Z1975 u98 98),(R (R Z6856 u40 40) u104 104),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2790,(R Z7389 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z233 65),(R Z3976 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1262,(R (R Z5330 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2236,(R (R (R Z6994 u40 40) u98 98) u104 104),Z2236,Z2236⟩,⟨(R u127 Z3050 127),(R (R Z7669 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4278 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,Z5553,Z1398,Z1398⟩,⟨Z2356,(R Z7117 u122 122),Z2356,Z2356⟩,⟨(R u63 Z3241 63),(R (R Z7776 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z685,Z4608,Z685,Z685⟩,⟨Z1799,Z6729,Z1799,Z1799⟩,⟨(R u113 Z2537 113),(R Z7243 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z980 20),(R Z5015 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u42 Z2087 42),(R Z6877 u122 122),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u63 Z2826 63),(R (R Z7450 u98 98) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z277,(R (R (R Z4057 u22 22) u76 76) u86 86),Z277,Z277⟩,⟨Z1293,(R (R Z5351 u22 22) u86 86),Z1293,Z1293⟩,⟨(R u42 Z2253 42),(R (R (R Z7021 u40 40) u104 104) u122 122),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3094,(R (R (R Z7696 u94 94) u98 98) u122 122),Z3094,Z3094⟩⟩,⟨⟨Z502,(R (R Z4310 u22 22) u86 86),Z502,Z502⟩,⟨Z1465,Z5777,Z1465,Z1465⟩,⟨Z2382,(R (R Z7145 u40 40) u104 104),Z2382,Z2382⟩,⟨(R u63 Z3269 63),Z7804,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4700,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1832,Z6752,Z1832,Z1832⟩,⟨(R u49 Z2597 49),(R (R Z7274 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),(R (R Z5084 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2143 42),(R Z6900 u122 122),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7584 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4104 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1316,(R (R Z5384 u22 22) u86 86),Z1316,Z1316⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z7046 u40 40) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3137 63),(R (R (R Z7734 u40 40) u98 98) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4392,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z6075 u40 40) u104 104),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7166 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z748 79),Z4764,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1893,(R Z6778 u122 122),Z1893,Z1893⟩,⟨(R u20 Z2666 20),(R Z7296 u94 94),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3863,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),Z5183,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2189,(R Z6929 u116 116),Z2189,Z2189⟩,⟨(R u42 Z2968 42),(R Z7629 u122 122),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4168,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1369,(R (R Z5412 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2339,Z7069,Z2339,Z2339⟩,⟨Z3198,(R (R (R Z7752 u40 40) u98 98) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z622 15),Z4500,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2505 u104 104),Z7197,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3397,(R Z7851 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4840,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1932,(R Z6835 u94 94),Z1932,Z1932⟩,⟨(R u113 Z2744 113),(R (R Z7352 u94 94) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32106 ok32106)
