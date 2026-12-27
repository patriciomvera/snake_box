import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s20712 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008900880973856812) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 7674755336560062316552) (lf 1384489) (lf 1384489)) (node (lf 53331750395921) (lf 990895278289092668) (lf 53331750395921) (lf 53331750395921)) (lf 3244315)) (node (node (lf 13624254603) (lf 1116992771199991862) (lf 13624254603) (lf 13624254603)) (node (lf 12215279762) (lf 990868891083964428) (lf 12215279762) (lf 12215279762)) (lf 121510733439131) (lf 3359063)) (node (node (lf 12013756563) (lf 666607518017028104) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 936842186350477348) (lf 103916399583387) (lf 103916399583387)) (lf 1013431976714698912) (lf 6715389541134645952528)) (node (node (lf 88521223348365) (lf 14966980688) (lf 88521223348365) (lf 88521223348365)) (node (lf 14027399305) (lf 828755797172748330) (lf 14027399305) (lf 14027399305)) (lf 8255135803) (lf 15033171992))) (node (node (node (lf 2483200005) (lf 900814490990870572) (lf 2483200005) (lf 2483200005)) (node (lf 10994736873683535806474) (lf 801717702841630732) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 123159329751184) (lf 936859778536783940) (lf 123159329751184) (lf 123159329751184)) (lf 3162407)) (node (node (lf 95118293082253) (lf 13422690376) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638464533) (lf 6789203541226405904404) (lf 31339638464533) (lf 31339638464533)) (lf 53332555816989) (lf 3490145)) (node (node (lf 954848892909928580) (lf 122604942622732) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33538661785629) (lf 936849882931986468) (lf 33538661785629) (lf 33538661785629)) (lf 7181262891) (lf 102264245534736)) (node (node (lf 270363) (lf 666607514057605128) (lf 270363) (lf 270363)) (node (lf 59928820162635) (lf 8117414167024857743410) (lf 59928820162635) (lf 59928820162635)) (lf 1153060609606779068) (lf 85767007666204))) (node (node (node (lf 11208351879) (lf 954865381221548084) (lf 11208351879) (lf 11208351879)) (node (lf 7315365933) (lf 828739301813977100) (lf 7315365933) (lf 7315365933)) (node (lf 51132995625029) (lf 7785513028) (lf 51132995625029) (lf 51132995625029)) (lf 3506487)) (node (node (lf 1695887) (lf 123159530176596) (lf 1695887) (lf 1695887)) (node (lf 101717107859607) (lf 7674692292762348781588) (lf 101717107859607) (lf 101717107859607)) (lf 105181121531399715726983244) (lf 3309941)) (node (node (lf 10330428896601853558792) (lf 1004411579695415334) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 581699) (lf 7785185316) (lf 581699) (lf 581699)) (lf 7852679219) (lf 927820695592353808)) (node (node (lf 999887088542466190) (lf 7674593206973476683784) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 59928551661581) (lf 103366441533496) (lf 59928551661581) (lf 59928551661581)) (lf 1958111) (lf 1008892084881031196))) (node (node (node (lf 110512261177481) (lf 954876376337989684) (lf 110512261177481) (lf 110512261177481)) (node (lf 15973302414) (lf 990868890010025996) (lf 15973302414) (lf 15973302414)) (node (lf 65426781003847) (lf 13959528528) (lf 65426781003847) (lf 65426781003847)) (lf 3375433)) (node (node (lf 720655664502898824) (lf 1008919572671742028) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638497305) (lf 114359142055956) (lf 31339638497305) (lf 31339638497305)) (lf 1826911) (lf 3408255)) (node (node (lf 14698373275) (lf 14966816828) (lf 14698373275) (lf 14698373275)) (node (lf 117661570236615) (lf 7785512996) (lf 117661570236615) (lf 117661570236615)) (lf 16712130775) (lf 5100699672)) (node (node (lf 29140078370853) (lf 7674674271766769500168) (lf 29140078370853) (lf 29140078370853)) (node (lf 8781650092016033906830) (lf 909828287046959160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3285391) (lf 11274911784)))) (node (node (node (node (lf 1138821) (lf 11543347244) (lf 1138821) (lf 1138821)) (node (lf 2751782921) (lf 936823496532164616) (lf 2751782921) (lf 2751782921)) (node (lf 62127843385361) (lf 8117477222917199183932) (lf 62127843385361) (lf 62127843385361)) (lf 3490077)) (node (node (lf 13624500363) (lf 117660227125306) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579237) (lf 828743699055018004) (lf 31339638579237) (lf 31339638579237)) (lf 138003407855819) (lf 3359067)) (node (node (lf 29139004497941) (lf 9127583752) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260109979) (lf 846774590507466788) (lf 138001260109979) (lf 138001260109979)) (lf 876647) (lf 7600833256674315042832)) (node (node (lf 121506840682637) (lf 122609640243282) (lf 121506840682637) (lf 121506840682637)) (node (lf 58829979623499) (lf 7674737340853250474026) (lf 58829979623499) (lf 58829979623499)) (lf 138555311210682) (lf 116553870311448))) (node (node (node (lf 10000343173) (lf 1116987273641558060) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431499) (lf 909804095509135372) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033618231379) (lf 111058459639876) (lf 50033618231379) (lf 50033618231379)) (lf 3260715)) (node (node (lf 774698310208405636) (lf 14227767372) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325524299813) (lf 7674647256766074994708) (lf 64325524299813) (lf 64325524299813)) (lf 51133398229021) (lf 3260771)) (node (node (lf 5838675991) (lf 1004411578487455764) (lf 5838675991) (lf 5838675991)) (node (lf 103916399599773) (lf 101162854842404) (lf 103916399599773) (lf 103916399599773)) (lf 68726792233005) (lf 116557896908816)) (node (node (lf 188431) (lf 666607516205088776) (lf 188431) (lf 188431)) (node (lf 42336231399437) (lf 97864320057394) (lf 42336231399437) (lf 42336231399437)) (lf 1007735) (lf 109961632350236))) (node (node (node (lf 13356032135) (lf 14227767348) (lf 13356032135) (lf 13356032135)) (node (lf 103915460059277) (lf 101164465455116) (lf 103915460059277) (lf 103915460059277)) (node (lf 46734814781461) (lf 13288439878) (lf 46734814781461) (lf 46734814781461)) (lf 3440955)) (node (node (lf 1140957193) (lf 123159932829786) (lf 1140957193) (lf 1140957193)) (node (lf 828762948696850582) (lf 936830091722784788) (lf 828762948696850582) (lf 828762948696850582)) (lf 139103053766869) (lf 3449251)) (node (node (lf 3959660571) (lf 1004418177033715754) (lf 3959660571) (lf 3959660571)) (node (lf 11953868503918762827842) (lf 13556596772) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 68727597867061) (lf 900805692213133336)) (node (node (lf 6509830173) (lf 765686708007419912) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 936849882932084792) (lf 1695823) (lf 1695823)) (lf 8658067553) (lf 9298113862040845713436))) (node (node (node (lf 900812294115631238) (lf 1008922871206674484) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7583670313) (lf 891789699281633292) (lf 7583670313) (lf 7583670313)) (node (lf 118211661586583) (lf 114356994801744) (lf 118211661586583) (lf 118211661586583)) (lf 3162443)) (node (node (lf 936836693155233928) (lf 1117009263874179148) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 136901614297257) (lf 115458653700116) (lf 136901614297257) (lf 136901614297257)) (lf 778319) (lf 426019)) (node (node (lf 18143888187405) (lf 945864779774967878) (lf 18143888187405) (lf 18143888187405)) (node (lf 117661570228358) (lf 846767996659007526) (lf 117661570228358) (lf 117661570228358)) (lf 13872528070710259515448) (lf 138546787024920)) (node (node (lf 10773132750418740527108) (lf 828737106011947016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 62127843434573) (lf 936849884811231288) (lf 62127843434573) (lf 62127843434573)) (lf 3178761) (lf 119858042454056)))) (node (node (node (node (lf 1204363) (lf 119858310889516) (lf 1204363) (lf 1204363)) (node (lf 3825541129) (lf 74774576201736) (lf 3825541129) (lf 3825541129)) (node (lf 101553901283135817486237712) (lf 936852084371357756) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3490079)) (node (node (lf 81000834017446539126980612) (lf 138550948364346) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538661834773) (lf 909808493555646484) (lf 33538661834773) (lf 33538661834773)) (lf 8191345281055680184474) (lf 3539291)) (node (node (lf 46732801187861) (lf 1004384090159480844) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126003273486450842) (lf 11945787428) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 6912794663) (lf 819734300642934800)) (node (node (lf 121508719730837) (lf 1826924) (lf 121508719730837) (lf 121508719730837)) (node (lf 99740291233316286277107722) (lf 93466273873962) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 68727329366109) (lf 136347495825432))) (node (node (node (lf 2617319431) (lf 9298140892434703007788) (lf 2617319431) (lf 2617319431)) (node (lf 3020251173) (lf 76973598867468) (lf 3020251173) (lf 3020251173)) (node (lf 118211795902611) (lf 14093533252) (lf 118211795902611) (lf 118211795902611)) (lf 3244337)) (node (node (lf 1171471) (lf 917580) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 6936804515414115024916) (lf 1499191) (lf 1499191)) (lf 53332555767837) (lf 3285391)) (node (node (lf 12282159239) (lf 122606955348004) (lf 12282159239) (lf 12282159239)) (node (lf 103916332482716) (lf 103361341259812) (lf 103916332482716) (lf 103916332482716)) (lf 7584211047) (lf 138548129792016)) (node (node (lf 1319055) (lf 801715503818375176) (lf 1319055) (lf 1319055)) (node (lf 51132727140421) (lf 936846586813218866) (lf 51132727140421) (lf 51132727140421)) (lf 2105595) (lf 119857237147676))) (node (node (node (lf 22541666230281) (lf 917556) (lf 22541666230281) (lf 22541666230281)) (node (lf 103365704237196) (lf 846753700323491852) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327672045589) (lf 8117504252211544850506) (lf 64327672045589) (lf 64327672045589)) (lf 3547567)) (node (node (lf 82209907356971112272592904) (lf 138553498501216) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1107986125593821334) (lf 81371108769812) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123709890928797) (lf 3375485)) (node (node (lf 10537361555) (lf 1004411580500721714) (lf 10537361555) (lf 10537361555)) (node (lf 11953868503918561476612) (lf 990906273405468708) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 13724936101522781667380) (lf 11274616856)) (node (node (lf 10805813393) (lf 6789203534629336137736) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929432590) (lf 101162318069816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17249050873) (lf 774711498374479912))) (node (node (node (lf 2885787659) (lf 109963377180726) (lf 2885787659) (lf 2885787659)) (node (lf 167133283975208) (lf 909804097791148044) (lf 167133283975208) (lf 167133283975208)) (node (lf 1108007568553951382) (lf 990907374527807570) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3359055)) (node (node (lf 5570207763) (lf 123152819290188) (lf 5570207763) (lf 5570207763)) (node (lf 16644513960) (lf 9932996628) (lf 16644513960) (lf 16644513960)) (lf 1827023) (lf 622627)) (node (node (lf 85837127663781805736280076) (lf 990900776048754758) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453641) (lf 11140628518) (lf 44535120453641) (lf 44535120453641)) (lf 1693423836756607032) (lf 12482723864)) (node (node (lf 10846928731713944436742) (lf 909801896486141960) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535523123217) (lf 120958627840056) (lf 44535523123217) (lf 44535523123217)) (lf 3457297) (lf 138549740404776)))) (node (node (node (node (lf 2483101701) (lf 138550008840236) (lf 2483101701) (lf 2483101701)) (node (lf 12416524425) (lf 81373255860236) (lf 12416524425) (lf 12416524425)) (node (lf 123709085524113) (lf 990895279899902012) (lf 123709085524113) (lf 123709085524113)) (lf 3227941)) (node (node (lf 95117487743115) (lf 116561655005256) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987412501) (lf 81371645378580) (lf 64324987412501) (lf 64324987412501)) (lf 1810525) (lf 3375457)) (node (node (lf 117108525670533) (lf 1004418175020449804) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064504349) (lf 846777889042399268) (lf 33539064504349) (lf 33539064504349)) (lf 16711753897) (lf 954842291477315600)) (node (node (lf 8117414157133615939732) (lf 6789032397843495747592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13826089098) (lf 828760195219259442) (lf 13826089098) (lf 13826089098)) (lf 139105067049149) (lf 8264916049926136627228))) (node (node (node (lf 9597689991) (lf 12214255668) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 7453286323483111211020) (lf 59926403964941) (lf 59926403964941)) (node (lf 117661972979858) (lf 884804) (lf 117661972979858) (lf 117661972979858)) (lf 3424565)) (node (node (lf 13892722831) (lf 123159127523406) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 7748461254658811691028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 68725718556749) (lf 3506545)) (node (node (lf 31337759285257) (lf 778276) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551150084252) (lf 114354578554916) (lf 138551150084252) (lf 138551150084252)) (lf 8657969261) (lf 927820693310636048)) (node (node (lf 1826971) (lf 9127100424) (lf 1826971) (lf 1826971)) (node (lf 51132727140365) (lf 97864320385074) (lf 51132727140365) (lf 51132727140365)) (lf 2056439) (lf 138548935098396))) (node (node (node (lf 79791760605869319544422404) (lf 116553870311476) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040419471) (lf 891789696731480076) (lf 16040419471) (lf 16040419471)) (node (lf 14295908500) (lf 990902975944425546) (lf 14295908500) (lf 14295908500)) (lf 3260741)) (node (node (lf 88520417976457) (lf 1008916274136842312) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279136309) (lf 7674755343157132083220) (lf 66524279136309) (lf 66524279136309)) (lf 9298167940976811344028) (lf 3506557)) (node (node (lf 12550627475) (lf 122607492759602) (lf 12550627475) (lf 12550627475)) (node (lf 43435608825863) (lf 884772) (lf 43435608825863) (lf 43435608825863)) (lf 8121147495) (lf 94565516541976)) (node (node (lf 303139) (lf 801715508247674888) (lf 303139) (lf 303139)) (node (lf 131405666967751) (lf 891813888537444408) (lf 131405666967751) (lf 131405666967751)) (lf 3162371) (lf 11274715176))) (node (node (node (lf 5033517067) (lf 136351656640566) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 936825695555420172) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 104576584825608357357961242) (lf 3211601)) (node (node (lf 12013707411) (lf 8265123246295321624660) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 81371645968404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 106390194929471084095471648) (lf 85771570872336)) (node (node (lf 103914386186389) (lf 14966931530) (lf 103914386186389) (lf 103914386186389)) (node (lf 1477224663142137864) (lf 111061815083046) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 2056315) (lf 13825064984)) (node (node (lf 11342766215) (lf 74774575874056) (lf 11342766215) (lf 11342766215)) (node (lf 53331750395977) (lf 101162855268408) (lf 53331750395977) (lf 53331750395977)) (lf 3375385) (lf 1008898683024703528))))) (node (node (node (node (node (lf 90119) (lf 100067101294636) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 111059801817096) (lf 2751782949) (lf 2751782949)) (node (lf 62127843418129) (lf 103361341325372) (lf 62127843418129) (lf 62127843418129)) (lf 3375389)) (node (node (lf 13624270987) (lf 109963645616186) (lf 13624270987) (lf 13624270987)) (node (lf 12483715218) (lf 76973599457292) (lf 12483715218) (lf 12483715218)) (lf 138003542139083) (lf 3424599)) (node (node (lf 14161240211) (lf 74773166325768) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 11408850980) (lf 138001394393259) (lf 138001394393259)) (lf 1153045214564941984) (lf 94567664025616)) (node (node (lf 103914654638229) (lf 114356994695248) (lf 103914654638229) (lf 103914654638229)) (node (lf 114362699792520) (lf 846770195682263082) (lf 114362699792520) (lf 114362699792520)) (lf 16980599003) (lf 917528))) (node (node (node (lf 4630683653) (lf 927836086473424940) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 828739301008506892) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1008921229322158224) (lf 13556596804) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211559)) (node (node (lf 95118293049477) (lf 136352864600136) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 6936777493816350752788) (lf 64325255864357) (lf 64325255864357)) (lf 51133398294605) (lf 3514795)) (node (node (lf 116558702747780) (lf 122604942688268) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723570810925) (lf 12348489764) (lf 68723570810925) (lf 68723570810925)) (lf 62129722712141) (lf 109960827043856)) (node (node (lf 270359) (lf 6124985639985762959368) (lf 270359) (lf 270359)) (node (lf 44535388921869) (lf 846774594265645106) (lf 44535388921869) (lf 44535388921869)) (lf 139104999932092) (lf 1008892084880834588))) (node (node (node (lf 13355835527) (lf 13422362676) (lf 13355835527) (lf 13355835527)) (node (lf 7315234829) (lf 7305739392490930634764) (lf 7315234829) (lf 7315234829)) (node (lf 64327672045651) (lf 111063962566726) (lf 64327672045651) (lf 64327672045651)) (lf 3522871)) (node (node (lf 1187857) (lf 14227996756) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 103364025614356) (lf 135802102669479) (lf 135802102669479)) (lf 123709890978005) (lf 3252619)) (node (node (lf 10330428900450345598984) (lf 1004413778718703654) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 614467) (lf 13288128548) (lf 614467) (lf 614467)) (lf 8255332403) (lf 1008885488885170192)) (node (node (lf 1318945) (lf 91268592222216) (lf 1318945) (lf 1318945)) (node (lf 59929625468941) (lf 846777892263657528) (lf 59929625468941) (lf 59929625468941)) (lf 1153058960071049438) (lf 1134992876326453276))) (node (node (node (lf 756683911430455428) (lf 113257214492724) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15973269646) (lf 76973062258700) (lf 15973269646) (lf 15973269646)) (node (lf 12618104422856248672278) (lf 13959594064) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3424585)) (node (node (lf 7674566190327676371080) (lf 113257214492748) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524279119913) (lf 8117504222524730900500) (lf 66524279119913) (lf 66524279119913)) (lf 794719) (lf 3441023)) (node (node (lf 8043618171440365453450) (lf 778308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 963883583378350214) (lf 7674674288259443916838) (lf 963883583378350214) (lf 963883583378350214)) (lf 16712130743) (lf 116553870114840)) (node (node (lf 10773132750418941878306) (lf 101164197019656) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1712209) (lf 909828287583830072) (lf 1712209) (lf 1712209)) (lf 3318163) (lf 113260972589096)))) (node (node (node (node (lf 1204357) (lf 113261241024556) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 936823497069035528) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192721) (lf 909830486070214716) (lf 62128917192721) (lf 62128917192721)) (lf 3522845)) (node (node (lf 7453250302387237781643) (lf 123157785346106) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 846758097832935444) (lf 31339638579221) (lf 31339638579221)) (lf 120410684874907) (lf 3391835)) (node (node (lf 46731190542357) (lf 14966390792) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260044443) (lf 97861098684452) (lf 138001260044443) (lf 138001260044443)) (lf 942183) (lf 8264916043329066860560)) (node (node (lf 121508719763613) (lf 14764728412) (lf 121508719763613) (lf 121508719763613)) (node (lf 99740291233317385855918146) (lf 891806191956049962) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 2072701) (lf 136347495530520))) (node (node (node (lf 10000375941) (lf 8265069181109560524844) (lf 10000375941) (lf 10000375941)) (node (lf 12550758539) (lf 936825693676011532) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222141603906) (lf 13959299140) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3309867)) (node (node (lf 774704907479523466) (lf 14362001484) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64325524299797) (lf 97866467393556) (lf 64325524299797) (lf 64325524299797)) (lf 68725718605853) (lf 3342691)) (node (node (lf 5838921751) (lf 9932890132) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021037) (lf 936852081955274788) (lf 139100906021037) (lf 139100906021037)) (lf 13429734148749316948012) (lf 123154966773776)) (node (node (lf 86441664369572614215221262) (lf 7453151213295266594824) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59929625469003) (lf 108863597101106) (lf 59929625469003) (lf 59929625469003)) (lf 1007711) (lf 10469605404))) (node (node (node (lf 7305658333200028598407) (lf 14362001460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103365704237196) (lf 8117396131735627300876) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327135158293) (lf 13288505414) (lf 64327135158293) (lf 64327135158293)) (lf 3506491)) (node (node (lf 44531361882121) (lf 138553095848026) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107986675685277862) (lf 945837291111743508) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 121510733455517) (lf 3506553)) (node (node (lf 6107144219) (lf 93465736896554) (lf 6107144219) (lf 6107144219)) (node (lf 97926090784102505085681668) (lf 990902974870536228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66528305913909) (lf 85767007469592)) (node (node (lf 2214797329) (lf 7674611221371986198536) (lf 2214797329) (lf 2214797329)) (node (lf 44535523139655) (lf 945857082321043512) (lf 44535523139655) (lf 44535523139655)) (lf 8658034801) (lf 8265123215508996046876))) (node (node (node (lf 900812294115631236) (lf 116555749425204) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7583670289) (lf 7674755338759085572108) (lf 7583670289) (lf 7583670289)) (node (lf 135804116066455) (lf 120960372670546) (lf 135804116066455) (lf 135804116066455)) (lf 3293515)) (node (node (lf 1204243) (lf 1135023662652096588) (lf 1204243) (lf 1204243)) (node (lf 12416630952) (lf 8117513229723985657876) (lf 12416630952) (lf 12416630952)) (lf 1843423) (lf 548916)) (node (node (lf 85835946946058649289785356) (lf 1004418178912763974) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1646665) (lf 891803990382641190) (lf 1646665) (lf 1646665)) (lf 13872528070710259515448) (lf 12214255640)) (node (node (lf 1368103) (lf 103363220307976) (lf 1368103) (lf 1368103)) (node (lf 44535523155985) (lf 936849885348102200) (lf 44535523155985) (lf 44535523155985)) (lf 3211529) (lf 123156577386536)))) (node (node (node (node (lf 80273610948740) (lf 123156845821996) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716168335497) (lf 6567707499954620760076) (lf 101716168335497) (lf 101716168335497)) (node (lf 123709085573321) (lf 12617351228) (lf 123709085573321) (lf 123709085573321)) (lf 3522847)) (node (node (lf 81000834017453136398098442) (lf 7822320309438543102010) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 64325524299827) (lf 936830091722522644) (lf 64325524299827) (lf 64325524299827)) (lf 9224371956933029675162) (lf 3244381)) (node (node (lf 83418980840614172431630340) (lf 122604942032908) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126003273486385306) (lf 990889780730806308) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 2040009) (lf 9664102416)) (node (node (lf 121508719730829) (lf 950367) (lf 121508719730829) (lf 121508719730829)) (node (lf 120410416439435) (lf 6936804531906789441586) (lf 120410416439435) (lf 120410416439435)) (lf 68727329366077) (lf 92369446043676))) (node (node (node (lf 4764803079) (lf 1008900882047959084) (lf 4764803079) (lf 4764803079)) (node (lf 3020251149) (lf 747674508521160716) (lf 3020251149) (lf 3020251149)) (node (lf 120410953375891) (lf 990907372917112900) (lf 120410953375891) (lf 120410953375891)) (lf 3162419)) (node (node (lf 5301739535) (lf 16643981388) (lf 5301739535) (lf 5301739535)) (node (lf 30239992635415) (lf 828743699860488212) (lf 30239992635415) (lf 30239992635415)) (lf 68725987057741) (lf 3441009)) (node (node (lf 14429642887) (lf 122607492284452) (lf 14429642887) (lf 14429642887)) (node (lf 138551150198956) (lf 103361878130724) (lf 138551150198956) (lf 138551150198956)) (lf 7584211023) (lf 900799095412162576)) (node (node (lf 1826977) (lf 828737101985251336) (lf 1826977) (lf 1826977)) (node (lf 59928820162629) (lf 120958225186866) (lf 59928820162629) (lf 59928820162629)) (lf 2105591) (lf 123155772080156))) (node (node (node (lf 40133852274697) (lf 16643981364) (lf 40133852274697) (lf 40133852274697)) (node (lf 12617883788) (lf 7453331359479384997900) (lf 12617883788) (lf 12617883788)) (node (lf 64327135043605) (lf 936859780415881290) (lf 64327135043605) (lf 64327135043605)) (lf 3178821)) (node (node (lf 79724190736521) (lf 16643981424) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 81371645640724) (lf 1515577) (lf 1515577)) (lf 139103322218653) (lf 3391869)) (node (node (lf 10537361547) (lf 1004413779524010034) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 114356457701412) (lf 1630279) (lf 1630279)) (lf 13724936103172250435636) (lf 92366493253656)) (node (node (lf 15100813469) (lf 801715505026449416) (lf 15100813469) (lf 15100813469)) (node (lf 114912858300615) (lf 101162854940728) (lf 114912858300615) (lf 114912858300615)) (lf 17249050849) (lf 94569274638376))) (node (node (node (lf 5033271307) (lf 12214435894) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 909804098328018956) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 14764834908) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3408207)) (node (node (lf 5570453523) (lf 1135030259721961548) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 9933062164) (lf 1531963) (lf 1531963)) (lf 1843297) (lf 622659)) (node (node (lf 85837127663780156267462668) (lf 108858899685446) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535120437257) (lf 91266713419814) (lf 44535120437257) (lf 44535120437257)) (lf 16712130745) (lf 102259682131992)) (node (node (lf 10847144912192706764834) (lf 936823494653018120) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 62128917192783) (lf 12348915768) (lf 62128917192783) (lf 62128917192783)) (lf 3277077) (lf 92366493548584)))) (node (node (node (node (lf 4630585349) (lf 900814488574951468) (lf 4630585349) (lf 4630585349)) (node (lf 101166412513416) (lf 8117234002149041668108) (lf 101166412513416) (lf 101166412513416)) (node (lf 123159329751240) (lf 936857579513495620) (lf 123159329751240) (lf 123159329751240)) (lf 3260709)) (node (node (lf 95118293049483) (lf 117661166649416) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538930286629) (lf 747678906567671828) (lf 33538930286629) (lf 33538930286629)) (lf 53332555817045) (lf 3408225)) (node (node (lf 85771907383428) (lf 9396019212) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860085) (lf 101159633616932) (lf 68723570860085) (lf 68723570860085)) (lf 16644636840) (lf 1008885487811067920)) (node (node (lf 8117414157133615939724) (lf 6936606350433440595976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14631395466) (lf 828760195756130354) (lf 14631395466) (lf 14631395466)) (lf 141304224522429) (lf 9297933718055750565916))) (node (node (node (lf 10134560903) (lf 100060658843700) (lf 10134560903) (lf 10134560903)) (node (lf 4094009381) (lf 97865930522636) (lf 4094009381) (lf 4094009381)) (node (lf 119860996235410) (lf 950340) (lf 119860996235410) (lf 119860996235410)) (lf 3359031)) (node (node (lf 1171595) (lf 13825343566) (lf 1171595) (lf 1171595)) (node (lf 101717107957927) (lf 101165002326036) (lf 101717107957927) (lf 101717107957927)) (lf 51132995575837) (lf 3178869)) (node (node (lf 84626873552489231146975240) (lf 1826852) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516155) (lf 557092) (lf 516155) (lf 516155)) (lf 7584194641) (lf 1008885487811264528)) (node (node (lf 1237135) (lf 74774038741000) (lf 1237135) (lf 1237135)) (node (lf 59928820162573) (lf 846777889579302968) (lf 59928820162573) (lf 59928820162573)) (lf 2056431) (lf 7822320292945868685340))) (node (node (node (lf 92918464454791) (lf 123151745384500) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040386703) (lf 909804095509397516) (lf 16040386703) (lf 16040386703)) (node (lf 120960574963860) (lf 111058459918410) (lf 120960574963860) (lf 120960574963860)) (lf 3293509)) (node (node (lf 114908697043081) (lf 109958679593032) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772715033) (lf 111060607123476) (lf 31339772715033) (lf 31339772715033)) (lf 1135030266232520860) (lf 3539325)) (node (node (lf 14698111123) (lf 14966784056) (lf 14698111123) (lf 14698111123)) (node (lf 98530627489893313900199942) (lf 950308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121147479) (lf 102258474123288)) (node (node (lf 319523) (lf 6936804508817045258248) (lf 319523) (lf 319523)) (node (lf 113813078204559) (lf 7674755362948341383224) (lf 113813078204559) (lf 113813078204559)) (lf 3187075) (lf 100066832859176))) (node (node (node (lf 9597722763) (lf 981884780365316150) (lf 9597722763) (lf 9597722763)) (node (lf 102816619585683) (lf 120955675049996) (lf 102816619585683) (lf 102816619585683)) (lf 104576584825608357357895706) (lf 3244369)) (node (node (lf 14161191059) (lf 8265123247394833252438) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 91264028819492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 12987084341976450596896) (lf 92368640737296)) (node (node (lf 103914386186381) (lf 111057922941002) (lf 103914386186381) (lf 103914386186381)) (node (lf 14027399367) (lf 936839989206581286) (lf 14027399367) (lf 14027399367)) (lf 8389615731) (lf 14227767320)) (node (node (lf 100616656707719) (lf 7674737322161552801800) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843418185) (lf 909830483788464188) (lf 62127843418185) (lf 62127843418185)) (lf 3424537) (lf 1134999473396514856))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 102266124582956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 909801898767892488) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192777) (lf 891816087560699964) (lf 62128917192777) (lf 62128917192777)) (lf 3391773)) (node (node (lf 11476885643) (lf 12482871354) (lf 11476885643) (lf 11476885643)) (node (lf 102266796662930) (lf 747678904554389524) (lf 102266796662930) (lf 102266796662930)) (lf 121510733373595) (lf 3473751)) (node (node (lf 14161436819) (lf 909801897895477256) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 93465736462372) (lf 102816351084699) (lf 102816351084699)) (lf 9445746397716005126304) (lf 7379472327789397770256)) (node (node (lf 121506840682645) (lf 14093639762) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663051) (lf 936842186350690346) (lf 1663051) (lf 1663051)) (lf 16980598971) (lf 16643981336))) (node (node (node (lf 4630814725) (lf 1008900880974053420) (lf 4630814725) (lf 4630814725)) (node (lf 12550774955) (lf 76970377641996) (lf 12550774955) (lf 12550774955)) (node (lf 123159329702032) (lf 990902974870536260) (lf 123159329702032) (lf 123159329702032)) (lf 3326247)) (node (node (lf 6346382602072256233604) (lf 138551887888456) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325255864341) (lf 801722102096216084) (lf 64325255864341) (lf 64325255864341)) (lf 51133398294557) (lf 3539297)) (node (node (lf 1237015) (lf 81370236092436) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 990893079265738788) (lf 68723570810909) (lf 68723570810909)) (lf 68727060930637) (lf 9664299024)) (node (node (lf 270351) (lf 6567707497755597504520) (lf 270351) (lf 270351)) (node (lf 51132458688581) (lf 11945934898) (lf 51132458688581) (lf 51132458688581)) (lf 140754468700348) (lf 819740899189112860))) (node (node (node (lf 11208417415) (lf 622644) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723173) (lf 7453313345080875483148) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995624981) (lf 114362497499206) (lf 51132995624981) (lf 51132995624981)) (lf 3359035)) (node (node (lf 1140973581) (lf 136353669906516) (lf 1140973581) (lf 1140973581)) (node (lf 100617327796375) (lf 846758101591228436) (lf 100617327796375) (lf 100617327796375)) (lf 139103322218715) (lf 3375481)) (node (node (lf 10330428900450345582600) (lf 14966636582) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 680003) (lf 108859436351524) (lf 680003) (lf 680003)) (lf 7718199347) (lf 85765396856856)) (node (node (lf 2214830105) (lf 747672312182259720) (lf 2214830105) (lf 2214830105)) (node (lf 100344827939109294114947084) (lf 846777892800528440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8658067577) (lf 8043735265026314502172))) (node (node (node (lf 900799099506311300) (lf 963886874261880884) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130853293572238) (lf 76973599129612) (lf 130853293572238) (lf 130853293572238)) (node (lf 12618104422856248573974) (lf 990906274479308880) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3457353)) (node (node (lf 936828446616682632) (lf 981901273039798348) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279119897) (lf 936830093601931284) (lf 66524279119897) (lf 66524279119897)) (lf 778331) (lf 3506559)) (node (node (lf 1286173) (lf 1826884) (lf 1286173) (lf 1286173)) (node (lf 113263121064070) (lf 828753598149492774) (lf 113263121064070) (lf 113263121064070)) (lf 16577650871) (lf 123151745187864)) (node (node (lf 10773096719422698307588) (lf 8117396129536604045320) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535523156041) (lf 114361557975096) (lf 44535523156041) (lf 44535523156041)) (lf 3326211) (lf 116559507521576)))) (node (node (node (node (lf 1138823) (lf 116559775957036) (lf 1138823) (lf 1138823)) (node (lf 2751766537) (lf 9127690248) (lf 2751766537) (lf 2751766537)) (node (lf 101553901350691461298487368) (lf 114361826410556) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 3359007)) (node (node (lf 1155085) (lf 12483166266) (lf 1155085) (lf 1155085)) (node (lf 64325255864371) (lf 81368424153108) (lf 64325255864371) (lf 64325255864371)) (lf 138003407855771) (lf 3440987)) (node (node (lf 29138736029701) (lf 990866691188293640) (lf 29138736029701) (lf 29138736029701)) (node (lf 846779546229620890) (lf 891810587452260388) (lf 846779546229620890) (lf 846779546229620890)) (lf 13060808272824844697634) (lf 774698308261478416)) (node (node (lf 103914386137229) (lf 14967079004) (lf 103914386137229) (lf 103914386137229)) (node (lf 99739700883462732043010058) (lf 936842188229836842) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 68727732019261) (lf 138546787221528))) (node (node (node (lf 81373256810629) (lf 927836088755142700) (lf 81373256810629) (lf 81373256810629)) (node (lf 102266125508746) (lf 9395535884) (lf 102266125508746) (lf 102266125508746)) (node (lf 102158438002440724053245970) (lf 990906273405468740) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3178801)) (node (node (lf 774704907278172292) (lf 14630469708) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987297813) (lf 801722104780570644) (lf 64324987297813) (lf 64324987297813)) (lf 53332555767885) (lf 3178861)) (node (node (lf 12282159251) (lf 14966489108) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021021) (lf 12616957988) (lf 139100906021021) (lf 139100906021021)) (lf 13429788191944845393964) (lf 9664593936)) (node (node (lf 1319067) (lf 81372987424776) (lf 1319067) (lf 1319067)) (node (lf 51132458688525) (lf 891810590539431986) (lf 51132458688525) (lf 51132458688525)) (lf 974959) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 14630469684) (lf 1122313) (lf 1122313)) (node (lf 12617883818) (lf 828739304498331660) (lf 12617883818) (lf 12617883818)) (node (lf 64327672045637) (lf 990900776921169990) (lf 64327672045637) (lf 64327672045637)) (lf 3522875)) (node (node (lf 5435957261) (lf 15033303136) (lf 5435957261) (lf 5435957261)) (node (lf 1107986675685277846) (lf 9932668948) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 139103053766813) (lf 3187075)) (node (node (lf 6107389979) (lf 828760194346844210) (lf 6107389979) (lf 6107389979)) (node (lf 11953832472922519257092) (lf 111057922768932) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 68727329169461) (lf 1008892084880637976)) (node (node (lf 6509830169) (lf 765686710691774472) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929465414) (lf 12348588088) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8658034785) (lf 9298140883638609985564))) (node (node (node (lf 1138699) (lf 1135023662652096564) (lf 1138699) (lf 1138699)) (node (lf 7583637521) (lf 111060070252556) (lf 7583637521) (lf 7583637521)) (node (lf 1108007568553951430) (lf 14093746258) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3391821)) (node (node (lf 1812111379) (lf 1008926169741606988) (lf 1812111379) (lf 1812111379)) (node (lf 16644513974) (lf 945837293393559572) (lf 16644513974) (lf 16644513974)) (lf 1827035) (lf 13422362659)) (node (node (lf 85837127537679366701088780) (lf 13288333382) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 44535120453701) (lf 909818389160558630) (lf 44535120453701) (lf 44535120453701)) (lf 1693419988264583224) (lf 100060658843672)) (node (node (lf 30239321546759) (lf 846751503984590856) (lf 30239321546759) (lf 30239321546759)) (node (lf 53331750412361) (lf 115461069619256) (lf 53331750412361) (lf 53331750412361)) (lf 3244301) (lf 11275206696)))) (node (node (node (node (lf 1089541) (lf 11543642156) (lf 1089541) (lf 1089541)) (node (lf 12416524455) (lf 666609715228344332) (lf 12416524455) (lf 12416524455)) (node (lf 114912858284177) (lf 12617416764) (lf 114912858284177) (lf 114912858284177)) (lf 3178789)) (node (node (lf 81000834017453136398098436) (lf 13422395464) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 29140480991253) (lf 9932406804) (lf 29140480991253) (lf 29140480991253)) (lf 9224371956933029609626) (lf 3277149)) (node (node (lf 83418980840616371454885892) (lf 1004400582834143244) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126002723126591642) (lf 97863783039012) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 2039977) (lf 79169937899536)) (node (node (lf 6936696433977169445004) (lf 1826932) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14631420107) (lf 7453313365971596410930) (lf 14631420107) (lf 14631420107)) (lf 114852675792889672658288700) (lf 94568469331996))) (node (node (node (lf 2617368583) (lf 9298167914032467279916) (lf 2617368583) (lf 2617368583)) (node (lf 7315234859) (lf 7674593209172499939340) (lf 7315234859) (lf 7315234859)) (node (lf 119861130461395) (lf 115456506216516) (lf 119861130461395) (lf 119861130461395)) (lf 3309875)) (node (node (lf 9731956871) (lf 16912449612) (lf 9731956871) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 7453313349478921994260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 53332555702301) (lf 3457393)) (node (node (lf 14429905047) (lf 122608834625572) (lf 14429905047) (lf 14429905047)) (node (lf 138551150198940) (lf 108856349327396) (lf 138551150198940) (lf 138551150198940)) (lf 1958095) (lf 8265042144118633463824)) (node (node (lf 1269911) (lf 846751500763168776) (lf 1269911) (lf 1269911)) (node (lf 44535388872717) (lf 11946328114) (lf 44535388872717) (lf 44535388872717)) (lf 2105583) (lf 10469900316))) (node (node (node (lf 40134926082057) (lf 16912449588) (lf 40134926082057) (lf 40134926082057)) (node (lf 11476983951) (lf 7674692288364302270476) (lf 11476983951) (lf 11476983951)) (node (lf 121510330785941) (lf 120959835799626) (lf 121510330785941) (lf 121510330785941)) (lf 3195205)) (node (node (lf 114908697059469) (lf 16912449648) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772813353) (lf 108861583835156) (lf 31339772813353) (lf 31339772813353)) (lf 139103053717661) (lf 3416479)) (node (node (lf 12550643867) (lf 1004417078058942514) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 114356994572324) (lf 47834058006599) (lf 47834058006599)) (lf 2023543) (lf 94561490010136)) (node (node (lf 15100813457) (lf 97865662087176) (lf 15100813457) (lf 15100813457)) (node (lf 131405666967755) (lf 7674737348549831868472) (lf 131405666967755) (lf 131405666967755)) (lf 17249018081) (lf 7379472340983537303592))) (node (node (node (lf 2885804043) (lf 116560447045686) (lf 2885804043) (lf 2885804043)) (node (lf 32439284441139) (lf 114358605185036) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 14764900444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457359)) (node (node (lf 10134659219) (lf 1135043453861691468) (lf 10134659219) (lf 10134659219)) (node (lf 94902964506261946789871642) (lf 990873289130475540) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 12986944728738600452128) (lf 774698303697911824)) (node (node (lf 85837127663781805736230924) (lf 1004418179181199434) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1477224663142154308) (lf 91267250290726) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 17249018041) (lf 13422362648)) (node (node (lf 10847144904496058220550) (lf 9127362568) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 53331750412305) (lf 12348981304) (lf 53331750412305) (lf 53331750412305)) (lf 3293461) (lf 927833889731887144)))) (node (node (node (node (lf 2483134469) (lf 7600959372857044434988) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 666609717912698892) (lf 1400875) (lf 1400875)) (node (lf 1008921229322158224) (lf 13288128580) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3309861)) (node (node (lf 86321394720901) (lf 119860189937736) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538930286613) (lf 7674593213570546450452) (lf 33538930286613) (lf 33538930286613)) (lf 53332555817037) (lf 3440993)) (node (node (lf 116558702747794) (lf 14966423564) (lf 116558702747794) (lf 116558702747794)) (node (lf 33539064438813) (lf 891813885987192868) (lf 33539064438813) (lf 33539064438813)) (lf 7315742795) (lf 79172353818640)) (node (node (lf 8117414155484147122316) (lf 630578719186059272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119860593516682) (lf 7674692309255023198258) (lf 119860593516682) (lf 119860593516682)) (lf 140754468946140) (lf 10469408796))) (node (node (node (lf 11208302727) (lf 100063074762804) (lf 11208302727) (lf 11208302727)) (node (lf 3020201997) (lf 801717706734059532) (lf 3020201997) (lf 3020201997)) (node (lf 119861130453138) (lf 120953527566404) (lf 119861130453138) (lf 119861130453138)) (lf 3408183)) (node (node (lf 13892706443) (lf 117661971955796) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 828743702544842772) (lf 101717107957911) (lf 101717107957911)) (lf 68725718556701) (lf 3228021)) (node (node (lf 10330320810210796666888) (lf 7248535588) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516151) (lf 120952453627940) (lf 516151) (lf 516151)) (lf 13577380161132323242064) (lf 79172354015248)) (node (node (lf 1826967) (lf 74774575611912) (lf 1826967) (lf 1826967)) (node (lf 59929625468997) (lf 7453331383668640809016) (lf 59929625468997) (lf 59929625468997)) (lf 2056415) (lf 954848888547278876))) (node (node (node (lf 110510650499207) (lf 7516815412) (lf 110510650499207) (lf 110510650499207)) (node (lf 11409866894) (lf 936825693676273676) (lf 11409866894) (lf 11409866894)) (node (lf 14765695124) (lf 115462680232016) (lf 14765695124) (lf 14765695124)) (lf 3342661)) (node (node (lf 114909770817677) (lf 8265069196502723313736) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524279136297) (lf 8117477200926966628372) (lf 66524279136297) (lf 66524279136297)) (lf 1135028616763703452) (lf 3359103)) (node (node (lf 12550627467) (lf 1004418178241675324) (lf 12550627467) (lf 12550627467)) (node (lf 98531217785703672605851654) (lf 120953527566372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147447) (lf 426008)) (node (node (lf 352291) (lf 828737102790721544) (lf 352291) (lf 352291)) (node (lf 8781650092566125297806) (lf 111063023042616) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3227907) (lf 102265856147496))) (node (node (node (lf 10403029131) (lf 1008906378532192310) (lf 10403029131) (lf 10403029131)) (node (lf 102266796662930) (lf 9396125708) (lf 102266796662930) (lf 102266796662930)) (lf 121510733439179) (lf 3162451)) (node (node (lf 12013723795) (lf 9298167939321234718810) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 11140382756) (lf 103916399648939) (lf 103916399648939)) (lf 123709890896033) (lf 7600815242275805528080)) (node (node (lf 121506572230797) (lf 122609103372362) (lf 121506572230797) (lf 121506572230797)) (node (lf 114912455614601) (lf 936839989743452198) (lf 114912455614601) (lf 114912455614601)) (lf 8389615707) (lf 14362001432)) (node (node (lf 12282290311) (lf 108860778528776) (lf 12282290311) (lf 12282290311)) (node (lf 44535388905489) (lf 936852081955340348) (lf 44535388905489) (lf 44535388905489)) (lf 3490073) (lf 819749693805723692))))) (node (node (node (node (node (lf 1106053) (lf 109962706092076) (lf 1106053) (lf 1106053)) (node (lf 3825541159) (lf 114358336749576) (lf 3825541159) (lf 3825541159)) (node (lf 53331750363153) (lf 7674755365147364638780) (lf 53331750363153) (lf 53331750363153)) (lf 3440925)) (node (node (lf 13624369291) (lf 116560715481146) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286643) (lf 801722100888141844) (lf 33538930286643) (lf 33538930286643)) (lf 138003542139035) (lf 3490135)) (node (node (lf 1220629) (lf 945830694914506760) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 828760191729549348) (lf 138001260109995) (lf 138001260109995)) (lf 1153045214564843680) (lf 774698305845559312)) (node (node (lf 103914654638221) (lf 115455969452114) (lf 103914654638221) (lf 103914654638221)) (node (lf 50033081294923) (lf 93465736675370) (lf 50033081294923) (lf 50033081294923)) (lf 16846119099) (lf 954873077803057176))) (node (node (node (lf 9463472261) (lf 94565516804140) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 891789696731217932) (lf 11611234443) (lf 11611234443)) (node (lf 1728595) (lf 111057922768964) (lf 1728595) (lf 1728595)) (lf 3162411)) (node (node (lf 702640716170477700) (lf 13825065036) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661720085) (lf 7305712375291212873748) (lf 33538661720085) (lf 33538661720085)) (lf 68725718605901) (lf 3162467)) (node (node (lf 3691192343) (lf 828743701672427540) (lf 3691192343) (lf 3691192343)) (node (lf 68723570745373) (lf 101162317971492) (lf 68723570745373) (lf 68723570745373)) (lf 62129722466349) (lf 113259361976336)) (node (node (lf 221207) (lf 6789068426640514777096) (lf 221207) (lf 221207)) (node (lf 59928551710789) (lf 97863783186482) (lf 59928551710789) (lf 59928551710789)) (lf 1056887) (lf 102265050841116))) (node (node (node (lf 13355901063) (lf 13825065012) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 7674674273965792755724) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158341) (lf 936857581392625734) (lf 64327135158341) (lf 64327135158341)) (lf 3391803)) (node (node (lf 1140973577) (lf 138552693194836) (lf 1140973577) (lf 1140973577)) (node (lf 135801968418983) (lf 909808493555908628) (lf 135801968418983) (lf 135801968418983)) (lf 123709890977949) (lf 3424633)) (node (node (lf 1269787) (lf 1004400584847409194) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 936859778536783908) (lf 46734412161093) (lf 46734412161093)) (lf 68727597867093) (lf 10469212184)) (node (node (lf 2214830097) (lf 747672312719130632) (lf 2214830097) (lf 2214830097)) (node (lf 100344827939109294114897932) (lf 909828284765208632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8658067569) (lf 8265096193911231774748))) (node (node (node (lf 900812293645844612) (lf 981901273039798324) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3020234769) (lf 7674737324360576057356) (lf 3020234769) (lf 3020234769)) (node (lf 135804116164807) (lf 990906275016179792) (lf 135804116164807) (lf 135804116164807)) (lf 3539273)) (node (node (lf 936836693155233932) (lf 1008922871206674508) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279021593) (lf 936830094138802196) (lf 66524279021593) (lf 66524279021593)) (lf 778327) (lf 3539327)) (node (node (lf 15944730714125) (lf 909835982755938374) (lf 15944730714125) (lf 15944730714125)) (node (lf 117661167575174) (lf 7674692302657953431590) (lf 117661167575174) (lf 117661167575174)) (lf 2039929) (lf 7516618776)) (node (node (lf 10773132748219717271556) (lf 828737105475076104) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 53331750412365) (lf 8117504242315940200504) (lf 53331750412365) (lf 53331750412365)) (lf 3350935) (lf 117659019165736)))) (node (node (node (node (lf 1204359) (lf 117659287601196) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 9127755784) (lf 31338833158153) (lf 31338833158153)) (node (lf 101553310987325458780586000) (lf 936852083834486844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3440927)) (node (node (lf 42333143965709) (lf 136351925076026) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834789) (lf 891794094777729044) (lf 33538661834789) (lf 33538661834789)) (lf 9224371956933029675210) (lf 3490139)) (node (node (lf 46732801155093) (lf 74774039224328) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126003273486450858) (lf 936846584397053988) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 7986798663) (lf 9150359758868735950864)) (node (node (lf 121506572181645) (lf 884831) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291179273090748661770) (lf 11409391658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 70926889558125) (lf 1008922871206674456))) (node (node (node (lf 1105927) (lf 8265123224305089069100) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 76973061996556) (lf 1417261) (lf 1417261)) (node (lf 120410953392339) (lf 114356457701444) (lf 120410953392339) (lf 120410953392339)) (lf 3211569)) (node (node (lf 774704907479523460) (lf 15033172044) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 93089501971846011145191444) (lf 801722105317441556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 68725987057749) (lf 3244397)) (node (node (lf 14429642899) (lf 81371108990996) (lf 14429642899) (lf 14429642899)) (node (lf 139100905906333) (lf 990895278289027108) (lf 139100905906333) (lf 139100905906333)) (lf 1957999) (lf 136349106503696)) (node (node (lf 1319063) (lf 666607519426314248) (lf 1319063) (lf 1319063)) (node (lf 59928551710733) (lf 909824988512075826) (lf 59928551710733) (lf 59928551710733)) (lf 115457138689183988937637950) (lf 117658213859356))) (node (node (node (lf 13745036271623) (lf 15033172020) (lf 13745036271623) (lf 13745036271623)) (node (lf 11611226252) (lf 828739305035202572) (lf 11611226252) (lf 11611226252)) (node (lf 51132995510293) (lf 114362765934666) (lf 51132995510293) (lf 51132995510293)) (lf 3350935)) (node (node (lf 5435957257) (lf 136354475212896) (lf 5435957257) (lf 5435957257)) (node (lf 1107986675685179542) (lf 990873288056537108) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 139103322218709) (lf 3219847)) (node (node (lf 85232590957988797898440714) (lf 1004406082942500914) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11953868501719538221060) (lf 13959299108) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13724918087124272185396) (lf 92362466721816)) (node (node (lf 6509830161) (lf 765686711228645384) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929465358) (lf 990893079265837112) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8657969249) (lf 9298167905236374257692))) (node (node (node (lf 1006739467) (lf 123152819290164) (lf 1006739467) (lf 1006739467)) (node (lf 167128720539664) (lf 8117477196528920117260) (lf 167128720539664) (lf 167128720539664)) (node (lf 999917328870719638) (lf 14093811794) (lf 999917328870719638) (lf 999917328870719638)) (lf 3457357)) (node (node (lf 3422724115) (lf 1135026961187029068) (lf 3422724115) (lf 3422724115)) (node (lf 136351858475176) (lf 120956211920916) (lf 136351858475176) (lf 136351858475176)) (lf 1827031) (lf 13422362691)) (node (node (lf 85837127663781805736280084) (lf 14966898758) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 40136939708425) (lf 936839987327434790) (lf 40136939708425) (lf 40136939708425)) (lf 1693423836756623416) (lf 100063074762776)) (node (node (lf 56628540153895) (lf 891787497708224520) (lf 56628540153895) (lf 56628540153895)) (node (lf 62127843434569) (lf 945857084602859576) (lf 62127843434569) (lf 62127843434569)) (lf 3326221) (lf 136350717116456)))) (node (node (node (node (lf 1409359877) (lf 136350985551916) (lf 1409359877) (lf 1409359877)) (node (lf 11342766217) (lf 7453151215494289850380) (lf 11342766217) (lf 11342766217)) (node (lf 123709085573265) (lf 990895279363031100) (lf 123709085573265) (lf 123709085573265)) (lf 3195173)) (node (node (lf 86321394720907) (lf 113263120072776) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412517) (lf 81371108507668) (lf 64324987412517) (lf 64324987412517)) (lf 9224371956382669815962) (lf 3318163)) (node (node (lf 117108525670547) (lf 1004406080392364044) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548349) (lf 97864319909924) (lf 1548349) (lf 1548349)) (lf 1646761) (lf 927820693310439440)) (node (node (lf 8117288054694580748428) (lf 120953527591004) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 119860593516682) (lf 101167015591986) (lf 119860593516682) (lf 119860593516682)) (lf 114852675792889672121417788) (lf 8043555121041219354652))) (node (node (node (lf 4765048839) (lf 1116987273641852972) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 747674511205515276) (lf 24741897609229) (lf 24741897609229)) (node (lf 981902380739747986) (lf 14764703812) (lf 981902380739747986) (lf 981902380739747986)) (lf 3391797)) (node (node (lf 1187983) (lf 116562057658446) (lf 1187983) (lf 1187983)) (node (lf 93696104730989123407855638) (lf 7674674278363839266836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 68725987057693) (lf 3482023)) (node (node (lf 963870385950048390) (lf 122609640030244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1135011022429847708) (lf 111055641018404) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 7584211053) (lf 900799097828081680)) (node (node (lf 1269903) (lf 74771354386440) (lf 1269903) (lf 1269903)) (node (lf 59929625501773) (lf 990889782341763122) (lf 59929625501773) (lf 59929625501773)) (lf 2105567) (lf 136349911810076))) (node (node (node (lf 79791760605864921497911300) (lf 954873077803057204) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040419495) (lf 846753703007846412) (lf 16040419495) (lf 16040419495)) (node (lf 14765695186) (lf 13556875338) (lf 14765695186) (lf 14765695186)) (lf 3227973)) (node (node (lf 114908697059465) (lf 927851479636213832) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772813337) (lf 891794097865015316) (lf 31339772813337) (lf 31339772813337)) (lf 1008927827197329564) (lf 3473789)) (node (node (lf 14698127515) (lf 14966734898) (lf 14698127515) (lf 14698127515)) (node (lf 56630151028807) (lf 14764703780) (lf 56630151028807) (lf 56630151028807)) (lf 8121147507) (lf 11543085080)) (node (node (lf 123156108116112) (lf 801715507710803976) (lf 123156108116112) (lf 123156108116112)) (node (lf 114912858300559) (lf 108863999754296) (lf 114912858300559) (lf 114912858300559)) (lf 141304157634784) (lf 8264916056523206393896))) (node (node (node (lf 5033385995) (lf 12214730806) (lf 5033385995) (lf 5033385995)) (node (lf 92487031301390908245950482) (lf 8117504218126684389388) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 950380) (lf 1794139) (lf 1794139)) (lf 3490127)) (node (node (lf 10403094675) (lf 1008919573745631310) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 990873289667346452) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12987084341976450695200) (lf 9663873040)) (node (node (lf 86322065875085) (lf 13556768842) (lf 86322065875085) (lf 86322065875085)) (node (lf 1477224663142154248) (lf 891803992932794406) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 140754200477880) (lf 622616)) (node (node (lf 12282306727) (lf 74774039003144) (lf 12282306727) (lf 12282306727)) (node (lf 62127843434513) (lf 990893080339775544) (lf 62127843434513) (lf 62127843434513)) (lf 3326229) (lf 981877085260431400)))) (node (node (node (node (lf 4630618117) (lf 8265042159511796252716) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380184383522) (lf 765688905285795852) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 114912791167120) (lf 108858899480644) (lf 114912791167120) (lf 114912791167120)) (lf 3326245)) (node (node (lf 95117487743109) (lf 123158724870216) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325524332597) (lf 765693307761541140) (lf 64325524332597) (lf 64325524332597)) (lf 68725987057755) (lf 3473761)) (node (node (lf 116558232961156) (lf 76973062479884) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723570860061) (lf 909828284765110308) (lf 68723570860061) (lf 68723570860061)) (lf 7315742763) (lf 100065222246416)) (node (node (lf 8117414157133615890572) (lf 630578721870413832) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535388921925) (lf 103366038880306) (lf 44535388921925) (lf 44535388921925)) (lf 140754468946108) (lf 900805692213329948))) (node (node (node (lf 13355786375) (lf 12482723892) (lf 13355786375) (lf 13355786375)) (node (lf 7315234853) (lf 6936804511016068513804) (lf 7315234853) (lf 7315234853)) (node (lf 1744981) (lf 120954064437316) (lf 1744981) (lf 1744981)) (lf 3424567)) (node (node (lf 1171591) (lf 119860995244116) (lf 1171591) (lf 1171591)) (node (lf 135802102669491) (lf 828743703081713684) (lf 135802102669491) (lf 135802102669491)) (lf 68725718491165) (lf 3277173)) (node (node (lf 10330428900450345598996) (lf 1004396186532397094) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 565315) (lf 7248314404) (lf 565315) (lf 565315)) (lf 7852679251) (lf 8265069165716397735952)) (node (node (lf 1826959) (lf 747672309497905160) (lf 1826959) (lf 1826959)) (node (lf 51132458639373) (lf 7674692312553558081592) (lf 51132458639373) (lf 51132458639373)) (lf 2023663) (lf 981870486714155036))) (node (node (node (lf 92918464454789) (lf 138546787221556) (lf 92918464454789) (lf 92918464454789)) (node (lf 15973302438) (lf 9395798028) (lf 15973302438) (lf 15973302438)) (node (lf 1761367) (lf 120960238452816) (lf 1761367) (lf 1761367)) (lf 3162439)) (node (node (lf 114909770817673) (lf 1008916275210747976) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524279136281) (lf 909808495837659156) (lf 66524279136281) (lf 66524279136281)) (lf 1135030266232471708) (lf 3383707)) (node (node (lf 14698111115) (lf 12617244732) (lf 14698111115) (lf 14698111115)) (node (lf 118211393167559) (lf 120954064437284) (lf 118211393167559) (lf 118211393167559)) (lf 7986667575) (lf 109955995041816)) (node (node (lf 417827) (lf 7453313342881852227592) (lf 417827) (lf 417827)) (node (lf 8781650092566125265038) (lf 8117477220718175928376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3252619) (lf 109962437656616))) (node (node (node (lf 11476770955) (lf 1116992771199696950) (lf 11476770955) (lf 11476770955)) (node (lf 12483739827) (lf 9396191244) (lf 12483739827) (lf 12483739827)) (lf 138003542139091) (lf 3277139)) (node (node (lf 14161207443) (lf 630578720997998600) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 828755793682972708) (lf 103916399648923) (lf 103916399648923)) (lf 1153045214564942032) (lf 756683909751963664)) (node (node (lf 121508719730843) (lf 13959422032) (lf 121508719730843) (lf 121508719730843)) (node (lf 13490512009) (lf 101166478721066) (lf 13490512009) (lf 13490512009)) (lf 8389615675) (lf 14630469656)) (node (node (lf 100066833784966) (lf 891787500258377736) (lf 100066833784966) (lf 100066833784966)) (node (lf 62128917192781) (lf 12617023548) (lf 62128917192781) (lf 62128917192781)) (lf 3522841) (lf 11543150636))))))
set_option maxRecDepth 524288 in
private def p20712 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125e2768496892713b4249449189da124224ac4ed09291406275850089ff13ac27f450589d61412653c4ef194d34de09f8d358d3a17ee36485fa9a6703ec0904d3184ba02fc05b80629a5f008c1a746878d461a1a31fc6c90c7d34b6112830c8d83153c1a7865b0d8134ae0778d149a5317d4360425b8b86096c0e04d2780920da2692c0bf0176004a691ccd71a310d3e19f834e9a43133c2814cd987fe3362396c26704d21cb2574cae90896111c5664ae995d2114c6184d1f8eea21c416d87de9867112c6194d1d83921a940b7860b8ca2182a214c14d0b0210a423c44fb89c613ea68dc69d0d8f1b243634d1989c6072425884f698e331c43a882df0fb531c617382dd0ed529ce1d383c114e530fe57b8c3f089231c268bc5b30b72167268ac33f0046044c677834e90f321e43c24d1382a6026c0ca4d11820a10e243cc7ef05b621e2687c0fb0875343600780629a170a14009822b02ba0c4a684c03d03fd341e112830e84ef077c13b4d0581f610e2681c585062134062c2831299ff05540cd4cfd811208b267dc4d3084933e62e285490b2929be0e880a101cd0d2e19f834a94b7296c5378a61074e2a02537ca5b14de0e945314a6f8756296e5388a6f077a296a67bc0cd019e2662679cc8119e620e467ac2df10a533ce640875c8d2f171c2ca43ad875a0ea461e465b8d2e196a2fac6970be933c6173854e99df19742fbc64f0bed33b6088816e99d7138c2e7840b09f11696050809b0b4a01040094ce9867e0ecc1a64ce78cfe1852672c1d5015d338e2b985750b8518ce366863295f708341048afa99c3041421e42b7867a0ada66fc01b0699337602180c106d129d661583c114e9336e040839699b3102c1f9873882db138c27c816d19af1a6c66ac6d50c0902be05b80e8815702ac00480ae94d702041cc4a5d94d630bc52e8c2094d729ac669c3a9074e29e2535cc53078229aa500c9f314120e9c5004a5d875e0e9c52e43dd89e203041ee4cd181020e6a667c4cd065e168a665cccb185e0efc53c4ccb877a0f0c52e4cc396f60f0451a4a7794ee31941e08c2c81cb02dc07246a18d461a82659c02b1922004a5f8c581029a0be25eec4eb09a2140a0cfc105050106760ce81ad033d1abe14c845301de0452356c2db10e519a6102862791ba17ae02b85e38c2e1b3c2f5422396462f340ec80250446178466581e88bc319a459145df855209140f445db8056046a111c61d0bc6196c2ed82231781176e30e85e30cb6186c2f086bf0c32177c3578bcd067e2c8c0128bf517e6164c12285db06a214b4659851d17b9176e5fa8bcd17e62c8c1d38627077a2f745f88cb307361ab423e853f17d9088e5e68bf30446292466183a7077a0ecc5ee8bf117ca064c3138bcd17e6088c52485db13c6009c666c0db014d330e5e68bf30446292419f8b23004a2fd46568351157610fc015818d198604822edcbcd067e2c8c0128bf50bb60dbc1b98bd717ca0f4c1cc4ccb979a2fcc1118a4916462fd415682a9052e2aec5e08b9701f200ac0c6811a9967114c226844715762fc45f680fb1965176e1a7844d088e176c1cd4cb3887e111c6594cc986fa0d92663c079044133160ec801d048e07a2661c33f195a0d4455d844701f62fb2660c51f047214aa65fc0a502ee06040e04cbd807600e40038b7f19770c040e04cb98cae32de36186ae96ff061c06c80a48d5b0aa42c985508cd308fc5f94627874e0f045ee80811491176e5f8847d17d9088e5918247003a2fd40ec833f078219a465b8ca903d22e5c55d82a901f20a0c5e082f305fa2dfc038851f0446189c2ed86530d5a0d442a6852c8cd30f0419f86150c3a176c2f186690cb60d44656843f089a111c55d8bf117da03ec21d847708fa2f74039851d072132de0ef8b2317ea091c14b81e8996b159409a82cc99672fb423e843a996319a43668652995f0034004806483cb007c0ee823703c932b6011845306a132ae22580f1022932a615681e8994f159409a84708be71ac42f94ca58252156c0a18ca38ade32862fe86a30d95327e0d881af04c616fc1674c9d867a049c2ae82b90ade18ec36f86c48247160c249411d8246002c08e406b80fe0292034c06b000e01a2283c4eb0a0d326e10a8c998582325e02281fe992b324408d4c9381120e62648c0f701ea07021eec53507b931ee278853507c116960bb81810136070407a8c7a8b47168c2d885a498f7029c0098177030231ea312c4f107b9179e2f38624991f1b34334465f8bb6197a337c6b70cdd19fe36686268cd7178433f462b8cd618aa311c6cf0c4519ae2f1866a8c431b3431045f18d6e17c2646c12f0266004a645c131025a004a644c04903fd1b4632286df0da1321e07c8280990b016c02f80129907089c1304c8199020b9416c876a990321e416b878498ff2d641218a2c97372e6c5f083c1178d2e6e1d783a917a1237e1e08bfa91bb07640f24287850e23745cd8b3305122e8a143c8df053e0a1c14d8b1697370a341518b0891bb237446fc8df05260aa458348df96520a3c5cd48dd96322e4c14b8bc491b3237c46e8c7d0e672364205873298fb10141f788e091bf237c478873d080e236a46fcc7d0e6f237c200873698fb0fe41fe83e50e7d23761fd83ff07d2237263dc045038131e6015812094f729ec53e83bf18e529ee1e083bd14f5) (ReplayFast.packedGroup 6 0x36a62da85068bc70f0456644658ab604a4232420f839e02cc6d484fa80b3006410782a300b2178c0f34df382c2161c2494df18ba215da6f7c5d50aed37b62688deb8baa2dfa680c1490afe0be215cc32b1a0104ae2af812b057137a6094855b08c52cc6598820d13d9379e25f86da9bcb372c0564d9782920c7c6cb46db863e1b6a6cbcd971ac516b634e869f0d8e1ad42b785ad0a791a9607f80128c8713ec6ef86430d49378e6468472996701fc6594de180fe02b26efc2df024e157415c4831848608fc511479b949a08f459347978f2e20c4250879a8f2f127c25b879698ff31fc6eec23f047a29f26edc13508e937662be86e69baf156c2b54c2594b60eb461283c118b103fe08180ff0381375662b8a7d075230e23e6c4b3096a12743e64dd3885e116253dca7b186d37461c0851a8f9312cc25a84ad0f9135760e68d5c9b9f001c00680ac9b9b074c26885009b9705540e04dc982aa0c4a6bbc0531aed09960fb82649b8f14d406083de9b8b060c6484dc39b460a1a6e0c5811a81340e0aa8d029b2f365c0b84dbf817e07f41314601804e0292063c42f08e103160a4833b038e031c0b580c50192179630085fb0275031e30386030bf61794063813a9b3b14d46ce4dbd83760b426ddc109038a05ba6dcc57d0b2d36de6cb816e9b6b16e42b28d05092536ce01480649b6304b41644daf84ba08ac6454dad8dc601926d5c27b1a4936a61e78da78cea1a7a6d2c27517e1368e07c827c9b4304d423945af8c8616ba373c5c90dcd367e69282629b3b03041314d8d880e36326cdc3dd19fa21e26ccc00f0235365e304864a8db705242bf86db02e1365601580a48c0b12dc3024d9183ee097c12e85bf1b21364e0fb82631b2306ec1674d8f844a21e606088789b1b0b5c6af4d8b80521b8c0094bff982a2b0c2298bfe9b131b8c03146e58dca34e26b8c1b701d134660e4810b1ae234626c3c0f9023d3616345869a9b0735641a74d818b76351a340c6810d3213ea6bfc1fd04f6004a6bec6b50a79134e2e984d29af705440a98c849ac305246b04d7982a2054c0094d61863e35826bbc127028535d61a983e09ae7054408b81989ae334d40a24d6782aa359a6b7c1f704bd35b61128d47036e34026b5c69d0cc60dda6b4c4b70b920d6a6b3c2251a8e35962dd83129ac705246b0c57f05f51996332869e9abf073c0298d5d89f634d40a14d5b845a09726acc61f0cb9355e26285029aab16041c3847a9aa7322c16744978b0e125a6a8c09f0132004a6a7c1f719e5331e2998cc69a9b00ac0534d4b816a03a26a4c0b71a8f0894130464f8a4a171c25f814b0afa0e1c2cb864f08f51b6e2cb860b8c161b6a6a2c0b901d1350e0a6858105f535060a6847a9a7f02dc53746e78dce0d6a69ec1d30a0d1b660ab84948c9f193c36c4d2182c2161c24a4cf5821605ba66fc1c906b5332e05b826089a7134c5bf4cc781660f3a65fc583092932f6299835507a117662ec8652995307542814c9d883231c60ea850696ff074c2814a7786aa0dda43cc53504c119ae33586588dcf165c372c6bf0d351b8e01c803b03811b8600680628a1b1ac428646df8b9212dc69c46dd8176097236ac64d0d491b4e08282828b4b00ac2d246cf805632fa366c00d197905b60e4816c8cd3006433444f78b9a13da364c2df19391b0e6658a768d6f13ac690442989ca10a21d6c3af07591abe16b8cf48d4731c443c468f867e337a328c521198d13e60108ca8885b009c5bf438f80461aba10fc1dd043d08860ee822086b7138c27c42b9867a0ae20f9c1db03e507d60ed81f483e3076c0f842f786860e3a15ac33d056909e619d82f683cf07640f341e383b2078a0f4c1d903d1077e0ef8278869b0cfc1a64349867e0d221a8c33f06a10d161a2842c86830d041ad435d86820d72215c345085511ee272847a879f13a41e7460d8ca21832326c6510c99190e32886428bff19442ff41ab8d4606aa304c6a30c1119de35186768c9f1a8c34745fd8d4617f2002c64f0009187e327861e8bdf193c2f746b58d6e1ad233ac6b70ce9199635b86648c731b2431c46838d921a0a331c6c90cc51afe36a86d28d171b54345466d8daa19b2323c6d50c8d18de36a86368c271b7c30945e58dbe1792344c6df0d111a0636f86808ce31b7c33846458dbe191231dc6df0c751ac635886be8d2b1ac434a414f8d86053a349c6c30d2519ee361867a8c631b0c31845ed8d8617b233cc6cf0cf118be367862e8c231b3430845d98d9a176233ec6cd0cf916be37385ae8d571b842d746a98dca16ba353c6e30b5d184e36e85ae8a1b1aa428646118d4e1432307c6ab0a1906ae30881aa8c1b184c0d546018c1e06aa2f2c60d0355053e300814e800b179400245dd8bba00122ecc5d9000918160e484e309f21a6c36a8605029205bc369857f0b2a1a6469dc6df0c8a0a6417c45df83b2177a17ac33b05e90be619d82f885f70cec17d447989ca11e2231c4e708c511962738464879b13a41e643d189d20f4263ec3fb18f90e361a1838c87230d0c1c8438b86860e2a69cc4e309ed13d627184f4824713b40914ceb839e33aa656c33f19592f760e98bdc999300fc6644bf186762fc21f0c4f107c1123e276848e87bf13c41ef447589de11d2239c4ef08e511c6277847088db13bc236446f89de11ba281c4eb0a05)) (q (ReplayFast.packedGroup 6 0x2d0a58ecb1b0a2e086c4d9853503f20d9458e836f100d3b9640b8ee504453ba6405880706aa203a332c66509f53b9e20c8ce4802f005c4db4085860202146ad4ee585ce1f4a771c2d910053b860c8811c9dbf01fc12e4edd8362061c035825c9db7042476ccd3709f53b5e17287589dab19fc3284ed38b82063464a4ed18376038271ac0b71d5603a473982fd035e38d2767c4cf0b393a4629a84209ca716ec2da81f704ae3a442ce8193014a0cc4008807d1ca53a4612b85bb0b8216d42df8333067205540c38e9104b53b3653c80c914113b2e0c6811b0022029271cceab016e038417681af03a238e41684ec98b823aac05b8e7300fe02b40c38dcb1d8f322c1764e919d220c52762c19301553b0e07f843c98b3202c4088809094e0e1c62c4b3d967a2d62760c1f7059d3afe40b87ff1d7b0b943ab4ebb878220225a5c0b701c12cf62dd85b50b3e3aec59640958aba15ba049c093167a0eac59b4093874e0ef45a54001812a00040494ebb848220541208eb99d6220626f2c007008e379275bc37f1d31099e13387ec9d6b0fd44164eb3870201a2758c52510113abe381826d0fa53ab668d84fa9d5702dc12e4d7d9afa1a7a754c8d310a20b943c14a5394a60e9c5284a29816e07440744a2594522cdc1d78a2494530f041d38a289d4f0ea452b4ea580fe02a270ec18f1c393a8e0d681b701c13a866208c5b07522a0a6e4c5bb0b82372403f80ad015209640aa80dd0622372c15e8e9181fa0a026e4c3131b920574056430f9d220c3a74fc027015114a63f985290ff53a761ea8a6a9d3704a46ae4e99807e0d9274bc63303bd33261ec8cc89d2b07440704e9381de3992187c5bb04ae0c3a748c2bb1a11376615d8e29050b003c142454f8896153a16ec2a505b910a624d842889ef171427b452b874e14aa6bbc49f1bb1083e1fa820e9abf072c6bb4407880e357a302c31b0c0939b62508e6c9c2700747094e2583b238926b3c3291acd35560a68d54997b0fbc65e4e8b84723a2a0fdc13103f5387e0128e1e9a030c7c6804d69839235a235bc5d30d6d19460ee865089f3076427c4e8f804a0d32746c1ad036e039a745c0710a3e0882744c47d07351b3603f8249007200f43668d5a9b4315946d04e8189963a0215bc55d056d3a1e1948e85844a38b2741c07f00f60982740c42f1cff055c2494e7d83a6140260ece7d06e60dc460e4e7d93fa0db44fa4e7b843201a273cc5bf09de04cc2398e77808607021fec3fd080e10141fc873c87fb0ff43a183fb0e750ff620483fd11e107ee0fd82ce975b074405a81c095af09ac4034aa995520a541568bb095532b9c14b8aa8954f2a9c14b829515ad2a9e55382ad1759302627880b90381300660083bd074e3022600cc0107562fea633cc671cee2124084877a9cef0444085875c98cf1d1c3ce810f0f592d4604484cd07352b8e5718b51055a319a73ac0b307ee14cc1e84e47804a391a739c07f045939c62da85bb0b3939be24e8cea9cdb052c73444298852361427a4e6b839205ba734c1c902e1375e2e68dd69ccf0e841e588e29ccb150413b46818b9a07343408de89cc7336c4bc4e61831a01fc1248d949cbf106c4c04e5d89d613c42104e5b844a0ae220ec4eb09e2107272cc18d1b293336013807f1999395e0c784d68bd307d431085e89c1700947054e5589de13c47174e5385020c52728c011023519a601886689c9f03e408d452d863214b226cc1650b161362718c4551c61393611e893a9c9713bc27889451a4e25ba6b1c029042634a601e80668d4f03e4141468d89da13c466d464d8d8e1a9a2a7c53f1a5232aa2a1c1cd0b9a34e468d856e800b15042fb833f05320e3c07785510a9e07140a5854303be09dc2558479063e049c34686910c7e19343068ddf000a358a724c2e71949391e1a88e459ab207a2721c4ed09e202241ce4e4189d613b471fc58b09b538f617e83329c7713bc2768ce09c730bf41984e37804a37dc1a84e3585a20bb2694cd290aa138ce27784ed01d603c421e89189c6313bc27680fb086d245648c8ce1122938be01f83629c5b161c0b083128a57147429545438a8615fc0ef4e2b80920d9a27bc4e3095e151c27b8d1b0ad500de01b81f49c4b091c27c49a5934a0a5c14c89a0934b269415689b080df01bc0d5407380e614747124e29857607fa713c62311b938961d782f69c470aec1404ddb8aca376a710c3d306ca00341cc41e9804a07a270fc01d00322672114c22902ba0c3270ec02b0242386e00880ac8c47188c30b4e1988fa343a296c31f0aa101d600880a8806b0e9c28e852c800b076c03a80350009385e00680a89c0b009c7024cb980160044053452b86a232e42954e1583d6086a709c24711b938460f38d590699383e43882df11451a1616f88028ceb19d43424ca1994204fa695c4531a553836003800f023d382e6c181e69c13064c1264e0780e20242290c52105ed38160328e03801a029a678c3d319251aee23e8cd08c6b00fc1b3439180f214841c845f58c8217f409f42dd8a8203bc16e82770c6a18cc2fa86bb022733c408942dd85b60b740898d290a9d3806008811e8bdb17b430c4dff81f6047a30dc1e90a9e1ac430d4dfd8a82153a6fdc33b0afe184a6fcc8430636220a6fbcd5911b937d62bf8596956f2adc5f582ad1641320e0098d251905) (q (ReplayFast.packedGroup 6 0x80c105852f161a20640a281a30f290c3e5f380db13c9096e2da8502834b20540d280eb0fa6083410182670a6a202c547830f15fe1e5412d880914d61ffc73884c5099e20444068e1d070e04444d580db15b1096e3ca83170a6a202c0ea8819066e2024292864f1022058412d8b7b01b62712187c5bb0b6a0c3c2cf8818861f099c07587d3034a2a3c0ea820d0406082c31f87950a6a202c598831f100a0c3c06d8e9d101214944e28a0504ae0e1c7168810861f33941878b7b0b262df2598cb4501b63ac45984b4583aa36a231fc5c70a6a202c05b85c10a5e025c04e8151101229ac401852507d214f4359863f0256203c64681c102fa055c62c41a584ce069440a808d0b76204c29a85cf10160fcc586831715fe1e540e4880914d612d41ad869b19aa05cc7348e6d028e204424a8b3d89921ffc088880c961b16ec2da859e834b03ac3e98267102a080c1058813103205143ca852f0a6a202c1f985cf034735a434f86b50345051629a880b07e6173c05b852f0b7e074404b809d02a220244018525096614f435986b90c7e1a8433b812b06b6203c0d28c8d0289068664b8d5a82eb35f41ad417382e606840ba4aff816e074404b809d02a20baa547c1d50b6a0f461f1850683473ac429e41518b82322c6e581c11ab605440fe8012828b2a3c1e84141828a068c0a04a9f834e05ba51ec29714792a3e1a9847284b716ec2e085b50b7e326412d4a27944e0ab414a8b911df22ee2513caf9153e0a5c73982fd155920f625b8d6919ae05d23b7c83d0a7627dc5b9876f183d20f660d8b6f13e61dbe019851103e9099e1338eaf102918162e486048d47349c66e825c8a4f0d9405f825c81d7289c0758c7e846b16fc64f82cf1b1a353c16542338ede09ac351871081d708d41198527144e2cf4013883d01b6034c06c8515042e03ac2eec0770bba33ca41ecb3d046608d428b80a48f2309ac394471184d61cba366c159190917765478d90846b289c2ee8c7e81d7009c2e08b2716422ca458d823507662bfc739807f0d9a0bcc17e801319662c1c0758a890a8232b414c8e970ca508ce2938a27161a08ca351c6f705be0b9438842338f2220f41338b4b03aa08cc12b8c9f19462d143514ca390622c9a5a2c5351103144c20d483d81ca099c3c8c21b04ae08ca3b7c76f10a620f416f87668edf1e4417282d90edd1e4644082d70f212c362938a270bba36bc10d4741809214d41b245dd8a4e289c29a87410a2617745ac8eed14d62c3458d8b1f074e22c259ac7e307e61faa3edc7db0ea20b5c3ec4b0d8fda0b9c3c147418a4e3bea2eec7ef04d2234a119c7410465149e5138c7f144e149c10c8267167a3aec2ee4a8f9b1a39ca2eec2190bb928ae5a28a8f05322c323fbc8a104d61c8a054c081015102966578027014a32bc2e08027085a36b23a9cb3f145e0ea45a645298ea61fec29487f90fee1cb60e68d7684cf099c396826b0df5177605b80d9004e34a4777424396a6090c5154527967a289c65185dd0a2e2cd473c8b3d144e328c2ee8517114222542938b58966b177410a851516693c2e4dc8b4f06e62cea77bc365000e3c2a2eecebb0bb93bb61348b590a4e1f822eec5dd1cf23b7e45082690fbd39e65a18ef50602037463f45dd8a6a39e42ee8dab0fd93b7645888cd07ce22ea5aec1610629024e0498b4d167e0e945ae45dd99ca17744508ecf91760fb446640ed8a6a03b41804ca3967a328c5134dab9dee26e2651cca31b56145c10a88a10a6a2d0c1b28301000e3b7463f4daf84ae2c0a6d5c267194709ac1348ca31dd92c0e5ac82351605328e28b86fa960315746518d5e84672c141198a2e943f02a43a1c0bb1dbd1d061218235143d184e4d289bc8bbb095c0a741ab8e821d0c1f3873c829f2d4c11a8b00821b04343a083e50e7904361f888ba81db0d940038edc810b16ec2da8ece80ef06dc042825c809f15242e280b309d2072c2b586cb0d8a17f433b81ab1bf6184c09f8143079e03b403b857d02120434027814f0bb931361aa8c4c9b1b36340dd8dae9b1b17042df81c11b560b4265dc53508451bfe0938d8c84cf099c39686fe8bd314d42e0836919ba003465d40578bd2015a787c53508350c0629a83009e1b105c6724f0b883602b40724f09816e14d40e8841b01d13c1e0ea841a9e0b17142a4856a9e0736841774f01801200340334eff85fa0b4277ec5cd1dcb073427d4a27944e205258ec1f705d9289e59e8a27163a16fc7728515042e2c8c3ff8ee31b220b3c16582fd1a9f04b41414b1d944e3bf428a821b1a9e2c72771cee3102d3bf65138ee59df6144c7724efb8b6a16fc2bb851a9dcb3b943ab4ef985fa39ca73cce7916b13bde1048afc814b05ec0524ef18d6e0472765c02b1d9539e629d8b4e9977011c6ad8cbb04b90c061b28361001a02fc73c8d5b06020972777c0670b8200343718ef11d55289e5138ec98a2e3aee28982f0944f2cf47778a27100e085428a82190b7e14d471c8ec9000e0d945a14b358b7e38d40724a279dde14d477b8b590a763a645a780db1df23ba45138ebb16693be66d082ea9def201c5ac853b169e3bdc5a18eab016e14d42df8365001a011c6ad82fd05a20baa77bc80716863bd61ec8ef380920d92778c3011ab53bbe75785171ddb2d6429d8535083e2d3a775cad70e092d0e4dc8b3b06de) (ReplayFast.packedGroup 6 0x298a052c0570a2e14d40528c7f02a10d5e53482a304e300dc110c62303cd054620f8150843f04d4167415181d6015c05281510a2a20dc3868821105a0fc4100821f0432085c74c83570442384c30c863104e108861008a67148e28d401b8ed704410d5e6348be916f6311c15180370443188c0f1421f81d6015c05281510e1a087c41041f5938600dc4fe41519bba05420f9c02503cd054628b8535101607cc1008eeb02a23a6428482190a2a085c40b81f51c26185431083570442107c4048cc316dd0d5e29a8151083e20241e08c1a83eb14d40a88eeb101614e41ac83570bd207d4310861503c6237475e8025148117a620f8a348a7314d40a8841f14cd14260f9853502a23bac02682010a5e086428a8217102e172c29e86b30cc60ddc28486210c2a078c46e8ebd003a2932284c53502a23bac4058221083e2dea1e6ca37044229a2180c00f00c908861ac835703e907ce63f85170a6a080477581511c3e237430a867f0602107c404852314ba324c1cc806d017608840f9825c86f3273c4e4854706a10c0628a88170b9614d40a88eeb101614bc29e86b90cee107c53c8a091d9a30bc38383a906de0f32109c373170d07ce29a825703f20d9418041518a7220741fb8704821b00940a840a580ae145c05240ed803200944e440a581d6015c0f985e901da08ec11f85090a6a170410980a506f22362076c231047e08ec29a841f0a6a1fdc08680ec8bd307cc29a87f701d608c411f823b00ae09ac39383ef0bd21424052c2130b8202941bc8cbb181d17a629a872707de107c076ca09181e2e3412b80ed185e0dbc62341f383e6015c10c85088b1b2d8c5ea80378a2200da284c0270b7616fc0528065195e003c01c81f903f618046ad815505020c421bcc02700ca32bc01c803b0c02356c0e98dca83e707cc38688210a6a107c10fc535105a1d641f88053140d07ce29a841f1dd614d429c805703e6086c28a81f7102e200c19e855d0ffe3b8c55b821f0056394a0f9c05701d608540f9421f8b9616ec2da852f0b3e20642a48c11130631a42b4858d0c9907ce7758515102e17a429a8539040217043ab82ed05621ffc1bc863f1d9603b403b8aa9057a070412c83010cc20bcc6c6801511ba185433f8621043e14240f9466186620ccc0c98e708c7f14d429c85bb0b6a167c40c8549141617fe02987028bd3172c16985350a7217040d781b104ba39cc03f86cf0bfe200c2f487568bff16ec2da85bf05a21ffc17e859f1032152457382a7182117a62ae856f0d9617f46af87028a7310241f7870886f32df415482ad16ce3b2c54e4301970a2e241b789ca80af015c63f881500ae099c075852f101214d405b87d30416083418083790eae0e0440583e901ce070c0e881d50f2a204c25a85cf06b6346434f880d0d6a14f452e86c30a4a0e54264881886f3202429a880b07d202dc2dd85b50a5e038477381c303a2204c3ab87950b9e12d468c835b101a1a7c35a853d0a4a20642ce84c9072a20441c38a0286031f4c075820d0406082c13380570eae14d405b85ed100e202c404852f0c7e039c29a841b100e20241bc85390b8e2064042830110190de629a8cc91016202429785bf0cc21e540e283790cce17a42ff8ee9028604942394379900e202429a880b07d216fc1bb83791dd20d1c2368da1101a10bc684839510220e1c5bc46618a6a106c404880b07d216d429786610cc61acc29e852509a62062330c80710160fa41bc834717ba203231fc3e9038607440ea80df0f2a204c25a85cf1aba0d6c0d4869d0d32198c338837919a60f3a2f6c0e11e0e03922f4c3e90cc2198c33886b3079a14f41d783a714b10c061a38c3883c303fc21d41519bee3a3a0a2c01d028a381a000c01d000205162f688dc80af03ac0a2805704d2078202bc7ed04ce0514075823b047e08c402b8c130a6a1f8c53587e107d20544180802701b602b403f8b8c8603075405b80e91dce1f7c18783010a5328341e8cc3906de31220d0cb7307a227120a8c5350fc6075405b85bb0b8216d404b809d02a206840bd81930fe207042828495192e323420c87e90bd21f9c3ef84a71899015e0a280eb00ae14a431f81e183c22142327c9cd04ae271231fc0eb028a015c3f685298a6a08fc2978269166a1fac3c985cf03921f8425a817487a30dbc5bb430f84ae3bd44e68b8706de2e2a02bc267028a02dc29a80eb046208fc11d85bb0b82074404b809d02a229ac02b8aff034205ec0c981c1092a325c18783d10416080c5b243d18fea1fcc3fc83e70a510c3e13487eb0fc61d443f887e907e61cb202bc09d03a202dc06185bb0b822e0c12b8e7316d2372c0aa8203062203f4685802f008e00ec6028f0913da14441b5801900ad06964d289af052a27620a2c0eb0fa6083410582670b6a06940a281d5061e14d44138a6b07a207542da81a30c7e036c283463f93be0e9c4ee430f828a069407587d3041a082c133853510162a3c187880914d639c42628811070e2f6c06d89de861f099c07587d3041608340d28145151e3ae40d1cbe901b6279a0a2c1a501d61f4c1338815041a080c105808d102614d42e7880b07e6068c18b814503421e540e48809096a0d6c187869b19aa39b40b98b3d1021068605b85c103a2025c04e817b065a07040a881a0828b20640a28338834714d440583f30b9e)))) (q (q (ReplayFast.packedGroup 6 0x182e4058809070e20420b7c16f0c1633e2074c1bb01d11dbe0dd80e68a1307342848d1b0b9a02521f8c0c907e115ae2e281c90ad51d660a4831919d91cb608e8ac289ef073427b427184e204fa393cd1b046115ae192856a8e130b44372c6d3194d1b3e0e28d390d3a1a6c2fd8cd5153e04fa2b5c4b70a9215ac69c46cb9a020c7c0a48db6827b34d409e46b998163a9c60146b3864a1e52342c41900c2339233fcbf3179a0f045244511821e152c2884667824e073416b8eda88db11c4236813306c9198634288168c9f07dc64f4643804e019a31fc2ab16b518b617585768c470a6458846138b02053423c45e39daa194a2d4c42708b5169e1c08459033e06922b8ca8d15220e9c54b456d95e2178c50c42318ae2169c2b6414f8462053a2b5c69d0d361b1c35f856b0b5233e2307c3c314bd03b623980ed08d9180647a854b10bd08c611f82308bcf179c58145958afa052c2ca860b02dd17f62a6885284632e341188b5284f315fc13c45ed8dca37d22f3c231047e2e3a2d7c5c91ab9157e40f881d07ce206a29cc4cd0db11446650856a87a304241e845098b9a13ea24acd3709e9123e09a82d087e304241928d69096e1a7434d85fb19aa04f40d38e6a87a30c9441e43cd8e86356a1bcc42106a90d6668e835a86af102c1f9870886ab2aa45aa8a9305322c3a0d2c1a50c2509c62fe86cb01290546202815084430cf42af85af0255084e0d684928347133c22e4151839a0d62076c12f087503ae24a848f02b610e2052c5cd039a190a02cc5cf09f5015e5538a2a806f14342a8401580b2029402b80610a6a3a64026803701d6005411e8231047e08ec100852f0b7e145410c821704261de43c2877507de172c29e86b30cc60ddc1aa877d043e03b45268151079a320411040ed80be013406d80d90a12068a02cc0570a2e03ac02b8015047e08c401b8059047a08ec05285bf01da14543008775006e1e0c05280eb00ae005401b80ed1d5639cc3a18515047e08c402c80b70a6a08ec2e0835701ba0de47558e7305fa03741f180b705da1d7413885e703490de64f68c0306de0fc460243578a5e3394074878103860de2076c23f0462085402cc535043607ac0fc82571722193c1b28b8101da01640198b8a806f015c28b8036834300941a84037814a0d5c01b80eb002a08fc11d8057043202dc29a85ed11420f4406e83e3042a3aac739807f0a2a02dc29a82010b820fc40d082ed0bba0af42f38131196606921e8c2150a2a22842df8e350a7227b41b98c0286af00dc0758015047a08c411f80a500ae084e29a82131d32080410b83d1146e2934541815106ad0f4610982171d56016c05b85bb0b8203643a18e73196632140ac81c101fa0c4451388508427086c12b88a101db27341098b87171a0dbc77a8b8a806f00dc076427180563b4a076c51101da0054075823d046208fc11d8057014a086410a85350c1e0bb405b8eab040216ec2df86010e8639cc29c80dd0bba06d409a8c8b057a04c41b3802b0622289c42181a183420f444fb89ff004a09c2307c3e319ca227c1f788b88c0338e452b45e7816e3aac2df8e730a7203742ee813502620d9c1e845dd8b8216fc168858d860a070229cce35181d14460758015047e0734297837986f20d62076c0570a2a0054075823d046208fc11d80a501da015a11ac41718e103b62e080ed009a016c10b82350a6a02dc7558e9919e629345e18bd117b203640d18cb306da289c4214509816e039c2ee8c0e846b017c2df82cf036a08d2076c0c30402086c0f5853503f2095c0fb864f06ca2e040768b8719022e2c0f3803306de17aa1bcc40507e614d444b43598b9e35f427d401580ae145c00a40378a2a015a00ac815002a015c10c803686870fbc202882a806f015c28a8037100d07665cd8a4d14820e9c52240379d7e00dc1f78535101500de02b8015042e0294061820101d614d41378e990c5a18bc31086170b1a237406d8025003a290200ac81503b200dc1f180a50a6a02dc00a85ec83b30764403430f874e266453589de83c70d0c50283a9133d07660ec80a5169606c429a85ec83b300dc07580570436145405280c304023a7412b81f703b20c3c4ee89f113923b8c3288ce703c50c3e12b802511ba185430e86190cfe196c65b8359061e1944502435994060e9c01a865106f220a21a1c3a7140500de052805701d6339401b41f5988a0dbc6154037806e030c50381d98402006446e86190c6209ba01bc03707de101429a882a806f207c1f985351039005640380eb00ae02941ac8e9d01ba035410a820103b2170429a8eab0e8639cc284853907e207d44df89f113f227bc1a1851d006e144431085e70c1e18542a088dd13a6005417e8dc883eb009446e86150c4207d22f4c3a706a114e602b8215014a3aac73987430a6a3a7406e80d50a2a080407585c10032237430a861d0c32188432d8cb707e214e42f4803716e117a65b5803103e20ac4176453986de14e41d38c428a730dbc41483511896310c2a380348a1308547558e73043a1d0c29a835901ba035410085c10a12193c4fb802511ba1854310803707e227fa284ceab1ce61d0c29a80dd01aa17041e883f19bca0d921acc2150402201c67285350e863c2477b835913f627cc4e080251c4e00da1acc01911ba1854310876f06de31120a8c025003a) (q (ReplayFast.packedGroup 6 0x243c481802519d1079632c869503ca243c48683b3089a0e320f2c1e5069311344c541e583ca0ecc067839283cb006c234806d927a10b40678b3c805f264c05e806d076613a427383db005e00fc20683490ca6196432f8c8f0cfa1a541a0838b08560e344b4896712e213040f244f988aa343a206c06d0766111c2068653191e07941c584f8881b0ecc747893887b70f6c0f28029081913e621f844d1316261470c89768983115470c440d80c6145c03241e580da0ecc27484e303ca249465686550cf214ec206438d89ca138c26041e580da0ecc29d854480db0f6c49e802508d210b459e8e8f0a8a194c32e8c8f0c3e197c4c385df00da24bc13584f880db13a4272802901f6004c036838d12f60204044891f1296079410080628bbf13a4273802f007e0d044b9442d876210b2234c44708d10f6e06185df089a111c1ed83b3167a24e21edc0c309d2138c1ed842d16060d32216c3b5073e10b22efc0c307260ed41d883b3073e0f6c2168469869e19ac215442d932e247c4bd86bb130d10ae27284e70a7e10aa1edc02512790e4e27484e3081e19ec1a4437381b230220c2c081002502f64b1836b09c20dcc1b68b53131e24244b689391d6e00fc0128591130a11a41c98351195a10fc226892b1a1e262c01480fb0902004c05e81c1030a34ca1c9c469007e139427084e30ca61974647861f0716177c4bb895f07b610b4495802901f6004c0438393038223b40ea8064885b138471284f9123608bc0138081085a1a922c8c4e509ce111c29f8b6306a113062c884c096c719ac2154b538766263a5a3c07b010218921c5c4e909ca14741c54b3d89d2138c7478b038cf6103a2a2c4e909c62c0a13bc54504ed2cd62e7835a9663158c2e14051839601447244aa581120e6a03ac00b00e92a3654682ad052e2a92585c30304592a36546829916152c6657a8ad1074a2b7a2fec0bf03fd151e2a385fc962b092405548e991d621642a488e896073a3c206867b8cf6195a57fc117023234924adc95b03812bae2128d9a95cb133c27f4ad78b9e2b5a56cc5d10b390d7e209835f1b8d2b5e0e7840b09f511a6234804706cd2b262b08472957f37e445249cb9876272c5074ab99c56098c29a83609567175428148d38026349401e82628fef0c6c44347058fee1c1456b88208f2320343c888c28e23205c38888d2956313542d145078baa141a556c5cf0b922352554c45315392a3e0c78a8e93df072c4f748f58b9623d252ec5d5193914e62c18538843f159410f4521865a340a1ecc3d906c90e8e52e852107452a9e3f088b305ce1dda538c3a1178d04f60e6813c80cf002c0078066904712040b143f3904620941f98826874729c41d183b5184d29c6531839f14e1124e0da84928d271a4c32b48f9895212d447c448b810e122c0b14a9f804a38420bac5cf02e91e6e0e4810b0f3514861dd83a114d912560e68494828701540a1407980f2148254ec1e9004a360a54bcab3157e111c55c4a0581e2112468a46298d6218a2500ca01073e0ecc5024a9196a60e9c5a3444b8896114c2248bee88972f4c2258bca94cf08145334a8f805611546994a798016386a534c53f0aa1299e01881e68bd72a5409c8b2283cf00642f581e694b731dc2238c6c8d83008c22986c091cb00844d44243848608fc53c823d048508de11b88e5115e101444a48e587fe0fec44f483789422392408c8371021296607f843688db16fc2368360949f2bac2238ace9493293c44f8a491141293e63e8ece94930fcc44b4237916222841fc88cc828b08dc0a24a47844e02641274105820a1162522c22502aa0ca4189457d844a0cac12644798afa052c25584788dab35a436a8d6093d327a40648a4e8b9b17347568dd6834f0adc0d382f8946f13242ce43ad94b630941d683c3077e309a51ac4c716fd28ae18d8884944f319c55d49e1948e03244f0404f85ca156c094804e87e307341f84a0b8da6376a1f8c3f107a112f625e8cf48da31b446b04a0986320c6c3dc46d9898e1b624ffcbbb17860e9c5de416f864a05ba3bec77d116923de1f588f693fb064c5bf49fb854e2b9a4f9c4cf0b4127be0e286f88d97071408486ca93db2ac45c982951631223618d888c8db714ec36d49e59972176a4efc1050875274e262859c8e5f1c4c39782e50ded273e205840111612736013806493970dbc62549c9985631841d38c4e938b03ec22b49c3800e380a365c2750d951b3618c88828bdb12dc2f6466582ba1b321bbc66506ed270625088ac935f2ec41478b5493572cac5ce829718210ad609382b4934b0ea4568499f952e0a6458a4999896a1b3a4c1c851111a0c643da48f58b9a233241ec2971559189e01980190c4d15ae172856a906f07240e68746906330ec14b8ba483eb30740fa8a069053074405080e08d9f173c36740b5835e3b42025c0b50262012a40ecad915ca0e9c56440e9835e03a2408c781038a1eca405cedd101622e41f488ae90170fcc1ff88a68ff312fc25588ec8feb02e420d407d80fa01ec0e0404380860d923a6c74d02221d923f9c1ad1ae11f9e07d811a8fc70b943ec476f835e1dba368c6d11be91e6e258849482df15f4255814b02dd144617285108adf156c0948ca10add1df625588ac8a1320c43cd416d896a05b21b8c2df0a11015e1aa81a506e2015a3bcc20d1385) (ReplayFast.packedGroup 6 0x21120dcc1bf037a06cc0dc895a893f26442db88ef132213b445a849f115916de24c85bd0b6e1672477c4eb115d20de0948ba28f7f1ef43e1849f0f7d1ef625084b711dd126e24d84b1106d126e3df849b0f792646600899112f130061d289649693001c70b499189da13c466d8991078624720f0c4f103c1267e2e48406907b267c156883c8dc300243704449804e36221a2c0f108920d12237cb49025e11ba550c2ad15412fbe2b085768b9b102c2e64beb885e11ba023c0471ced2f9e2e78cde862305842c38df31a220c425f2cd79032d2c26599829916112f6e051809b19192f661ee8ef28897052c0e4844a96933684140452b8a562d225eac5830b3d2f2e2e385251b712f0e2618503035e031a2f9c257049e0052089c2a50d6217cc0894b858a822e125b6c3af07822db22ecc33f15ae007c2ec412382460cd22f6c1c90bd91d660e4875894cb0cac6b64291862e0a421d8c3e3076128de2c18a3692ff009446e44e580fe2992017c02f12fd0016272800486b307241ac45ed8b9217b22cac4ab0b2912f60e284bc87a307141e8422189ce088247cc4bb11f11a8e43c86a28b4315e42d04ba18afe129c1c38d40965f3064597829717411e86085810f0f412ef65a98eaa977714d41cc4bb1842e342216ec02305b902060c780811a9921a6434840b0e311c1e20583ff0e0d2e1614b861a967b0c7c42a472991862cf43944a73970a1e0a532c24916151d662588758859f158c16742df8aba0b7a27bcea114e630a41d78a6485bf0b7c27b4ba99802302c60183a5182d103e2e5840e9747073476c4b9d83a202845a54b9b85c20b9c4294905816e24125cbc45909b92e462b185769717158c6f74afd8372170a103c20b040e2bf25bec563059501ce1b683cb15ae32c403942a785520a9c5794a6394c62f32501cdd51406308c1d78a5e95d3136c1ef833494db2e5c14b8bf494070e9c5014a25965a08344f54a03878229b23bccdab04061de24e8c9f514060e9c50649678b7216c42bb493d95d230ec579844918dd24362dc859e920f243448347d7852a27423eac3a718a101462e580508ea70894125463598d630dc2238c74891b030463d448985522c421cdcc891b39090e512875283872fac5aa829b182101661bf8e55007e146c75b8b8b0c6a367406085351a1204d478080591a8e190c033825305060b346718471038624f431284890735070e2468163065e162202cc37f00d20dfc28d86351d6e36746848b8b018221e429a8f01045a04d472a803f009a0d4c4b386430fae070c12187d504d2204c02c88068fab0dfc01f864318fe2052121c7d504861fb23ebcc09058a0c2c67182cc848701340e180df048601643eb424396fa10141214b178da611c23eacedf0fa90a4614882a9120d0a461488a9905262a1a148c29105562c5a5c7cd9d06c92e361128b688da30c7c36847c59856318c2298ae0895b127425a84ad0f891b9e25b81c90dcd2e2e2b086348a0f075428347fb8e621fea37ec40307d21bf25c4c267170f00544bd4b83970621425c2c75104da1bda555caf3152a0a5c5554b838e2609b43ec458d85460a6c60a42c5858a1632073cd7903a20704073809719152e062b18df096fb233413487ea96f7063c73e4b798e1a3ad44194b37966e2cfc1cf8b4c966f0ecc1d08b3696ef36741cc4a758e4a29d43f04b71874e2f6a5b7c5d51a7910c62188b6b825e25c25b4c33504a52d960128b6496cf21bc200871c96cb37dc1a74b6383aa039a5a9cd9d19252cf613687e496070c944484b018b76097a572caf108a631da56bc3b5003e0d32557c56705e12a8e26f84db152f11f422c4a7584da22c2531cbe507662fca505ce830159265e129807f0499261e54f8e8f04d239124bdc0b704c525ce2e7885092e315842384969816632f46d38ad680b310146b5805892cf175411a495f879e19d4231494b8a4a2112247c565091d177e2ef8d26927b070406f80688907120c1cd492f87a63bca1ebcaa510f20e5a041c08307ae0e5a492c1ff0082098248fc3c11749243e1e98364921b0a5c15482ad1545241e4838295054e2e8a483cac5051e2aba482c1f704c5240e0a4831f02e124065058cb48e631fc4136873091ff1e7450487a68243059409048eb84ea2e4a474c4bb0eb11a9622e8e8908b11a5609a8565196a0b44300c1f705e106660e8819888f706d4188444b86b6361423d41a78636069a0f0c0c103c10ee62258a96876f23a42a3860084ef0ee41db8a6281e703cc13b468f8eee21cc16b884487630ecc1d8467b951a2ea414a8ad28cd729d41dd83b314bd177e6538c888b23158c16643b18d860ed41d88a808a8b2bc461c844918d914ee3de88eb096e239a27fc3ff10550b661ff8b34834f0b6413a855d0afe069c3628f04834f18ec32281a689c7030477944c18a42055467f81990056361a0afc5d3098a13fa0adc15f02b506160138184892f0754280442d821221a20adc15b002510ae0048e50881f0b7c580440d8ba62b921efc161092d0f6e05c83de8727021c1cd41e5817229ba05ec5d509fd01b62e984fe805f258c4c980bd005e0e4c329865d03ca323c30f806d121e240c1d9838b004a1644482890708fa1aec27c88ff1c4a2402036c6550cf213a4271801b08d201b41d980cf081d0e4e1c9801b0d1e11a4674842c8727))) (q (ReplayFast.packedGroup 6 0xcfc549441190f210821ecc60105d908ee11f823b18250f2e09b8078871f00f432142dd85ba30421b6c0271d490d761528b32848309045ac434f81f2004a1a6cc61047e2d3a1a5cc8d08e90d1615082a516b50cfe15082a516a90bde00a826281fb03f403c42dd855a2b02162c2ad18290ace5558245855a08f614a8bb482cf059c6e74239920e2c24545420585ae23aa0aec22b02ba359413041f385fa1b4a0f7c5d31aad07b6233847f0902024400183d883d30114020807883cf0fa427f41df83be079c576844d1595079e220844315a5077e5278af683bb0ab455441db81b2034c0378078808f17ac4dc40038006011a0e0c0031b1106fe00184488373000c16240e78006039a0d9c00314b101f6001807c82d3000c598416780062eb208ac0031b89044e0018cb281ff000c07f41078006362a079c0030dc503c600185a481df000c67140e380063252065c0031921024600185c280f3000c0e0407180063b0a037c00302ee3252035c003008e0d9200fc7cd0f7d001606d8eb2800724ec27880cb0006001475b896501c60ed400f81b900d624a41b6834d0cba187c11e81e880d725940718005076a06e40358e471c9a0012035c96501c600141da801f0372079c1a6865d0c3e331424f898d1c62296c4b24005800a247421f8003093e263427584ed1cae24b2002c00501c6259406584f11d6e01ac1b6896e80d713c40658eb7093e263449d806f1c622594012802703721704705834f0ca618cc035896b0406250401e8bb1056203cc038895080d71a34035897880e303e449b406b81c625941cf893b004a0d3c1e586550cf206e454e822f00de17040df82610196127c4c6818f004e038c4b281b900d6030c4c3841080df000c4964005922624844b28025093e263400189111c62246407181b909d613b41d983511c8e196412286b1122e06444ab892280072654071896500de000c1d9839f040a00144a9406f92ca079c0118453069e1964358865d0bee041a001c00312b200164b281e70046114c1a786590d6219742fb86530c6606cc065804d037213ac27784ed0a822e8c07782dd1cca0e3c0ef86c10aa20cf429681c50b8a001465285ed11f5000e4b281e70046114c1a78653191e13c40658eb709de13b403780710006077428f809100f21a3448a407981c60f8c27784ed12a601e447783cb12e902464b281e70046114c1a786590d62194c31981b3067e06e42a08ba301de399436085510c2217140f786c8800701bc4b281e70046114c1a786590d6219742fb86530c6606e424f80030a822e8c077838f03be15440e28d96800701c44b281e70046114c1a786590d62194c647865f09e2032c75b80e30372024472189530a3a03c42a8850b12de0f2c17b800306b903c6038806f12ca079c22981b9093e26342c9894f0b7a05940c98e33022901c64b281e70046114c1a786590d6219742fb86530cfa06cc065804d037203c429f8cab14d2281408983450d8207142c78ca480df25940f3802308a60d3c32e861f1c4a01c40f9806f03b6163c0b4816683b725940f3802308a60d3c32c86b1037224cc2a8416789e2032c75b80e312ca24c4721895300e624d2037c1db12ca079c0118453069e1964358865d0bee194c31981b301c606e42708541174603bc732838f0566077c2a881c5067a07b40b38d610bb201bc325416992ca079c0118453069e19742fb86530cfa19640d980cb009a06e4078853f195628141a286c1022605a465241f380e225940f3802308a60d3c32c86b10cba17dc329863309e2032c75b80e30372041c4b7807303e62ec41588e9312a6390c048c945129101c64b281e70046114c1a78657196e19742f781b300e2330411c826d012108164b280e3076a0ecc346892083e7250c721893e836706cc49d41e792ca038c06584ef09e2079a0d9c0e312ca032c27784f10366079e1b5836d1c5e25ba0d9c1b912ca07cc30e865b0046038c6748ad7153e24841cf868d12f9038e06580e307022602083c96508a6008c08381b9093e263427584ed084e32ac534845909b1038e27584f11cbd032e07181b312ca26044a3890b127606e41c183531c9608145338a9f0196257448e41b39cba030c4a3890b127606e45338e4b006606ca071c947121624ec0dc834b12de00cc071841d018606ce10681e681c713ac278898111b226044a3834b12de06fc0d980e312ca257427684f119b6255446b495d89da13c41cf8e62929f257471d894e92af38fc534494786d60d2c4c4896e928b38ec4a345bd893e39044c641b9980a255c60d892d01f2258424f898d0322307c485893b03723b8460c85db087e25944e08c0112de25144c482050b79307e4b08c05093e263460d8957125a03e40c8895a98372654156893a848f091c1e0810c8b7b16f45b24961932a306c4b04c1d807a300260dc2a91275300610a8e28837330040dc4c19800e3662602c93b052e2652600c995054624ea5d1c2991a55270627784f106d126463ef82e10ee92626485836f12c925d6670896a92b700a408d49379d06004a1a5c4ef09e20d8208ac023022a33bc1a549338a7e1504499893692a713bc276895319c225d24acc4ef09da25646708988926738ec49941a183e635640d04955879625e2477c95312aa0f2c4a845bd9c9a24722dbc9c10f5506f6459877705ca) (q (ReplayFast.packedGroup 6 0x16403987ef01ae106c29a841b0d4a0f8246fc38100e5218e6e880728fdf3acc03945bd94e62e0c1718729021e2aea2d2c5a50b7a0ebc1e08ac68fc72e34127476b8fc62112080c0cb023d03f608080fc8903120421e471d85c21d5a2cac9ef0b290b5617082d50ed501ce02c80730fde24d2039c05900e6371c38e47ef926624c23c3c78710ae04243dd47e385c21dda39dca9708b90fd61fa873a8e3b237c3154717821205021faccd90e7a0fd447143eb87d6100c1f4871687d71c741f588628f430a4c1548b0e8ea3264442142e385c61d443f187ee8edf1844175410782d207fa082c225066901ce1d189430ede252402c8e8d0c561ddc69f824f04a6089419a8105023a22a43d08ad514322b6c5788ae100e62b32082ca4704a6041432c856317020b4408385130b32358c22e465997620bac32c41078ac618442f982d0820b041443b8029020e393a193c32710a9252617883a3128f06f4111410581f204124a2c729086e24f24a1c3a314e925064738282927f07cc22c493b85c21dea2cac1090b291c5642e87150816216a49bcb7316da28ca26fc4df1ba6136a498c0151262332a49ac2671267093c498cdc709fd24762df891c925b1754210439b8736371a26ec4dd19c21162494c07904aa0b3a478cc9319951cae136872a91a73c0403388d291c3367420d473b8e7623841fb88f09247209c38388248883110463749218fca21d416d877a820f074408346ad8d5a1f8248ec6e111a624660058d0c8d63117422c84c3087919462df82d08c57024c4044393887e0e4a1c8c6510c560e42250c1af0329112e250844a86430c8435847bd896a1ef236fc4a7179509be049826e8393072436f415d8176057248bc3f7198d16b62e585ac89830cb4260417d831205f40df466b8cd630e453e83b518c1245648a83b316e124565f0839f17d1244e61b8c3b08a22b32488c45908ba132c21e413982722ada485c1a11855241e321806702c603ca356c6ad0eed05be0e2816e91af05246dd48d191ae234247dc2a905262c4a47ac781109e0b843f548ef91a222bc25c88c091db22d425b87aa91d7322c16645ed8eea04243d44445888a17b461a48e7849e0bf412948df9926093a46bc84f064a1eca448c4df09b6120422c487786561b4c22c478b85ca231219fc33f0f1521ae5918b65179921a61d38bde900b22cc2a488b48f9b056431947c993ba0f044f347bf8f66213c18c888a8f1b05646a844d78b462f5426b4773967a20fa3b6ca0916051c7e64684708dc707343bb45eb987e17ac61981de895f13cc3e484ae8a7703fc21d44af8a7612bc25887c28d8b12cc25a87b88d67385436446b18d662062043c087072d196e04b809d002517861068545940227d2280c9e3041a2c8a278c31f100913b66078a5507822ff2256c3b307762942252c3210f390e4e688893c82b7056c1c9449b85ce23b447384a50f810b9e256849a85c72e6c17382e30f090b9e42982e70eb9107606580ff08b10db61cc83a2869b294c1d788de863b23fc193831d11210c8e707877486430c8419187b8867f1e343b981a70ed908ee06c86b08273107419f82a315cd02b60dd8c9b04c502560a48358812708bc04980ad04cd024e28a8c7f045e08ec05680151d06396404a836d027208541318d9d04be06c40dd80bf04761394056822f069a13b41bd84f1192601d40558ec50db22dfc2d98473015a08bc2a2809289db02b411d822f1d8a14021a6c0ad045e0d9432d8704827302b409c84ec812b145c0568095042a367421188d906990db610b836c812b31fc1178015015a02541b6821a812b02b40f581f70129119e2338090815b31fc117823b0bc202b417880151996139407746c180f2163e64582ea84d301746a540ad816e1784117823b0d8202dc2f0822f015a03746e785e70226163c111834504d102b611780ad004e37840a7c015199502b667280ad10f2202c0a740ad845e178403f80ad005608ec117822d05fa0acc13446c183a2025c0bd809d05ee07a426c46b181a6032c642468d99ae05ca33ec5d5195119e610b8b868bc31454117801512f607dc10a8cf30bc108fe1d28c568273011c11f81388cbb095c10d465b968608fc294465992f6195e2df85b50aed19562c38b5c82df04240b7463b914a210c2a488a28b8316642e0463381ba035403c449f801a127a311cb29160e0a64544461f97ba108230ecd9d084114b6593852d157918462e881688c0329e42ed42698fb209a442845f784aa0b422f7c2c3012111be0cf846e8bdb113c0ef45eb83be114c61f449f800e127a159caab0566188c5ad45d988a629fa2e1c10f0a3b1534579423381fe10e204ac4ed045e1c4411980950a3917062cd80908b7b269456f45a5942a28741d38a168b27114c2288c3686db0db412f455199b215422c7caf1047e2a522a8c4010355151611f845d0f2210dc2a240959bbe18ec36288f5012904f609e8ee48a831754282452d852a2e6228fcae51871147638f826b10ed0f2e08a818302f20f2a285c0c1084113ae27589ea8273283409c8bf289ff324c1d144f18e4a09ac45844ef9926280a09cc13915e113b637b826b0f0513ae09c8ac289c317442cf44d983fe35e46458078893f003c469438f842e0e3a120c18902fa01e211dc23b04822cb223ac93d0f211126434886a883b) (ReplayFast.packedGroup 6 0x2caa1f0c37b07c10f9e0e183e7164121a621081ab02710a6e150829b05462b12233c45508cd18fe5fa8bc105562aea162c11d144d03f607e827c854f0b14153863f15291fe63fc88688efb06d445847338efa1eaa0a9c8cb0e661ee2045c15301150b1656182c51659232e25484bf11951cce25387b087fb0ff439947318e622352471c1f9190503c608b80f08887317c631844318b9237e10c800485ff0bfc19a40f39b66060c0bc80f28603002c18046dd9b3a1b7239ac2270e691b7636e8bba91b7242c5a747a18f422d3a1bec37d084906860d08bfc91a732e40c2406180c20012467c9d5174a0dbc5d5443d88ae1cdc21e452790f2149a1b1cab9017e03041b145279de6149a437c1b10a05190e0c0864290d323cc25488fc8e6f271422e47359a4a0972399c7330e6e100c1ff87348497324c1254435886a24f2431c41d122120b60ea8b4a904736744bd841e8dbb324c36e43f58fbe0fd4391448d90f22a94246480180ce2e0a250c11909411ff605180128fef176c245c9e501ea03dc31942e790f23aac21040e785ce122c07346c58d8a23b23f7c849110e0c643d64551819228c21fac26d114106ae1fa8551035508a611487548ee706dc0cac1b103291db669282608e7f11fc08f8c8b01f20b420e0c1c10eda23fa1f4ce1f170907063b988fe8357070439f83e903551f6e42287ab063222123d0cb6518551cce1fe873311b51c761ff898289f31c744d5447f80123802233c4f908fe119c682430980f20c241a3475599160b4231ac5830869128e0078e2889370b3c31a44418fee231a167c441089a0b3a220c4411875039e17380e70935122e24d84a309761f2a244c489165d040e081848a8e9716c4281471d8f4226ba244c8fb16be0a3c5db42938e3a1d2c14984888e972ed41478b5a8e3b30545cf829716591c5607e8280859f110c6184239859e1c52103c239040d0b3e1678b66847308e45aa82ab15251c6e42988010ffa0dc43aa43a187660e845fd470f93b6032451f46c393c61b0c5e6470197fa301c1d38c0e8deb26b42298a0e8bb3176450c46e193ea032452f46c386de2f5a356c6f50e1e1c2c1b887008cb3213c3c082e5119d0f0e1e18659077e0f045fb4659949a0ef4525462d8b0a0cc22f5c62d0bd60ef44344643822e05dc00180128c5b2f445fb83a517c117ae5e783ab178d0f0e5e88bcf078629022decb7d05a90a2614482a3051a26c2144c9d9051226f22c6c65509b5128608b8c8285ab0b543ed43ed922a2f445388bc8821b2f340868b22876b003c1f643b1876a0ec21ddc50107760844280448199ee2782228c3a718a91116006800f1046000a1f6c00d02c607a21f3c2a9177d0b6e04982da85df0a241518bb485b71f4c04982ee85ab0b543ae82db10710bbe17785008777082c4dc43b58b1a2cb414f8b5a87632c8c5e082a917e90d1e07e828285df1ffc38e87d285bb16fc6de42cf88060ffc38d4291945622d213bc3b5180508e615489fa840f0b7459541db8da6019a0dfc6c3076206fa0e0c40311ed06fe13b8c3d077629820dac72507ee229a0c4c831167505f66208297174d03ae5418a3d145d039e47c87c680e7344406b40698222043c3a5406380c62112033c2910471018e45a83250f5501660da84a0807b062c0bf8078800b016401e8643007601a401381db000901761fc886e807f20cc1f6882c800b017402c803d00d2036c283803d00d2017402c8643007e00ec56480d901e6036c0138d2900ce018c00282cf04461ab403980e7040e0d1c3f687eb080a30aa039c45d09021162031c05d00b200f4321803b00d2036c0138d29000a0b3c44a8d1f14c5001602e80050aea00f403480590c8600fc01d8ac90142036407980271a523c044698eab05de2ef42dd8249120e167c448845d01d5017628d803d80b2009c01e80d900c60f9c02c8027007a0364031891906fe06fc0d78ac90312111201ec00500b200f4039805d019603f407f841d08a101ce02c802700c601cc1bf81bf00b2009c031803b1592070448c817d1386055c4a2417d80b2009c0be42ef80b2009c1128d30837f016401382ef01b2018c0df83e78302270a0dfc05905de036448c81bf07ce111621c844487cf016401380d9000a0f9c1bf891d1bc50bbe02c800507ce009c01e82ef01960174039801285df06fc02c803d000a0bbc02e80fd01fe114649e82b310910bbe02c81bf007a0dfc1778233088b24f439442ef9b420bbc2de43e781321b820dfc059004e06fc06c806300e6016401380d900c6062622e8189138506fe02c8005004e00f420e805d00c607040df8177138506fe02c8027000a00f420e805d02fb018c22e817d1385017602e8d5081cf0b4c1678920800b00145c4403d836e034c0df400580b20014013803d1762018c05b80e7002a282a0efc18702f601e20dcc0fd1b61037e1f3882c80e7270c01381770302070202cc059005201cc1c08d291ba2019c4ad811f1bda238206bc5eb03be1144222405980b2218c32c87ee80b3218c31680730fde037c06b80591b420e040338439127a237c32b897b04c2212415981b90505237e02c8da1087224f442482b3183a0af446f82830bba3aaa46fc2bb12f518b647187ef00e6237c20c806710c6175435885610c59238e3f7807311be106403380591b421ac246fc8df1e02))))) (q (q (q (ReplayFast.packedGroup 6 0xb342fe486b831e168a42ec75505a2027c05a483385d22e0a413c46f1a2120860aa8c870619207e1b18dc68f830dac030843f01260eec43540f781ee1f0240dc0610eb3012c178471d8e3a1f6a276cd230eb109de13b84ec8fab10bc2618df28f9f360468347cd8ba2135a3c5c0151b3d1cee2298d2e8e67085c00246e78da6376c13f462583d207fa18fc57f063e1b9a290c83f1b822132228c45118e50f9e3bd878b109101665ed805883cb0f8c52481e507f90a5655a8b95052a2c7a1c9c393065e168c393818f01422ac426982a704721f144244393865e168c393818f0136028c050854f199e2ac41f18cfb06f6378c15384d310920e4c29083e687c30f843124727865e094a372c7271df91b8e0698b9c8a9f16cc486442988420dec24643e7909e20fc1f3884d0852212a21acbf5179a2fb42a78aba81db03b421a4693963e0e9c59343ab96321f3c56783ab158d0d4634983508cf310fc21c849a8ca335ec00244a38946388a2a7c0230a9d183e0cf8df304fd1806372848e8bdf0e1c48b45dd85d216f62b18d92828704a40a145b7831e1fda037c0d500de18ca2cfc4d31de112be1bd836488ab11546ff44978ed61f8223dc5bd05c5034e002851501a50f3637188ae869715841a54219800a085c6ce40d9979a38dc59140d3800a085c1e6806111c2034c00282190445034e00282171b3a11ec00282170432001402d84af049e034c06c8497049d12be25784ff037912be002805b01a6036424bcd51037233ca23dc67900090f360028217079a2e1a1dfc3bf14f50f3623d83cd000a086406d8417049e324c501894688f7145400243f9985e30841d58c2c87b70ef43ea43cd800a085c5a2897a877f0efc3078c38877f0efc1de8a7c86cf0dec48743058aea146a109c4c3085e2f0c28185b904250af604882bf04fd007600e88dc84e30cf4438415382a61cca114cd9d0a6a17ba103c79909e60efc0c4404b8a2a012a0d0c18d0fed066646a884e815f049c0e285cb04e1012e05788fd042a2e1c025811d085602bc10a82d30332094c18b824f045e10fc0728201018625ec6ce8b77044a16d420d8335146e0dac0d0824316ca23ca0d0c5b7115d066641680af8332012c0d08517009602840158e4f042a306408e822f033203a410082ed087e0b4424785b30b7e31c405741a1945218020ccc04b0056035406e87f700de01e404b8ec682cf0fe440f881a815f0d9c46983db14921e82025c5150096209c10a8253170d012e28b82150402012c05781990fe603a40b38d9d14920d9404981f5104106660258832815f08546ce8199009606844138201149229ac10380ae83430264413809f05da322c126821501aa037439d86330ca20c2c182859f0b6608a2057c7c51392236a025c215170e07544138215049a0bb40578099013e322c78681d501aa012a0ccc827095e168c10a8201057a1fcc0cc849706422ffc6ce8a4914d6081c5d481a0857b037406a84af104e085417683cd1d560af44bd85bb08f617721e6c0d5079912be41385a301421f34672845d054e12bc421805d18bd1f3610a88e101ba0354413824d013e026410a8f0d05da322c025c6330ca21f341828d51091e0d840254651868e19444bd48278a2e209c0728215105a238242dc2b3119520ce10a88e0904f209c10a8b86904f08541248eaa904b0eac611405d904a0fec02e482590b6101442e48218f8a1e8240fc82107fe207a1fcc82507f20fec4194825904a101441348d5839a1d7215ec2bd11aa01e2272c5bb09ca332a47fc6cd0835218e22e8241191a218a39dc09901420bb464588910c6513c627888188d9f1cec55245b78b6e1b3c3d587770212211247ec1d1169523ee74281c08d9f1eac45886cf0eed23e617e80fc91ef16142e9859e83c7090c10681e2864f0c9c42148f3926e090c33481e28f972a4459c41e383c61f2a270c58509c123be57e830b1ce520f641e8bb916c20a5457c41a183422caa476c0490025235618283468d9b0d8c24643278d9a1ea2190c321064d234e1b381f4890b024c403423f877a08fa193c3270ffd021e24280868d7307041a644f7869a13dc1548242869b0d3435c43f387e60392091cdf302451fd64eb89bb052e28423cbcc5b169a0a5c5d744f3976631d414b8b5687e71fd407041e79aa202d206fc3f303ce037c41944ab8f2e12aa24ec4f30b6e12d424e48359aa20382256c18d13c909de2568276905f2bec4db8203137d09de13b8a568f9f0ef41d38adc8f9727dc4f883af133911be6d0846e8cdf0bdc17644a583ee3672193c327094901d603a866e87330e6424847c182f2046a2c6c58d06691e6653f8a3b052e28b236bc4d3023919be015811e8b2f0e0410d43e787ce213a00fc799003e1f043e784a70f95092e535824a895f12bc47743c7878e165c33786d690570edc5e2449d8f6612743d8428785361a9c143416782ce2d223fccdc305351ef64e188d28f331ef43fc406f835a01ba255c835105e12ac3cc470b8536393c143435796f20d5c38583f71055066e6bc819a84cb3b040dd8264822f046408b80128e1b005412f44018802248a383c2a71195100646a870708021c3246ac70b080620ca465c0930ffd0d760fb821e85ef07dc17b429b8c7e0a6c465835d1515232e14f829d15310f9e0e7871283870f9c0e1829f0546) (ReplayFast.packedGroup 6 0x3c429a8059112a0c0420f827d019a03ce079895a819b04e4296829505f6399c39e80cd1485079607885bf0c56050c0fb8d91193e0b2c1128259068d03c6315814301e207dc6c88263044a06ec10d851705920c0414140f18e4a18ac0f28393116a022c078868f00b20c5c3bb8093116221cc4428275034e22cc10281eb056a190431e86770c8e09e46d2821d072221e448b88a6840b127c0a18d9d0efa146420f8db302710796078868f00b20c5c3bb87ab0e4a04244398885024e09d406289270d4e2532078c62b044a097c07881b5814a1c92078c217028501663bb862b00b21eac08480f101ea018c53287da81eb2b0c4f2825281e318ac39280a5028616fc078822100520a6a078c5350eee01643d581090c561c94052804d03961a3c453887309d202cc19e81270bca05240a588851d0a22b202cc1b50c560e4c39280a50eee050c02c8029040a127c0f28173094203d407c80f1061a2e4c2c8888504ea21ca102c1430b7e16ec5228885044221cc6d18204844307dc6c882271aa501660da862b0e4a02943bb8ac3021e22a402c85b50a6a1df430f8bbf054a304202cc62b072623540268777093e0fbc45789cf03ca3a6c5df88ab08420df402c8beb091907960a181bd0b7a1a3a0dac62b072623540a18291116208946b3830d02ba291443c8d9110421dcc0cf85b90af216ec453868f10e6028c12f85330e3e07ac11088aa819f07dc10d40a5811602944f2824f011602944f280cf062e1ddc3d5810902860894442821b03ee1a3c4398da3024e09d44a680c4819f022c0a18251044a1f6c38781bd0d1e158c32e8d92814b1ddc04587ab0212050c10d814303ee1a3c55d408b872622d40458845014a033c28e88a8819f1ddc08788a9014b2e7404580cf014a10842128e9110f2030436783e0814b033c1c981e5173a21140a183b703ee0294194833f0e4a1a3c04581d30a2e225420f805310f203044d388f90fae26ca067c143076e07dc5ce80a50e4a1a3c422808b0902092409c88791b9a06aa052c1e5173a050c1db81f70d1e07e40f5808b07260fbc1e580cf052208944588777116621cc4578879036a0292067c9db177e033c39243ef83a613446898d730ffa06721e5c68f108a108443c8225052209fc4f641e59bda2e740a18845011614640f2842502710ede10d81428117050c045821a81e306f4415408b82862e7404580f103ee0e4c42283cb031a0f340de83b70e490f3628a814287970f2c12a824c8797351c3fc43b7876e27a2078c257173a17cc256824c8117050c0fb81f915fe128408b80f11ace21142dd853504ae022c1ca8e8107961fe21a5c0110e690c86402884485f710241f7873882e7238c6cf414382e6050c2b38aa7044507b60498501021905ce557814394ea034c05b8143116618ac41487ab116a0d2c046809f01320f3424c82fb19ca075452e8f0d0baa22543f08777114e01540f683210eee07140b98171123a052c48388ac83db0f8c30386030cc61a2453b88ab0ac2323438f8473084e07b448c44b78a6a144c52443cd916619f417dc0d3016e18ac41487ab0eee0714458834b011a050c45a88d5115e0ae41e688850db60bea1e6c7771a9214d440583d110890d2e0a188b501a602dc31588290f5623543c6882d07c60f3445782b911621ddc17d8d49044a17cc12e42fb86b61a6c35f8cd50d3219143ed88850afe0524302831f0daa34044818697097a3a2c3148dfc85731b144574143916629d4069862b07261f8445887ab0eee07143b5884502120ae43ed88850286126417d878d105a02d41f188af0b9e13b441b849d115222ac2b080c685f7052405b85d1011a05ac301864505f612dc13042fb843a09242d082fa828729d431583930f5622cc0698845057222140a487db0eee22c40a18dbb19aa1a6c1a584b7199609242d144b78b762b6215cc2250656161415c8d0702ba3a8c3a9809f05d61c2a0a1c84514ea1ddc31583930f5622c43ed8885029236ec303860319aa17ec32286890d361a344568613084e050c1a5c0d30f1a20b41f18be7115d050e53a87e10c560e4c3d587770ed6071405b88b3013e026425b887904ba177c1a588ab0a26050c44a468d9162131426488af1152173c27644b78f561ddc4228109043a09246a18ac3115a132408e43f180aa269a0e4c109096e0c941f881c9019a1a323c4c38507bd1d860b2811d00d20edc579406982ca24743c480690ec12476084810b10b1246623c88ac868717442b0834284f7002c13d88ea87b72b642c1843c874b0f6c62983a518c923b6715843111d911362268af28c4f0dbc313478d81a603923a9c0b7044a09746bf81f7013e00147514313844a098412e81f90b761d4c3c68312922b0cac47b47cf9152231c29288c2861b089418681b70f9d0c860e0831706422446112824c8def1bdc4f78746921f0c64390471d8e3a1efa2c9c9130b26113c63a43db87660f6a479c5d311e524360698e7a8b2b0c942ca46438056190a148c2911089242e2f68842920f07542618ab291e7160c4e9472781421c9a188c4c706520c42326c253064115a632685688def07140e386f691c3012c17543438aee034c025403f868600fa46dc42b069d102e44f840b1141235645885c7116900ee07782da80732734702803900760902020c9c30082011412045fd8376)) (q (ReplayFast.packedGroup 6 0x2a3c4c24087810e01aa001c3d306ce021c20d84fd00050a460ac802f01b60a441b58038852b264c4c7892b12ee008c229827c852305644c98291088e114c4c28a8f12550a464c7802f02b2264c148892b004611a413e89850d7625da148c027031e122c08d427d84fa32c42f441599236263c0ac896283a7131c0e9874b1cfd0a062ea8bee806713a4273803306de0d0213ec3a7071509e6049820d11b909d62dc8309059908fe11f8825187109ce2288c3684b30b542c882e2847b0e0421241ed86d619fc0f6423b96360f04593422181a62d2a102ce09049d07be37c890f0e2507960268728825f04bc6a841b58f1e10b43e3416d81a628a20b5c3ad003905661e0801c82a73544642882c827b02442c18394824b171c6f340af820200a401580e080bf034c025851a809b013402f87ad023a319c45480af024a024c40683e7118621243bd8061027a05ac342888711820c644cc413d87ce1f9417889a7041a2a22057c1250ef60714049880d118623142e583e7113215bc05788bd10ea1a5409e87e505e200141f8413d82d612941ae86e71d32012a092c8c51092231c2a48af280bf024c371880c809b013402dc0931019013605b88c310921dec0ac88c10b9e06d41f1816d11323b9434d86bf02a61eb4050882903a2359c026800500b6017c32888870e4e04045f28079118e110424c81250afe16bc34b82a50279054e3bd88c30b9e3b9434e85fb0cce21d40e687e503ee0ba40a941cd80aa0b8438b416d836a0f8c46188c10b9e1dec0e6884900c210545ce88a9116e1eb463384b50a662cd434d869f19aa1ad40b6808d1d4606e44438e5b0f9e14f20dcc31911ad05b61e8816d118e051c0dc41b5918623042e780b710921dec53787ad023a319c0da806101ca1fcc454808d07fe0f440b688c70373052472d8886836b230444c840515c105660ac850682df3bcc293897b171e0894222846c82b317540ea8503082e075424c8159116e22a426981ef023a319c45f8395070e2b6a0acca5d1132175446188c70f9e171c0ac852701a614a20acc8b7115208741128c93110e315c36883870f5a28d445f40378a4600da0a2c5a30c5a16720a1c623028608f45794143852e2a8209dc8170eae2054207880280cb127c03240c7818e10bc2494139889e1132052c2a315e5022e18e84f10f29016611d8004803b024c404801d0272029400e8393116a22cc02c814510e5016600e8393108a20143bb88b511661714169813b0376022c6ce88a709d21b8c39286f30de222c43be853300b2221419d857f009e15a44558555162e1a5209dc08b1b3a229c00e86e30e4a0e4c45a86f30de2359c442833b04c61df4052852f05a604e4459813b10e61ddc4228321009e1b9445588af0d2a074c1a3413b916604ec45a4139803a0294169808b1b3a050c3718725072622d409c851910e61ddc44a841f024e267c5b788ae811700740a18215042e022a0a2c059110a04ee0d3884481eb0cbc558406980120d2a02cc3291221015e194830c803b01a40da806910e6015c07a801d00b223540a184a503ee25ec297813b0c8e05144594153993e03c20a2c33b116a229c455857f09d2156c355413b80ae050c0fb8eab043a016407a87ab1ac204ea02cc057028601640fb8eab044a221202cc06910e500763bb806901ea015c0a18059003a22141128eab03ee1e9443f883b0ec215ac0b7887d0faa21ea00ec01d0f5504ee0f2885e803b1ddc0348873003a2112034c7770f56071407a81270562051402b81430d1e211408480690bea0562034c845116a1eac442833502761b2c0348153120e0ae2034c0690e5905661128d491d5616ec0f581f9056a09cc18a866502b23544751414580ae050c18b810d0fb5016602c87aa81eb03d43d540578f56015c07ac58b00b30514422405780b2050c10a80f5108a015c5b4833519721d0c13e8d4d00cd015e3d58057037103d63d5805902860ba43bb884500c604240dc80f483cb05143e14057828a0c942c587770212015c07ac33501e9015e09c8143044a21e412789c31972279428c8895083e149c4e6828100ad06e60a2822503ca097405d81b91a9a093a0f2c143163a01620dcc1b915e604243bb41b98b1620120a2c8b50afa0514442416b865604320a2c14502d606d609c887282d71ddc439801d828607dc08481c5037a080404981b90e4a09bc755897b0c5e087411385bf0c2e06d418c814905ea192432586390c120abc00e816a8373050c25288a709d207dc084831905e6031409281291156159438441b584e6217402f8754828b0f343bb813b84ea0c640a481430402071408481270d5e051431e813b0c8e03142d582f8828b0adc459413b84ea0c640a486410c7a182431b864702d60abc0a282f48273050c17481f7193e03c402c410d816e0c4a078c0b71b2207dc0dc822712f6321432e40a58126029440440cd81a63392052c6e300b321143bb862b00b203c42dd853503ca1a3c066822506521bdc3d5810911621c9443988a7014a0cf409384e90166013409d85e50bf2051c0a58671062a22b448b819f0f1103360a1810d042e0332086c1b50c55033606681e50d1e18ac12e80bf021a2734127410d82860804049810c819b03c436e81e50d1e14d402c862b02860804049824904363adc066810d86d60432066c1e50d1e) (q (ReplayFast.packedGroup 6 0x21e2158c190b160ce4049879506d6030c0298d951b66021c4cd408b81220384016808b0e22031c1748303024e084c1698093102a173c20382fb0e09024607080930e05022e465808b050a0b92045c5670b16175c07082d302da00b400a82ed05ee07dc34a85650176097c045809082db159c10980930a921c0c0e7816c85f70a1416980e1005a024c10a85191b3a0d5c10982e511961c442a486e5018d0a1617d8d9d01c20a14210801504be00745a983a282272d6c63b8a7f048e30ea070c0e1005a005448282ed002a00b448280e10126031c330822281c3145401640cb8196044c64280e08607024c40142fb842a00b217cc04b04450bd62e5881485e733cc11142e58126206201fc3e31a8a00fa088c1110f0d0b6e172822285973afc11142c98b4a007214fc75904450a7614f829d15e50b1e5c187331069008e64d8222804305e40c18078802f008c01080168347068c2698c190d6e06bc20684cf06be345c2578472805f130c01740f18c9e03c215fc2ad138d0af62e88a36829b0fec1f288ba81fb2164430886d0e32219c42088650ec62e840e5814d067604a407e8690856f1a1c04b4267807a04720f3c76f05e104b609681e6845b0a0c12c422b927a01320f1c3b503fd053e3b385250ed1022e183822c811301a45bb4087811e007201dc525003900b6133800505b6053c5c38015012602b415b8575007615cc0168e7311de13942c285870a260c1c3198485145233940fa84ab06c62f646448ca70d761224465402d84ce001416d82b70ae6005401d85750ace2e1c0a782550186024c3c68b4b1d2a0f8c0ea8795010e013404481e30116144c183822b090a0af41b18c89125e23b4653816b08ce00b215ec8cf16860fa44e5408b84ce2e1c0a78255000a3a540458cfd05730d3400e41e384ce053c0028015007615cc5c382551d2a0224049858519fa007427b81e30fa1022600a8b0b0606022419b85c102d50ade13380050eb20b6a15ac36d003907be0f789a10406268a088c2b502221d220cec4ff003900fe01f855e833707446b9865b033a04640cd4111821604443af42b58216043c3cf423393ba279c3e4830e82df3c3c099c01503aa105c2da8221014204cc0b78502826700541108099013e03540ea85bf01a60ad432b851b1bc6086c0fc8233019604ca15ac0150442035405081d501a6017c09782330196176a119c1d50466013420e86b0846710fc119893c8443075411041339aa22d2a097cac9016a04cc09742af87aa106a150cba900390a5654a845316b50a463498b1a850b00f4055427d99260934054427380322392051c0a30059029615080a484830e941fc403380660072104c1f50f4103661e1850901b107be10682091509073618b81e1039a260c13681ee83c3244413341df844a232a0e6c7d90f260c643ee41c38ba627ca0cbc2bf058e086a0b6c80f1026205c38185cd102904ee163828503fd006e00d8dfa818b006c06240fd8036183204bc01b0d5101de1df801c80c30d3c475403d807a0e4c00a403d80c200f403b80971a2e364a030c39300c2134c07e832d032e05b457588d901261c1409d86ac832f025c28c80fd00ee00f467981c3031a065a0e1ccf301fa0cb413f80770726050c46541978786007207ec5a3007b03f40cb83dd072600f403b806109a606ac0e188ca832f13345a88879072903f6266806109a610a467d403d80ee025c03084d3065e0cb40c8819301fa065c748803d0b81065e1f185970a3207dc679827f0a12050c38d403d8b32166c26684d3083621e46ce848d0d9a11ac01e40fd865a0cbc6cd806109a60644197807710d2232a03bc06109a603f40e6832f065a065c6cd80770b3616640d588cb002a0af41aa4077839a0cbc0ef816d01fa01dc04b4197839a0cbc0ef816d01fa025c0f080779ce201dc0d88b1d04c501de0cb8b1d00ed07860e6832f01fa018426984cd09aa062c21081e108e9077e07e8061039a0cbc196819303be1b4c22d80d70f21077e0ef81cd065e03f403084d30126232c060835706f1077e0e6832f02da19bc04b41cd81fa0e4c38341b39ade0bb20b6c515012d03f607e832f02b2094a07ec159012e018426980fd161a085400e825f1b3a108427f40fd812e08540c88e71065a05640e6825e815f37c4171409d84aa136201ec255007a167204bc39304ce01860308097013a05b406a81d102b2218c0b68061012e027406a81b30b46077c05081d1015e322c26080fd10b506ce0b6806101aa025c04e80db03a205940c9818f099a13541208c8d191606cc2c588e10a9e37c4679863f086908fe501801c839b33f40b54061839a018447e41cd83a2134c06983f2838b0e8c00e4159831a21aa09cc9130b2604e4577408781261c0c0ac8015120a056446580c7038a024c1788213096213d4043869d0bf6073428988068427024c4094159818e024c169881301261e6c0938802818f024c3ab4087802a024c48287d2806708fc139402f842616cc2d880c68037258c00d8993069200bc00d898a805f24e44c98025131e0ef41a8838c8037258c0ac802f13260a44484801b010e24ac14a827d08d21cec4c2865308fa197c66d803307a625b213ec36b06de000c4b640879212006c4c7802f13260abc1b5836f12da2a3c4c2844704fa25dc04083d301ba021a157c99308d2) (ReplayFast.packedGroup 6 0xe6006851700090036079800d071e009c032400d81e6003406985b500722dfc70240f381e6034c3998d9d083e050c00e40f381a632bc74f8219083e0ad2006c177004e003400e81ed01a6001410b8517143e049407987bd139104966ce812481e7081404480f282ef00740f6866a82d7093c386400d83da034c0d583fd06fe371a003c007001a07f46a941598a66173c107414389fe093a092c039192603ca08bc0091b0d040675483ff0cb103f6201872e81e7090400e40db860203ca032c97b00c9030612e82dd04bd02ee2758bc081631e0c3da810910a102a62da85b103ce17440a9409d828605ac151817880ff071c04780ba80fb1c041d08c0b073e300a03ac07f00ea12e4398407583ca027425987eb00ea02a46f6807c815337b4171409d8ff601fe03a8125005901d603a84bf0f2501d63f880750fd61e4c25484bb0fd2160c3f2822905c601f6178822280eb12d43c9406b8016189201fc879117100ae035807d03ee063c0158deb05d900ae03e818102ee07a403a803f005601fc08b850b020101fe03a803f00fe104203ec07d00ea187401f409b911a214203ecd9d031e060428185b100ea0634015827d0db2063c0c085030b6637ac03e809b00560bb439f87550c8611bc670845680fb00ac03a80a9031e00ca03ac06b007e036c025406b807e05dc015807d00d6163c319406b85e200fc0c08177031e37ac210807d005603043604059953a20ba01fc05916f606340c7818111be01ac03a80a1007d01d646f806b00b22dec03a86431b8e06aa03ac09b00fe179c200403f8336024c134803e80d7063403582f105d600b40508075106501f604d802c80d7016403e809d0c8601ac04d8014813b024c1008059087e082203ec05906d6024c100843f0f4101ae0bb81810c862d1c035407598c62d3c1548c0c80b306040158075047215cc015818100b201f470682eb0e7e027411a802c80eb06ec080405988fe0164015818d1b0e2dec03a80b105261122058c02b1bfe063c24d4075830200ac08080c1031a08e40158d8709f200ac23f81811bfe047c5b5818d020202c46c3818f02ee01d41cc8d2d02b2126c07e4239805637fc0158d8716f606340c782f1047a0a4c4248239088508f623f805980b2012a11ac24d031a093a116c01303f2367a114c4cf15b1082e1778a6c83db034c11e4133883204ca00cc01904f1009601282728023004413d40ed887e03b20b2c1650b29073e1b588d280df00ac0374179851a0a94543416b95e62ed4145814282c7104c2064125800a2e7208ccc190012236a089c16f083d036610589b4819f0ccc01e83308177149409240ad81760d9c0b5400b8582095403c40098016144c004400b8012145c0054087837617da014c263058201e2005c2f1019d00260678087005200ac12780ad1b3a00240258112801302b46ce802b010e093c06c80290016002428d85631282217408940ad8056021c05680cf0fc6094c08c80d900160b0c0fb85f30b8205ac497851b1b4219e41ed81e4823300ac06780d9010e094c05d8191049e094c11280bb066a06742cc859b0451033e08c80cf015a0364043802b17021f8a067c0cf02a70b8c1114119800e00ac0148087019e002c08c8153049e09540b181af016a008c1638a7305c205e437d4163810e00ac1278225019e002c116822282a7021c015824f044a1a9a08cc0870056093c11280cf005207b4353847a819f033c06cc087005200ac0058009000e058c0e78119046a33cc0a981ed01b202b43f1423582320bb20e7c1cf05da073c11a81630056002410a85191b3a108c15a423582c600a402541cf82320bca0bcc2ef051203242a8828d1441046628a8162815b021c01480ad173a0462056c235039e00240038117010e00ac00580cf04a63b841948179030605ac05d81f7094a0e742118db505060b4412d80ac819f00a40674235810e00a45ce41cf810e00a45ce8009000e045c0f2803d010e00ac1fa873117061534129824f1dc205ac05d8cf10052272a08cc11902c70bac09bc2d5044504660158119026e064405d4137810e00ac1294119810e00ac1298009005606440b58b770056021c127818302f2095403c82150016001c09b802319e60a0421240d9807a047401e802904360804043802b0016002421f851519e6008c2be8253049e095408c8a3702c601e40eb84cf01b1046621f82010b360362089c41f0339021e0168515005a021c08c80290056002408981f705ee086c0d8808b0d6e073c00e8b7706720d32089c093005a038438882f5018e00a417686b30605021e13380e10f22021c38888cb00560b94063854b005a080402f8112810f08d4016811d007a0ba407080930056002404580c711960b946f58b6f010e007477084c7190e1c141eb8413069a090c147860b1472247c5d74235805a038428a802d0052086c0fb830303d6024c38882f50d92031a0e7c3170c990726426885508f21e720dfcb0d1a9102ee0df801c80bf02ec2a4808701263afc111836b121a017c2ff8a0e8177021c048c0e10e21021e0708087012237b405d816d8126205205dc01d0a4a1e442a68c768123084c04885c9005a005404986ff0bba200a043c0930f2a021c04881c91025021e049879502120c942c585d506722b0c215811d010e1c0c6388907195208d42db83970571)))) (q (q (ReplayFast.packedGroup 6 0xd607080d5014203740578ac3013e026406988e1191618cc0a380131022023400883e3016200d4556835b0d363354734801d0f7214944488c16806b032c3c0401181c200d401b82e305a603c40084037806a0b4c5c08011806a0b54169801119e617445f78519057a004c47f4011806a010401b803d00261f3401b854f006a00f408e82d301c2034c17183e701120b3449e80110da500de01a8037009b038467982d301e20b8a01bc03505a617445c88037006a146416a4037806e166401a816f0c2200fe28a82d4806f174401a82d300dd00d600980d300e200d401e811d006e0b1447087590ac600fc56c858301ce00746338af5159e0eac1e08142807f14d42e04037807a00d400980d309ae174414f403581c203d407080d3006a013414f403580e2105401f83e3006a00dc3d488951106228419385ed096a025201bc01d006a00fc02a80b9006e03b463b405581a6159c14f4037806a004c4088071007e0f8c05c80f300aa13d4084869d0d32198c3448037012d03ce009881107c61e143c187470ee20af42e782d9063205243bf869b0b02335422583af1cd103b6009881107c603b43c287830e8e1dc415e85cf05b20c640a4877f0d320d642c08d3a81db004c40883e309ea1a6432280550556042414c87b70f4e2fc415e87b080ab0f8c009881109ea1a6c66a869d0bf612540a0812900aa03b40dc87b70f5e0d0c3c940ed911e22241a187dc8173127425a82bd0f6d025e3db87a7057a37043d84037882a02e41f18385074e0dd40b78d74806b004c408843f00e2105401f858b01c208bc1f18843108a1d7437586e90f3a20fc42884b50676173c16c869d0d321a843318689006e214c15e884d0a42184c2c0838901e6154c07686bd0a6232dc04b8151006a143c1ba40f3807e01c4422879d096a004c408885105b21a6434483e30b1610fc20a88430eba1bac374803710a60af4290838501a603cc63b804b074e1f6402a89f881db154c29f850c806f1a743638231006e150a008c1fb002205e201bc5ad0aae156401b407181c203b4649824d01da324c07080d3025a174403888e10ac604f474e824e80e3324c038412d81a61d64070832f058a004c3e0841a812b173c04a40ed81a603b43ac8013110103b607680e101a60e4c00e81d901e61fdc55d823305220ab410687d881e72fe45e983a717c503b606982f8807f00fc00e4089826204b201fc03f0445013619584e0807f01340698759057a00f4070803f065606fa01fc0130f7e213c3c0888b0f6623240a484a91b76180c32286891a86355410e803e809b00f4009811d009a147c4278013007a038406980f30eb2174426b804b01da092404440ed807a004c07680d301e61d642e884d701c20cac026811d15e61ecc408888b11d2180c33886070bf6233429b878111c20f8c7558879057622e409783a7151904be1e781a9027d03ce08e8abb01db03b40da40718cae332a009c221002600b405080f301aa075420c841701a604cc182851b0a0603bc2b98139025e05cc319848700e205a412681a10b822e5a0b9c01301e600b404c809f0b1d05a61858589004625ea09ccef3104503ce0c081730026035420c8417005a0074099818f02d204e46a38823199609240798abf13fd063e140836082d3004c099802d013e02640c085d501aa07540c78c8b04ea05a20c7c01305a90606009815282e7105c74e88f0802703840c0813301aa07540c7824d013e02640b981f9083a004a0c7c24919950606099897a82430f9c11140fb81f604820bccd5104a505de004834e81ff245c6d38cea81fb03f475440cb8f6604244274013809a004c06580ff1279053e6ce84ee8287334450d4139801a1b0a09ac2250ca90496424893b0fc90226016823f00ca0222089c02b0bb5043e0a7801c82172c441468b5a820f08ec51140ed8e9a042c08787a2815f0024071408591420fdc391407d835629ac120406580ca085475d802381e6019410a802310f2093c1c7851b010a106c03e810701de29ac25b87df003a17843e5408580ca085401180af01e6146c2e888790586021403e811304c21704437408591e601940578215004603cc127851b0a4e0b0c08380ef15b2021477080ed03c9041e27283f481e7019405782c30046095c2e08065042a0e4c28d80f3023a002408d843107b503ce10a80bd827211740f240af80ca0854175406580ca088a054c169124901be68b857680cb01040fb82e31702010616a851519e5008e011851503ee33cc01182150445008e032824d0afa094c12a89970a9e0e4c037802301ba027c1a388eb03c602a45ea40238b46153c0208cb903fe0a0c16680af004501be12985a3049a0e4c6668255161a326c251810700de019c5c1825301ba354407f841d045501be03789e480cb15f41298997017a01f41c980f3007201946a6880080cb2c343ac81e70a26160c19380650039041e6df88e1008103ce05e854f00fa0074079839b04960b541f640f3859a008c3a8851305c502f62d1857d1bb2093436986a7003a02f417183ed07722a9426481e4817b153c6f8407d80fa08540fb851505e501f601c836b0a3617441c981f51c56322427180490e822f642b08135020e161403e85c1017a03cc09a851b03ae01e4081897081e71394072407d8a36168c4b886bb04a5019613b8cd100f9) (q (ReplayFast.packedGroup 6 0x9fc1a38007031602b422d890100c5008600480210306011426c406f813202e414340698ac617f2033c5d512ce195c054825e80c701cc0f240618cae1db202cc25d04c207fc2df80608097149429e404381f2044a01fc24f004a0932014c4d3099e022403b84c5122a10ec1418cd1004a01bc0448c79127a007401480670ec6012c02989d08053018c3dd88570632224a013cc670fde2b0a012c017007a064c0158187004a00b41248879013200a401f88790182009a01fc0b7003a15044058ae3096601d405588cc80530bc4012c03f002e00942da85b302f6061c02182ed005207dc06781bb1dfe1c32021c249036500fe2ba8024804f2dfc00f4025802e0094124801d0326061c013850510f201f2013c215004a092417389fd002d009600b819316fe022a00bc025004e005c04b8095007e145c00680c5039d00fe00b8097042a1454176887904ba145c0218da0804b009403c403789fa0212012c07b002e025c10a825c802f028406580050162005c04c8085006e033426781e4802f025c43c80b700ee028400e80cb000a02c41178095062e0234042803f018a007c0f2836b08b2130c1ca8069004a15c400b80590a4a1fb4295882f16823004546809880b32d8459f8b05169a178c39d40258ace0dac04283e3003a02dc01f8499004a01643f68b650a4a171c1e38c410af6186c1568ad080b3007405b803f03ca021410680591b4213740d2809880b30dac0ff85a700b101a600280a1010a02c40448f0300d1028605880cb01a60dec1b58077012e21e435180a10656026406a80d983ca24f436982b281ab103443b880b06a9028600e800500ee08bc05b84df007e079426183950a8a02841068b370f9502863f680a10a4a30ac40e87cb03ba31a201fc51f007e14943f640d3812e149a066c09710f2007a065c0b10179031643c80328023004407e407d802201f2061c01101b50306008892c817f004473040bb8022073205cc01103c102de0088730816b004443440b180222792057c01107d502ae008872a8103004404040a780223532050c0110df9027e0088a72813300445c1409780222c5204ac011138502260088cb880f300440534077802202aa038c0110845013600881d68097004438c404980221c4a020c0110e4100ce008841e803f1084008c04900ee297400880d301ca007c0e880a100e1007e02680d3009601e40698779009a0bac15d802d003e01e4020803301a60c3438e8a24803f00b400f8249008200cc43c880a810b07d41c1800c80e300cc069801100e101e602087eb0fda00cc1ff87e080ef206c026407181d21fcc0498c0901bd0136026800d044601c424b8519037901c602080710066146447a83ff0fda034c1dd4071820200ca037c0d31c0901a621c80110d621082031c11d02222b0a02bc0110849013e3bd887505ae2122019c03301c101361b58048803f034c00f404981c200cc0088049016e2d8c11b404981c200cc0088099013e01346ce83dd1b8e207c0248c8d02b60dcc6728236809b038400e8033029a003600680e1006608dc006804180220332006c00d10e20104451855d1142172c13887230e0a1dd40e5812700c6210c2888899009a229402781a707ee220c6c78896809b0034020884306460132027c5cb0dde1bb439188a50c76069c44182251b1e149c44b8533009e226c3ea889d08de059402b87a880c7227c205837080ab089419481551ace20840ca40418a2a0fd2006c3f50a2a1c141fa81f7001a0154441833b0eea00f445288a31142129444b8533010a1bbc37687231086013c300889a801b1ea403183f503ee1dd4006888307ea12940fb872305a6210c02081291136123c3738283001e0d92031c70507ea07dc034822504ba030405f857d02ee18ec4858af280ab08945808a44809b088c01e87050afa0b4c3d487750e46220c020812710e10106084831901890036006821a807f00e401a820d0dea27d201bc93d087e209c1594035852a2cea019c011169e00cc106822f002230ac4bf86190c62030c137403381a60044503401f80220392009c07900420bfc16840118022004c2b982230022004c2b1803e8027034c3ac804d0445004607080d3173a00cc0088013006a2a8c00f823e806b00cc00f801101c2004c08c8035006e1054649858d04a100de00481190856306400f80d3016a00dc02082d30a2a0962020c223001210ac60c8033006e00d400982af090603ba01ac03300121154009801f002200d201bc0d30eb2088c0308cf2806b136c574801d07be1ae2019c077003f038400f82490022028419a80d501ba004c069803309b616340b0863301121c52019c0e1003e092400880a1066a00cc07080d302c2195431980890c1d00ce6688032803f038406a80a101ba02bc04c8035003e2b0c00e803718ce1a944ff403781a6010405d80368083084406c403785360384050801100260f8c3a787650ed2043c3a2831f021a1d6a00fc03501c2035405080dd015e004400983e311a2018c556803709b6334400f83aa806f0384050801111f5007e03188d11022136c00f8cd106b617ac34c829d0d12319c2d481c8806b03840508099013e004406988e1191618cc01a81c10ea60c3201ac0e1013e026406988e1191618cc06a80a101ba02bc00880131586319c01a8499003e116c0b081030541) (ReplayFast.packedGroup 6 0x24c01c86e10cd100660198017008a006430a8621041a001410a80490062001410a816b05fa09fc15881f080932dd41568a9a808b00e44d482ad13f1010e15380168083247c00e403f8bb2091c28f4035804a0a9a009c013044500ce11180a5002d00a6353804311cd008e14d80168023004401484fd0b3e008c02080290022131427e803509a624f429d843b010602241644023808200740198023004a15b2011c03509a623dc0114033808200d455d83e71716013a014c029007e0012014c029042a00ca01fc51300520f64019c027005200cc28b82f0806700446ce8032805300fc11180350ba60114140851500520492022c03f044600d42e9804500520f9a022c223008a087c67940458ba6134c0328144808300d42698c66807f1b5c01ac4cf0ba6134c0a280651b3a133c2e98a37002200cc0d1843c8053167431a80d68023009c269840d00da0074335811d006a00a409087c50022088a01ac4d3081a057c00e866b0112047401f851f127a1f1401a89df086e0ecc33d835f015d00fe1f3851719a20bc41f64037820e0a441de8081164900860fb8093042a008413f822311ce3b8a010c215004100be0ae822c803f007c006402b91ce0aec13f401f85ca031c02f88ca800b001428d401b8a32001200bc01b0f3a005c424802b109e12c442880410a6601241fb81c701fe0f24422801f02ea0e9c615402b80820f24015885511e600fa015c01700362144633811d12962bc200bc0170932012400d879d038e01041e488510a660fdc422803f0986132442788550b9e0d6c34f86b50095005e024801b0f3a01041e4885107ee211401f808f005600bc42a826b097e149403f87ff18ca2a0441f8099012a022474281351a4237cc1128185002e067c0cb8e9d04c900ae04c80370a2e210a00dc0410792012442883f70036212401e8855009a00ac6f6884f108a007c29284b318c900ae02083c910a600fc026802b003621243ae804110a201245ee85b10db239fc1c280450cea245a026c01b109201041e484cb007d00ae024885100820fdc3ae884f1dfa1a743418159070a006c42483c9007e055c022849080370124428826d0036212c024875d10a201041fb804d109e173c77281590d320e143388e7506a6014429c885501261ffc015885305be20e46ed84331d0e0a0c34a402b8fb201343ae802b0a32210a028c041079200fa015c02b0081013602083c9007e131c6f584c709a621542a38c750972211200dc04910a2006c13587fe8037006c2698855009a213422f843f062220fc2bf833b10a2171c3ae8129008214cc0e9842700a20adc2314051809a213400d84c70ab637ac429401b809a21343ae804910a2010429983f7109e173c0ac8ee5070a1a6429c867110aa39d41368051084e11841ef801b107d01463ec804110a20124427896910861d741fb86810a32214a026c041079211dc01f404190a201240208403108901060138041108e0b8c2528cf28083214c423804d0082104c1af884b013212946ce8dc7107207ac1a9812b0c821a1c232875c8083213c429885100921d7413683710fb20104423404d90a2214c42180490eba103c41c84a501310116213842f1bd2212a015c04900a600aa01fc8450092214442688470bde19cc34586bf007e011442a809317421b7c3ff883f062e077c1284045809221344288845108e17bc33886991cde213c339868b19aa0e1c269879d038e023c254814b02e2148402288ca807f01244268851108a211c2f786710d3239bc42786730d1619b466a83870806023401f885509a61e7403b81c70952052c0b88521008b0c5c488403f8a4a129c1e2402f8b0600bc1148852805f0124017884b0eba214402887d90b06070c01f884702c6210c2078041894a20e201fc4c90eba00bc425855b0252134c02480b307ee14cc35b81ad197e048c1c2842712bd00de024803700a61d7201bc84f12e601740cc836b0056211c02b8dc706a60dda015c84f12e601740cc84fb0d3e17c41b58049079202cc068808d10a201c40ac83850389009e28a800480470474013400386f6000a010c2230416042a009c345014a2a52005c99702ed001e003800502a5001e1788005805a001c0028041044e00f42b98023001200ac12982eb004203dc0c18c8b15fe002c0094023817a001c0028041007e00f405b80370046062c0bf806b000e001401e80b7007e00dc0118573007200b4020822701460bac010893f0ea901060168235040a02f201fc005005a0ca405c40378132026c18d87dd04da0102002c02d006e093c002803f020a00b2002c0070ae600fc00280bd006e00b42e08535049e00b404c832b017a067406c84cf003d00fe01b8253005900de05d8005000e0094011cbff03ca116404c80b903b50016011802d000a367443c8227014e0112002c0070ae60014004803f035e0134238811b023a306439b8369006d00fe0038573007d011603287e2807f002401682eb1c9e038c043803e804700243f3402185d6027c04c803d016e00b40f285c30012045c0158235023e021c08a8252800f001c32b825f04c606dc0d881bb125204da003c02d000e093c0108009004601140078060808b01640ff817700d1008e32b8e828043001c04c887900ce02d2003c09900de00b4113822504aa092428980230fc6008404e813b0da6))) (q (ReplayFast.packedGroup 4 0x14061821a800b00140098035002d00160008039002e002410a80050566002c4a0800f171d0026013802104350016006800180723b2400d80170002001c015821a80033b2401180050012000400e4023802e3b2400d8023013e086c111802b85c607dc6404001800200da011c001008d00660008f0a801700045a1400980022c6a002c001164d000e5b08001800e000400b80050415000600b80050526009404980170402001401c800901d61fd4064800b0c4e000400e83a90f2e19ac0018c488003005c004800500721fd41038000801700140be4009802e001400e800907821e62004c005031100060058201002e0024049800510621e642798e3701920b3c21f80fb0001002e0128017000a091441e8af3052e01045094005800e002c0028215008603e400c80090f15006607c811304a5002e0038005002e00e410d81f903ee008c3fc80f90016002400a802e800b00140158da3033e00640c6819100aa115c24d805a8057001c0028039003200f40c681f7043600a471e816a80330464002c005004a00ca009c013002d001601980170032024c0028031040200b4106802b007d001600c803306d600141008215012605ac0f9893d029e38da01fc03904060afc0f74031807e2d9200cc033002e011400c836b0062012410a84a28063) (q (ReplayFast.packedGroup 2 0x152401d8002800b00040498005000205b400a80c70126005c00f8011007a084c0b387950b9e0b6c33380910bba0c0a002c519059500060038001000a005c1d8802905250006004800500020034061800a801300240008005004e005c01080bf0a4d00260028001001a002406180191c42009411f40098002) (ReplayFast.packedGroup 0 0x38001002e05b4002808b00220b9400f85190122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20712 : (runProg 6 (evenMask 217) (s20712,get4 s20712 0) p20712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h76 h82 h87 h88 h90 h96 h102 h108 h114 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u116 (R u114 (R u113 Z2568 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2569 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2570 113) 114) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s20712 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5336 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,Z6856,Z970,Z970⟩,⟨Z2045,(R Z7693 u98 98),Z2045,Z2045⟩,Z3445⟩,⟨⟨(R u65 Z227 65),(R Z5650 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R Z7032 u118 118),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,Z2328,Z3716⟩,⟨⟨(R u65 Z449 65),Z5959,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,(R Z7195 u82 82),Z1481,Z1481⟩,(R Z2502 u108 108),Z4786⟩,⟨⟨Z708,(R (R Z6636 u44 44) u108 108),Z708,Z708⟩,⟨(R u116 Z1863 116),(R Z7432 u118 118),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u63 Z3140 63),(R (R (R Z5008 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5379 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u23 23),(R Z6904 u82 82),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z7741 u98 98),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3498⟩,⟨⟨Z287,(R (R (R Z5714 u32 32) u96 96) u120 120),Z287,Z287⟩,⟨Z1302,Z7095,Z1302,Z1302⟩,Z2352,Z3762⟩,⟨⟨(R Z510 u90 90),(R Z6096 u118 118),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1517,(R Z7231 u82 82),Z1517,Z1517⟩,(R u49 Z2719 49),(R (R Z4838 u32 32) u96 96)⟩,⟨⟨(R u15 Z726 15),(R Z6731 u82 82),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1927,Z7584,Z1927,Z1927⟩,(R Z3227 u118 118),(R (R Z5106 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5525 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1091 24),(R Z6972 u98 98),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2141,(R (R (R Z7768 u98 98) u118 118) u122 122),Z2141,Z2141⟩,Z3578⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R Z5734 u32 32) u96 96),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1375,Z7121,Z1375,Z1375⟩,Z2369,Z3848⟩,⟨⟨(R Z589 u44 44),Z6260,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7256 u82 82) u98 98) u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2921 49),(R Z4880 u120 120)⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6772,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1943,(R (R Z7638 u44 44) u108 108),Z1943,Z1943⟩,(R u127 Z3260 127),(R Z5161 u102 102)⟩⟩,⟨⟨⟨Z186,(R Z5559 u90 90),Z186,Z186⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z6997 u98 98),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2203,(R (R (R Z7825 u44 44) u108 108) u118 118),Z2203,Z2203⟩,Z3652⟩,⟨⟨(R Z400 u88 88),(R Z5792 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1408,(R (R Z7153 u44 44) u108 108),Z1408,Z1408⟩,Z2401,Z3882⟩,⟨⟨(R u79 Z660 79),(R (R Z6516 u44 44) u108 108),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R (R Z7292 u82 82) u118 118) u122 122),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u127 Z3050 127),(R (R (R Z4970 u76 76) u90 90) u102 102)⟩,⟨⟨Z875,Z6822,Z875,Z875⟩,⟨Z2029,(R Z7665 u118 118),Z2029,Z2029⟩,Z3324,(R (R (R Z5259 u32 32) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5364 u32 32) u96 96) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z976 24),(R Z6867 u118 118),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2049,Z7708,Z2049,Z2049⟩,Z3456⟩,⟨⟨(R u65 Z239 65),(R (R Z5657 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1290,(R Z7041 u82 82),Z1290,Z1290⟩,Z2338,Z3733⟩,⟨⟨Z471,(R (R Z6011 u44 44) u108 108),Z471,Z471⟩,⟨Z1492,(R Z7216 u82 82),Z1492,Z1492⟩,(R u49 Z2514 49),Z4791⟩,⟨⟨Z712,(R Z6668 u118 118),Z712,Z712⟩,⟨Z1879,Z7454,Z1879,Z1879⟩,(R (R Z3175 u117 117) u121 121),(R (R Z5022 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5388 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1057,(R Z6909 u82 82),Z1057,Z1057⟩,⟨Z2084,(R (R Z7747 u98 98) u122 122),Z2084,Z2084⟩,Z3522⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5718 u32 32) u96 96) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1306,Z7100,Z1306,Z1306⟩,Z2357,Z3771⟩,⟨⟨(R u15 Z519 15),Z6136,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1534,(R (R Z7237 u82 82) u122 122),Z1534,Z1534⟩,Z2773,(R (R Z4852 u32 32) u96 96)⟩,⟨⟨(R u15 Z735 15),(R Z6738 u98 98),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1931,(R (R Z7596 u98 98) u122 122),Z1931,Z1931⟩,(R u63 Z3237 63),(R (R Z5138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5535 u32 32) u90 90) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1110,(R (R Z6977 u44 44) u108 108),Z1110,Z1110⟩,⟨Z2145,(R (R (R Z7789 u44 44) u108 108) u118 118),Z2145,Z2145⟩,Z3593⟩,⟨⟨(R u24 Z365 24),(R (R Z5743 u32 32) u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1388 u95 95),(R Z7130 u98 98),(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2380,Z3861⟩,⟨⟨(R u15 Z621 15),Z6328,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1733 u50 50),(R (R (R Z7267 u44 44) u82 82) u108 108),(R Z1733 u50 50),(R Z1733 u50 50)⟩,Z2978,(R Z4911 u76 76)⟩,⟨⟨(R u15 Z762 15),(R Z6783 u98 98),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,(R Z7645 u98 98),Z1977,Z1977⟩,(R u63 Z3267 63),Z5177⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z5568 u90 90),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1195 24),(R Z7007 u118 118),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2230,(R (R Z7832 u118 118) u122 122),Z2230,Z2230⟩,Z3661⟩,⟨⟨(R Z404 u88 88),(R Z5800 u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1429,(R (R Z7158 u44 44) u108 108),Z1429,Z1429⟩,(R u63 (R u15 Z2421 15) 63),(R (R (R Z4377 u32 32) u90 90) u96 96)⟩,⟨⟨Z682,Z6579,Z682,Z682⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7351 u118 118),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R Z3093 u52 52),(R (R Z4978 u76 76) u90 90)⟩,⟨⟨(R Z889 u50 50),(R Z6828 u122 122),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨Z2033,(R Z7671 u118 118),Z2033,Z2033⟩,Z3351,(R (R Z5263 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5368 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z987 24),(R (R Z6883 u118 118) u122 122),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2053,(R Z7717 u122 122),Z2053,Z2053⟩,Z3465⟩,⟨⟨Z270,(R (R Z5662 u32 32) u96 96),Z270,Z270⟩,⟨Z1294,(R Z7045 u82 82),Z1294,Z1294⟩,Z2343,Z3741⟩,⟨⟨Z478,Z6032,Z478,Z478⟩,⟨(R Z1496 u95 95),(R (R (R Z7222 u44 44) u82 82) u108 108),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u49 Z2610 49),(R Z4813 u90 90)⟩,⟨⟨Z716,(R (R (R Z6684 u44 44) u108 108) u118 118),Z716,Z716⟩,⟨Z1896,(R (R Z7488 u118 118) u122 122),Z1896,Z1896⟩,Z3194,(R (R Z5054 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5411,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1077 24),(R (R Z6916 u82 82) u122 122),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2113,(R (R (R Z7754 u44 44) u98 98) u108 108),Z2113,Z2113⟩,Z3547⟩,⟨⟨Z300,(R (R (R (R Z5722 u32 32) u96 96) u102 102) u120 120),Z300,Z300⟩,⟨Z1341,Z7107,Z1341,Z1341⟩,Z2361,Z3823⟩,⟨⟨(R u79 Z555 79),(R Z6176 u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z7246 u82 82) u118 118),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u63 Z2811 63),(R (R Z4858 u32 32) u96 96)⟩,⟨⟨(R u79 Z744 79),(R Z6751 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1935,(R Z7617 u122 122),Z1935,Z1935⟩,(R u127 Z3248 127),(R (R Z5143 u32 32) u96 96)⟩⟩,⟨⟨⟨Z158,(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),Z158,Z158⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z6982 u98 98),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2155,Z7799,Z2155,Z2155⟩,Z3620⟩,⟨⟨Z375,(R (R Z5749 u32 32) u96 96),Z375,Z375⟩,⟨(R Z1393 u95 95),(R (R Z7135 u98 98) u118 118),(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2387,Z3873⟩,⟨⟨(R u79 Z645 79),Z6416,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1737 u50 50),(R Z7274 u82 82),(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R Z2990 u50 50),(R (R (R Z4926 u32 32) u76 76) u96 96)⟩,⟨⟨(R u79 Z786 79),Z6806,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2002,(R (R Z7650 u98 98) u118 118),Z2002,Z2002⟩,(R u127 Z3291 127),(R Z5194 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5598 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u24 (R Z1204 u23 23) 24) u32 32),(R Z7014 u118 118),(R (R u24 (R Z1204 u23 23) 24) u32 32),(R (R u24 (R Z1204 u23 23) 24) u32 32)⟩,⟨(R Z2238 u108 108),(R Z7839 u122 122),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3680⟩,⟨⟨(R u1 Z415 1),(R (R Z5811 u102 102) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z7165 u44 44) u108 108) u118 118),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u127 (R u79 Z2447 79) 127),(R (R (R Z4517 u32 32) u96 96) u102 102)⟩,⟨⟨Z695,Z6587,Z695,Z695⟩,⟨Z1825,(R (R (R Z7357 u44 44) u98 98) u108 108),Z1825,Z1825⟩,(R (R Z3097 u44 44) u52 52),(R (R (R Z4991 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z938 u23 23),(R Z6840 u98 98),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2037,(R (R Z7678 u44 44) u108 108),Z2037,Z2037⟩,Z3395,(R (R Z5267 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5372 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1016 116),(R (R Z6896 u44 44) u108 108),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2074,(R Z7729 u122 122),Z2074,Z2074⟩,Z3491⟩,⟨⟨Z276,(R (R Z5710 u32 32) u96 96),Z276,Z276⟩,⟨Z1298,(R (R Z7052 u82 82) u122 122),Z1298,Z1298⟩,Z2348,Z3758⟩,⟨⟨Z503,Z6080,Z503,Z503⟩,⟨Z1506,(R Z7227 u82 82),Z1506,Z1506⟩,(R u116 Z2693 116),(R Z4819 u90 90)⟩,⟨⟨Z720,Z6719,Z720,Z720⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R Z7576 u118 118),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,Z3213,Z5084⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1086,Z6963,Z1086,Z1086⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R (R (R Z7761 u44 44) u98 98) u108 108) u118 118),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3566⟩,⟨⟨(R u79 Z335 79),(R (R Z5728 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,Z7112,Z1366,Z1366⟩,Z2365,Z3831⟩,⟨⟨Z579,(R (R (R Z6215 u44 44) u82 82) u108 108),Z579,Z579⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7250 u82 82) u98 98),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u24 Z2874 24),(R Z4868 u102 102)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1939,(R (R Z7632 u118 118) u122 122),Z1939,Z1939⟩,(R u127 Z3253 127),(R (R Z5147 u32 32) u96 96)⟩⟩,⟨⟨⟨Z165,(R (R Z5552 u90 90) u102 102),Z165,Z165⟩,⟨(R u87 Z1171 87),(R Z6992 u98 98),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),(R Z7813 u118 118),(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,Z3637⟩,⟨⟨Z390,(R Z5757 u102 102),Z390,Z390⟩,⟨Z1398,Z7145,Z1398,Z1398⟩,Z2397,Z3878⟩,⟨⟨(R u79 Z656 79),(R Z6444 u118 118),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1772,(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),Z1772,Z1772⟩,(R u63 Z3023 63),(R (R Z4949 u76 76) u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6817 u122 122),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2009,(R Z7658 u118 118),Z2009,Z2009⟩,Z3317,(R (R (R Z5224 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5606 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1260,(R Z7020 u118 118),Z1260,Z1260⟩,Z2318,Z3690⟩,⟨⟨(R u65 Z440 65),Z5843,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,(R (R Z7172 u118 118) u122 122),Z1470,Z1470⟩,Z2478,(R (R Z4757 u32 32) u96 96)⟩,⟨⟨Z703,(R (R Z6612 u44 44) u108 108),Z703,Z703⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z7372 u44 44) u108 108),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3124,(R (R (R Z5004 u32 32) u76 76) u96 96)⟩,⟨⟨(R u87 Z949 87),(R (R Z6847 u98 98) u122 122),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z2041,(R (R Z7687 u118 118) u122 122),Z2041,Z2041⟩,Z3432,(R Z5307 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5341 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z971 24),(R (R Z6858 u44 44) u108 108),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2046,(R (R Z7695 u98 98) u118 118),Z2046,Z2046⟩,Z3451⟩,⟨⟨(R u65 Z233 65),(R (R Z5653 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R Z7036 u118 118) u122 122),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,Z2329,Z3719⟩,⟨⟨(R u65 Z450 65),(R Z5963 u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,(R (R (R Z7197 u44 44) u82 82) u108 108),Z1482,Z1482⟩,(R Z2503 u108 108),(R (R Z4788 u32 32) u96 96)⟩,⟨⟨Z709,(R Z6651 u122 122),Z709,Z709⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z7442 u118 118),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u127 Z3153 127),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5382 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1048,(R Z6905 u82 82),Z1048,Z1048⟩,⟨(R Z2081 u120 120),(R (R (R Z7743 u44 44) u98 98) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3500⟩,⟨⟨Z290,(R (R Z5715 u32 32) u96 96),Z290,Z290⟩,⟨Z1303,Z7096,Z1303,Z1303⟩,Z2353,Z3763⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z6100 u122 122),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1518,(R (R (R Z7233 u44 44) u82 82) u108 108),Z1518,Z1518⟩,Z2756,(R (R Z4849 u32 32) u96 96)⟩,⟨⟨(R u15 Z727 15),Z6732,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1928,(R Z7587 u122 122),Z1928,Z1928⟩,(R (R Z3228 u118 118) u122 122),(R Z5111 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5532 u32 32) u90 90) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1092 24),Z6973,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2142,(R (R Z7771 u44 44) u108 108),Z2142,Z2142⟩,Z3579⟩,⟨⟨Z353,(R (R (R Z5735 u32 32) u96 96) u120 120),Z353,Z353⟩,⟨Z1376,(R (R Z7123 u44 44) u108 108),Z1376,Z1376⟩,Z2375,Z3854⟩,⟨⟨(R Z590 u44 44),Z6264,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2930 49),(R Z4898 u120 120)⟩,⟨⟨Z758,(R (R Z6774 u44 44) u108 108),Z758,Z758⟩,⟨Z1944,(R Z7641 u118 118),Z1944,Z1944⟩,(R u127 (R Z3263 u95 95) 127),(R Z5164 u102 102)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5563 u90 90) u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R Z6999 u98 98) u118 118),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R Z2212 u44 44),(R (R (R Z7826 u44 44) u108 108) u122 122),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3654⟩,⟨⟨Z401,(R (R Z5793 u102 102) u120 120),Z401,Z401⟩,⟨Z1409,Z7154,Z1409,Z1409⟩,(R u63 (R u15 Z2411 15) 63),Z3883⟩,⟨⟨Z669,(R (R (R Z6551 u44 44) u98 98) u108 108),Z669,Z669⟩,⟨(R Z1813 u97 97),Z7336,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u127 Z3051 127),(R (R Z4972 u76 76) u90 90)⟩,⟨⟨(R Z886 u50 50),(R (R Z6824 u44 44) u108 108),(R Z886 u50 50),(R Z886 u50 50)⟩,⟨Z2030,(R Z7666 u122 122),Z2030,Z2030⟩,Z3326,(R (R Z5260 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5365 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z981 24),(R Z6868 u122 122),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2050,(R Z7710 u118 118),Z2050,Z2050⟩,Z3458⟩,⟨⟨Z244,(R (R Z5659 u32 32) u96 96),Z244,Z244⟩,⟨Z1291,(R Z7042 u82 82),Z1291,Z1291⟩,Z2339,Z3735⟩,⟨⟨Z472,(R (R Z6012 u44 44) u108 108),Z472,Z472⟩,⟨Z1493,(R (R Z7217 u82 82) u98 98),Z1493,Z1493⟩,(R u49 Z2515 49),Z4795⟩,⟨⟨Z713,(R (R Z6675 u44 44) u108 108),Z713,Z713⟩,⟨Z1892,(R Z7459 u118 118),Z1892,Z1892⟩,Z3177,(R (R Z5027 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5393,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1063 87),(R Z6910 u82 82),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2104,(R (R (R Z7749 u44 44) u98 98) u108 108),Z2104,Z2104⟩,Z3524⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5719 u32 32) u96 96) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1307,(R (R Z7102 u44 44) u108 108),Z1307,Z1307⟩,Z2358,Z3774⟩,⟨⟨(R u15 Z531 15),(R (R Z6151 u44 44) u108 108),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1535,(R Z7241 u82 82),Z1535,Z1535⟩,(R Z2776 u50 50),(R (R Z4855 u32 32) u96 96)⟩,⟨⟨(R u15 Z741 15),Z6740,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1932,(R (R Z7600 u44 44) u108 108),Z1932,Z1932⟩,(R u63 Z3239 63),(R (R (R Z5139 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5536 u32 32) u90 90) u96 96),Z139,Z139⟩,⟨(R (R Z1123 u82 82) u88 88),Z6978,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2146,(R (R (R Z7790 u44 44) u108 108) u122 122),Z2146,Z2146⟩,Z3595⟩,⟨⟨Z366,(R (R Z5746 u32 32) u96 96),Z366,Z366⟩,⟨(R Z1389 u95 95),(R Z7131 u98 98),(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2381,Z3863⟩,⟨⟨(R u15 Z622 15),(R Z6343 u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1734,(R Z7268 u82 82),Z1734,Z1734⟩,Z2981,(R (R Z4912 u76 76) u102 102)⟩,⟨⟨(R u15 Z763 15),Z6786,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1978,(R Z7646 u98 98),Z1978,Z1978⟩,(R u63 Z3269 63),Z5183⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z5569 u90 90) u120 120),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1198 24),Z7009,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2235,(R (R Z7833 u44 44) u108 108),Z2235,Z2235⟩,Z3668⟩,⟨⟨Z406,(R Z5801 u102 102),Z406,Z406⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z7159,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u127 (R u79 Z2437 79) 127),(R (R (R Z4379 u32 32) u90 90) u96 96)⟩,⟨⟨Z692,Z6580,Z692,Z692⟩,⟨Z1818,(R Z7353 u98 98),Z1818,Z1818⟩,(R Z3094 u44 44),(R (R (R Z4980 u32 32) u76 76) u96 96)⟩,⟨⟨Z917,(R (R Z6834 u44 44) u108 108),Z917,Z917⟩,⟨Z2034,(R Z7672 u122 122),Z2034,Z2034⟩,Z3352,(R (R Z5264 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5369 u32 32) u96 96),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1004,Z6888,Z1004,Z1004⟩,⟨Z2061,(R (R (R Z7725 u44 44) u108 108) u118 118),Z2061,Z2061⟩,Z3467⟩,⟨⟨Z271,Z5665,Z271,Z271⟩,⟨Z1295,(R Z7046 u82 82),Z1295,Z1295⟩,Z2344,Z3745⟩,⟨⟨Z483,(R Z6036 u82 82),Z483,Z483⟩,⟨(R Z1497 u95 95),(R Z7223 u82 82),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u116 (R u114 Z2687 114) 116),(R (R (R Z4815 u32 32) u90 90) u96 96)⟩,⟨⟨Z717,(R (R (R Z6687 u44 44) u108 108) u122 122),Z717,Z717⟩,⟨Z1912,Z7567,Z1912,Z1912⟩,Z3195,(R (R Z5062 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5412 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1079 24),(R Z6922 u98 98),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2122,(R Z7755 u98 98),Z2122,Z2122⟩,Z3553⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5723 u32 32) u96 96) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1355,(R Z7108 u98 98),Z1355,Z1355⟩,Z2362,Z3828⟩,⟨⟨(R u79 Z556 79),(R Z6184 u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z7247 u82 82) u122 122),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u63 Z2814 63),(R Z4859 u102 102)⟩,⟨⟨(R u79 Z746 79),(R Z6752 u82 82),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1936,(R (R Z7623 u44 44) u108 108),Z1936,Z1936⟩,(R u127 Z3249 127),(R (R Z5144 u32 32) u96 96)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5540 u32 32) u90 90) u96 96),Z159,Z159⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z6984,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2156,(R Z7801 u118 118),Z2156,Z2156⟩,Z3632⟩,⟨⟨Z380,(R (R (R Z5750 u32 32) u96 96) u120 120),Z380,Z380⟩,⟨Z1394,(R (R Z7136 u98 98) u122 122),Z1394,Z1394⟩,Z2390,Z3874⟩,⟨⟨(R u79 Z646 79),Z6420,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R (R Z7276 u82 82) u118 118),Z1765,Z1765⟩,(R Z2991 u50 50),(R (R Z4934 u76 76) u120 120)⟩,⟨⟨(R u79 Z788 79),(R Z6808 u98 98),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2004,(R (R Z7651 u98 98) u122 122),Z2004,Z2004⟩,(R u127 Z3293 127),(R (R Z5197 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5599 u32 32) u96 96) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,(R Z7015 u122 122),Z1235,Z1235⟩,⟨(R Z2240 u108 108),(R (R (R Z7844 u44 44) u108 108) u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3682⟩,⟨⟨(R u1 Z426 1),(R Z5813 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,(R (R (R Z7166 u44 44) u108 108) u122 122),Z1447,Z1447⟩,Z2454,(R (R (R Z4519 u32 32) u96 96) u102 102)⟩,⟨⟨Z696,(R Z6595 u118 118),Z696,Z696⟩,⟨Z1831,(R (R Z7360 u98 98) u118 118),Z1831,Z1831⟩,(R u116 Z3106 116),(R (R Z4993 u76 76) u102 102)⟩,⟨⟨(R Z939 u23 23),(R Z6841 u98 98),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z2038,(R (R (R Z7680 u44 44) u108 108) u118 118),Z2038,Z2038⟩,Z3417,(R (R Z5282 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5373 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6897,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z7734 u98 98),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3493⟩,⟨⟨Z281,(R (R Z5711 u32 32) u96 96),Z281,Z281⟩,⟨Z1299,(R Z7058 u98 98),Z1299,Z1299⟩,Z2349,Z3759⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z6083 u44 44) u108 108),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1507,(R (R Z7228 u82 82) u98 98),Z1507,Z1507⟩,(R (R u116 (R Z2698 u115 115) 116) u120 120),(R Z4822 u90 90)⟩,⟨⟨Z721,Z6720,Z721,Z721⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R Z7577 u122 122),(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,Z3219,Z5087⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5512 u90 90) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1087 24),(R (R Z6966 u44 44) u108 108),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R (R (R Z7762 u44 44) u98 98) u108 108) u122 122),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3572⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R (R Z5729 u32 32) u96 96) u120 120),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1369,(R (R Z7113 u44 44) u108 108),Z1369,Z1369⟩,Z2366,Z3842⟩,⟨⟨Z586,(R (R (R Z6216 u44 44) u82 82) u108 108),Z586,Z586⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z7252 u44 44) u82 82) u98 98) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u24 Z2875 24),(R Z4872 u102 102)⟩,⟨⟨(R u79 Z751 79),(R (R Z6762 u82 82) u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1940,(R Z7633 u98 98),Z1940,Z1940⟩,(R u127 Z3254 127),Z5150⟩⟩,⟨⟨⟨Z173,(R (R Z5555 u90 90) u102 102),Z173,Z173⟩,⟨(R u87 Z1174 87),(R Z6993 u98 98),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R Z7817 u118 118) u122 122),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3639⟩,⟨⟨Z392,(R (R Z5758 u102 102) u120 120),Z392,Z392⟩,⟨Z1402,(R (R Z7147 u44 44) u108 108),Z1402,Z1402⟩,(R Z2398 u102 102),Z3879⟩,⟨⟨(R u79 Z657 79),(R (R Z6476 u44 44) u108 108),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1787,(R (R (R (R Z7286 u44 44) u82 82) u108 108) u122 122),Z1787,Z1787⟩,(R u63 Z3024 63),(R (R Z4967 u76 76) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6818,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2016,Z7660,Z2016,Z2016⟩,Z3318,(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5620 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1273,(R (R Z7027 u44 44) u108 108),Z1273,Z1273⟩,Z2319,Z3691⟩,⟨⟨(R u65 Z441 65),Z5853,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1471,(R (R Z7178 u82 82) u98 98),Z1471,Z1471⟩,(R Z2479 u44 44),(R (R Z4773 u32 32) u96 96)⟩,⟨⟨Z705,(R Z6623 u118 118),Z705,Z705⟩,⟨(R u116 Z1850 116),(R Z7381 u118 118),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u63 Z3125 63),(R (R (R Z5005 u32 32) u76 76) u96 96)⟩,⟨⟨Z951,Z6849,Z951,Z951⟩,⟨Z2042,(R Z7689 u98 98),Z2042,Z2042⟩,Z3434,(R Z5311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5352 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R Z6861 u118 118),Z973,Z973⟩,⟨Z2047,(R Z7703 u118 118),Z2047,Z2047⟩,Z3452⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5654 u32 32) u96 96) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1287 u81 81) u121 121),(R Z7037 u82 82),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,Z2330,Z3721⟩,⟨⟨(R u65 Z452 65),Z5999,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,(R (R Z7200 u82 82) u118 118),Z1490,Z1490⟩,Z2504,Z4789⟩,⟨⟨Z710,(R (R Z6655 u44 44) u108 108),Z710,Z710⟩,⟨Z1871,(R Z7446 u98 98),Z1871,Z1871⟩,(R u127 Z3154 127),(R (R (R Z5010 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5386 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1051 87),(R (R Z6907 u82 82) u98 98),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z7744 u98 98),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3506⟩,⟨⟨Z294,(R (R Z5716 u32 32) u96 96),Z294,Z294⟩,⟨Z1304,(R Z7097 u98 98),Z1304,Z1304⟩,Z2355,Z3764⟩,⟨⟨Z512,(R Z6103 u82 82),Z512,Z512⟩,⟨Z1519,(R Z7234 u82 82),Z1519,Z1519⟩,Z2767,(R (R (R Z4850 u32 32) u96 96) u102 102)⟩,⟨⟨(R u15 Z728 15),Z6735,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1929,(R (R (R Z7592 u44 44) u98 98) u108 108),Z1929,Z1929⟩,(R (R Z3229 u118 118) u122 122),(R Z5118 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5533 u32 32) u90 90) u96 96) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1094,Z6974,Z1094,Z1094⟩,⟨Z2143,(R (R Z7777 u44 44) u108 108),Z2143,Z2143⟩,Z3589⟩,⟨⟨(R u24 Z356 24),(R (R Z5736 u32 32) u96 96),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1381,(R Z7127 u122 122),Z1381,Z1381⟩,Z2377,Z3858⟩,⟨⟨(R Z591 u44 44),(R (R Z6276 u44 44) u108 108),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7264 u82 82) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2932 49),(R (R Z4907 u76 76) u90 90)⟩,⟨⟨(R u15 Z759 15),(R Z6777 u118 118),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1948,(R Z7642 u122 122),Z1948,Z1948⟩,(R u63 Z3265 63),Z5173⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5566 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u87 Z1181 87) u95 95),(R (R Z7000 u98 98) u122 122),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R Z2214 u44 44),(R Z7828 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3656⟩,⟨⟨(R Z402 u88 88),(R Z5797 u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1410,(R Z7156 u118 118),Z1410,Z1410⟩,(R u63 (R u15 Z2417 15) 63),Z3885⟩,⟨⟨Z671,(R (R (R Z6552 u44 44) u98 98) u108 108),Z671,Z671⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z7341 u118 118),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R u127 Z3063 127),(R (R Z4975 u76 76) u90 90)⟩,⟨⟨(R Z887 u50 50),Z6825,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z2031,(R (R Z7668 u44 44) u108 108),Z2031,Z2031⟩,Z3327,(R (R Z5261 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5366 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z982 24),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2051,(R (R Z7713 u44 44) u108 108),Z2051,Z2051⟩,Z3460⟩,⟨⟨Z247,(R (R (R Z5660 u32 32) u96 96) u120 120),Z247,Z247⟩,⟨Z1292,(R (R Z7043 u82 82) u98 98),Z1292,Z1292⟩,Z2340,Z3737⟩,⟨⟨Z473,Z6015,Z473,Z473⟩,⟨(R Z1494 u95 95),(R Z7218 u82 82),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R (R u49 Z2524 49) u50 50),(R Z4796 u120 120)⟩,⟨⟨Z714,(R (R Z6676 u44 44) u108 108),Z714,Z714⟩,⟨Z1893,(R Z7472 u118 118),Z1893,Z1893⟩,Z3186,(R (R Z5028 u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z5394 u120 120),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R (R Z1074 u81 81) u117 117),(R (R (R Z6912 u44 44) u82 82) u108 108),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨Z2107,(R Z7750 u98 98),Z2107,Z2107⟩,Z3545⟩,⟨⟨(R Z298 u102 102),(R (R (R Z5720 u32 32) u96 96) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1308,(R Z7105 u118 118),Z1308,Z1308⟩,Z2359,Z3810⟩,⟨⟨(R u79 Z550 79),(R (R Z6152 u44 44) u108 108),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1536,(R (R (R Z7243 u44 44) u82 82) u108 108),Z1536,Z1536⟩,(R Z2778 u50 50),(R (R (R Z4856 u32 32) u96 96) u120 120)⟩,⟨⟨(R u79 Z742 79),(R (R Z6743 u44 44) u108 108),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1933,(R Z7604 u122 122),Z1933,Z1933⟩,(R u63 Z3241 63),(R (R Z5141 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5537 u32 32) u90 90) u96 96),Z141,Z141⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z6980 u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2153,(R Z7792 u118 118),Z2153,Z2153⟩,Z3596⟩,⟨⟨(R u24 Z369 24),(R (R (R Z5747 u32 32) u96 96) u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1390 u95 95),(R (R (R Z7132 u44 44) u98 98) u108 108),(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2384,Z3866⟩,⟨⟨(R u15 Z634 15),Z6403,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1735 u50 50),(R (R Z7270 u82 82) u118 118),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2984,(R Z4917 u76 76)⟩,⟨⟨(R u15 Z765 15),(R Z6791 u118 118),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1998,(R (R (R Z7647 u44 44) u98 98) u108 108),Z1998,Z1998⟩,(R u63 Z3270 63),Z5186⟩⟩,⟨⟨⟨Z194,(R Z5571 u90 90),Z194,Z194⟩,⟨(R u24 Z1201 24),(R (R Z7011 u44 44) u108 108),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2236 u108 108),(R (R (R Z7835 u44 44) u108 108) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3672⟩,⟨⟨(R u1 Z411 1),(R Z5807 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z7162 u122 122),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u127 (R u79 Z2443 79) 127),(R (R Z4513 u32 32) u96 96)⟩,⟨⟨Z693,(R (R Z6583 u44 44) u108 108),Z693,Z693⟩,⟨Z1819,(R Z7354 u98 98),Z1819,Z1819⟩,(R (R Z3095 u44 44) u52 52),(R (R Z4982 u76 76) u102 102)⟩,⟨⟨Z925,(R Z6837 u118 118),Z925,Z925⟩,⟨Z2035,(R (R Z7673 u44 44) u108 108),Z2035,Z2035⟩,Z3375,(R (R (R Z5265 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5370 u32 32) u96 96) u120 120),Z35,Z35⟩,⟨(R u116 Z1005 116),(R Z6891 u98 98),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2063,(R (R (R Z7726 u44 44) u108 108) u122 122),Z2063,Z2063⟩,Z3488⟩,⟨⟨Z273,(R (R (R Z5708 u32 32) u96 96) u102 102),Z273,Z273⟩,⟨Z1296,(R (R (R Z7048 u44 44) u82 82) u108 108),Z1296,Z1296⟩,Z2345,Z3746⟩,⟨⟨Z484,Z6052,Z484,Z484⟩,⟨(R Z1499 u95 95),(R (R Z7225 u82 82) u118 118),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u116 (R u114 Z2688 114) 116),(R (R Z4817 u90 90) u102 102)⟩,⟨⟨Z718,(R (R (R Z6688 u44 44) u108 108) u122 122),Z718,Z718⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),Z7570,(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,Z3200,(R (R Z5077 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5414,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1080 24),Z6925,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7758 u98 98) u122 122),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3560⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5724 u32 32) u96 96) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1362,Z7110,Z1362,Z1362⟩,Z2363,Z3829⟩,⟨⟨(R u79 Z557 79),(R Z6200 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z7248 u82 82) u98 98),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u127 (R u87 Z2852 87) 127),Z4864⟩,⟨⟨(R u79 Z747 79),(R Z6753 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1937,(R (R (R Z7626 u44 44) u108 108) u122 122),Z1937,Z1937⟩,(R u127 Z3250 127),(R (R (R Z5145 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5541 u32 32) u90 90) u96 96),Z161,Z161⟩,⟨(R u87 Z1167 87),Z6985,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2169,(R (R Z7808 u44 44) u108 108),Z2169,Z2169⟩,Z3633⟩,⟨⟨Z383,(R (R (R Z5751 u32 32) u96 96) u120 120),Z383,Z383⟩,⟨Z1396,(R (R Z7140 u44 44) u108 108),Z1396,Z1396⟩,Z2393,Z3875⟩,⟨⟨(R u79 Z647 79),Z6424,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,(R (R Z7277 u82 82) u122 122),Z1770,Z1770⟩,Z3018,(R (R Z4938 u76 76) u90 90)⟩,⟨⟨(R u79 Z793 79),(R (R Z6813 u44 44) u108 108),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2006,Z7653,Z2006,Z2006⟩,(R u127 Z3296 127),Z5198⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5601 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1236,(R (R Z7017 u44 44) u108 108),Z1236,Z1236⟩,⟨Z2241,(R (R (R Z7845 u44 44) u108 108) u122 122),Z2241,Z2241⟩,Z3684⟩,⟨⟨(R u65 Z434 65),(R Z5816 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1468,(R Z7168 u118 118),Z1468,Z1468⟩,(R Z2476 u44 44),(R Z4735 u76 76)⟩,⟨⟨Z697,Z6608,Z697,Z697⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z7361 u98 98) u122 122),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u116 Z3115 116),(R (R (R Z5002 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z940 u23 23),(R (R (R Z6843 u44 44) u98 98) u108 108),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2039,(R (R (R Z7681 u44 44) u108 108) u122 122),Z2039,Z2039⟩,Z3418,(R Z5289 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5374,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z6899 u118 118),Z1023,Z1023⟩,⟨(R Z2078 u102 102),(R (R (R Z7736 u44 44) u98 98) u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3495⟩,⟨⟨Z284,(R (R Z5712 u32 32) u96 96),Z284,Z284⟩,⟨Z1300,Z7061,Z1300,Z1300⟩,Z2350,Z3760⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z6084 u44 44) u108 108),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1508,(R Z7229 u82 82),Z1508,Z1508⟩,(R u49 Z2706 49),(R (R Z4823 u90 90) u120 120)⟩,⟨⟨Z722,(R Z6721 u98 98),Z722,Z722⟩,⟨(R (R Z1923 u97 97) u117 117),Z7581,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R (R Z3224 u118 118) u122 122),(R (R (R Z5104 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5518 u90 90) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1088 24),(R Z6969 u118 118),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7764 u98 98) u118 118),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3574⟩,⟨⟨(R u79 Z341 79),(R (R Z5732 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R Z7116 u118 118),Z1370,Z1370⟩,Z2367,Z3845⟩,⟨⟨(R Z587 u44 44),(R (R Z6227 u82 82) u118 118),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7253 u82 82) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2880 u52 52),(R (R Z4873 u102 102) u120 120)⟩,⟨⟨(R u79 Z753 79),(R (R Z6763 u82 82) u122 122),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1941,Z7635,Z1941,Z1941⟩,(R u127 Z3255 127),(R Z5158 u102 102)⟩⟩,⟨⟨⟨Z174,(R (R (R Z5556 u90 90) u102 102) u120 120),Z174,Z174⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z6994 u98 98),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R Z7818 u44 44) u108 108),(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,Z3641⟩,⟨⟨Z394,Z5764,Z394,Z394⟩,⟨Z1403,Z7148,Z1403,Z1403⟩,(R Z2399 u102 102),Z3880⟩,⟨⟨(R u79 Z658 79),Z6512,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1788,(R (R Z7288 u82 82) u118 118),Z1788,Z1788⟩,(R u63 Z3025 63),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6819 u98 98),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2027,(R (R Z7662 u44 44) u108 108),Z2027,Z2027⟩,Z3321,(R (R Z5247 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5621 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z7029 u44 44) u108 108) u118 118),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2326,Z3697⟩,⟨⟨(R u65 Z446 65),Z5865,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,(R (R (R Z7183 u44 44) u82 82) u108 108),Z1478,Z1478⟩,Z2495,Z4776⟩,⟨⟨Z706,(R Z6624 u118 118),Z706,Z706⟩,⟨Z1851,(R Z7382 u122 122),Z1851,Z1851⟩,(R u63 Z3127 63),(R (R (R Z5006 u32 32) u76 76) u96 96)⟩,⟨⟨(R u87 Z960 87),(R (R Z6851 u44 44) u108 108),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2043,(R Z7690 u98 98),Z2043,Z2043⟩,Z3437,(R Z5327 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5363 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z975 24),(R (R Z6864 u44 44) u108 108),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2048,Z7705,Z2048,Z2048⟩,Z3454⟩,⟨⟨(R u65 Z238 65),(R (R Z5656 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1289,(R Z7040 u82 82),Z1289,Z1289⟩,Z2331,Z3722⟩,⟨⟨Z459,Z6007,Z459,Z459⟩,⟨Z1491,(R Z7215 u82 82),Z1491,Z1491⟩,(R Z2505 u108 108),(R Z4790 u102 102)⟩,⟨⟨Z711,(R Z6667 u118 118),Z711,Z711⟩,⟨Z1873,(R (R Z7451 u98 98) u118 118),Z1873,Z1873⟩,(R u127 Z3166 127),(R Z5014 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5387 u102 102) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1052 87),(R Z6908 u82 82),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2083,(R (R Z7746 u98 98) u118 118),Z2083,Z2083⟩,Z3517⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5717 u32 32) u96 96) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1305,Z7098,Z1305,Z1305⟩,Z2356,Z3765⟩,⟨⟨(R u15 Z518 15),Z6123,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1520,(R (R Z7236 u82 82) u118 118),Z1520,Z1520⟩,Z2769,(R (R Z4851 u32 32) u96 96)⟩,⟨⟨(R u15 Z731 15),Z6736,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1930,(R (R Z7595 u98 98) u118 118),Z1930,Z1930⟩,(R u63 Z3233 63),(R (R Z5127 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5534 u32 32) u90 90) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z6975,Z1095,Z1095⟩,⟨Z2144,(R Z7780 u118 118),Z2144,Z2144⟩,Z3591⟩,⟨⟨(R u24 Z359 24),(R (R Z5737 u32 32) u96 96),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1382,(R Z7129 u98 98),Z1382,Z1382⟩,Z2378,Z3860⟩,⟨⟨Z618,Z6300,Z618,Z618⟩,⟨Z1723,(R Z7265 u82 82),Z1723,Z1723⟩,Z2977,(R (R (R Z4910 u32 32) u76 76) u96 96)⟩,⟨⟨(R u15 Z760 15),(R Z6778 u122 122),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1950,(R Z7644 u98 98),Z1950,Z1950⟩,(R u63 Z3266 63),Z5174⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5567 u90 90),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1194 24),Z7002,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2229,(R Z7829 u122 122),Z2229,Z2229⟩,Z3660⟩,⟨⟨(R Z403 u88 88),(R Z5798 u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1414,(R Z7157 u122 122),Z1414,Z1414⟩,(R u63 (R u15 Z2420 15) 63),Z3886⟩,⟨⟨Z676,Z6571,Z676,Z676⟩,⟨(R (R Z1815 u97 97) u115 115),Z7346,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,Z3071,(R (R (R Z4976 u76 76) u90 90) u120 120)⟩,⟨⟨(R Z888 u50 50),(R Z6827 u118 118),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z2032,Z7669,Z2032,Z2032⟩,Z3328,(R (R Z5262 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5367 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,(R (R (R Z6877 u44 44) u108 108) u122 122),Z984,Z984⟩,⟨Z2052,(R Z7716 u118 118),Z2052,Z2052⟩,Z3463⟩,⟨⟨Z262,(R (R Z5661 u32 32) u96 96),Z262,Z262⟩,⟨Z1293,(R Z7044 u82 82),Z1293,Z1293⟩,Z2342,Z3739⟩,⟨⟨Z475,(R Z6023 u118 118),Z475,Z475⟩,⟨(R Z1495 u95 95),(R Z7220 u82 82),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u49 Z2608 49),Z4797⟩,⟨⟨Z715,(R (R (R Z6683 u44 44) u108 108) u118 118),Z715,Z715⟩,⟨Z1894,(R (R (R Z7481 u44 44) u108 108) u118 118),Z1894,Z1894⟩,Z3188,(R Z5038 u76 76)⟩⟩,⟨⟨⟨Z88,Z5408,Z88,Z88⟩,⟨Z1076,(R (R Z6915 u82 82) u118 118),Z1076,Z1076⟩,⟨Z2110,(R (R Z7752 u98 98) u118 118),Z2110,Z2110⟩,Z3546⟩,⟨⟨(R Z299 u102 102),(R (R (R Z5721 u32 32) u96 96) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1309,(R Z7106 u122 122),Z1309,Z1309⟩,Z2360,Z3813⟩,⟨⟨(R u79 Z551 79),(R Z6163 u118 118),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1546,(R Z7244 u82 82),Z1546,Z1546⟩,Z2806,(R (R Z4857 u32 32) u96 96)⟩,⟨⟨(R u79 Z743 79),(R Z6747 u122 122),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1934,(R Z7610 u118 118),Z1934,Z1934⟩,(R u63 Z3247 63),(R (R Z5142 u32 32) u96 96)⟩⟩,⟨⟨⟨Z146,(R (R (R Z5538 u32 32) u90 90) u96 96),Z146,Z146⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z6981 u122 122),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2154,(R (R Z7798 u44 44) u108 108),Z2154,Z2154⟩,Z3613⟩,⟨⟨(R u24 Z372 24),(R (R Z5748 u32 32) u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1392 u95 95),(R Z7133 u98 98),(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2386,Z3868⟩,⟨⟨Z643,Z6408,Z643,Z643⟩,⟨(R Z1736 u50 50),(R (R (R Z7273 u44 44) u82 82) u108 108),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R Z2989 u50 50),(R (R Z4923 u76 76) u90 90)⟩,⟨⟨(R u15 Z767 15),(R Z6792 u122 122),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2001,(R Z7648 u98 98),Z2001,Z2001⟩,(R u63 Z3272 63),Z5189⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5581 u90 90) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u24 (R Z1203 u23 23) 24) u32 32),Z7012,(R (R u24 (R Z1203 u23 23) 24) u32 32),(R (R u24 (R Z1203 u23 23) 24) u32 32)⟩,⟨(R Z2237 u108 108),(R (R (R Z7836 u44 44) u108 108) u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3675⟩,⟨⟨(R u1 Z414 1),(R Z5810 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z7163 u44 44) u108 108),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u127 (R u79 Z2446 79) 127),(R (R Z4515 u32 32) u96 96)⟩,⟨⟨Z694,(R (R Z6584 u44 44) u108 108),Z694,Z694⟩,⟨Z1822,(R Z7355 u98 98),Z1822,Z1822⟩,(R (R Z3096 u44 44) u52 52),(R (R Z4988 u76 76) u120 120)⟩,⟨⟨Z926,(R Z6839 u98 98),Z926,Z926⟩,⟨Z2036,(R Z7677 u122 122),Z2036,Z2036⟩,Z3380,(R (R Z5266 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5371 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 Z1006 116),Z6893,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2065,(R Z7728 u118 118),Z2065,Z2065⟩,Z3489⟩,⟨⟨Z275,(R (R Z5709 u32 32) u96 96),Z275,Z275⟩,⟨Z1297,(R (R Z7051 u82 82) u118 118),Z1297,Z1297⟩,Z2347,Z3756⟩,⟨⟨Z492,Z6060,Z492,Z492⟩,⟨Z1500,(R (R Z7226 u82 82) u122 122),Z1500,Z1500⟩,(R u116 (R u114 Z2689 114) 116),(R Z4818 u90 90)⟩,⟨⟨Z719,(R Z6695 u118 118),Z719,Z719⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z7573 u44 44) u108 108),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z3201,Z5083⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5415 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1082,(R Z6930 u118 118),Z1082,Z1082⟩,⟨(R Z2131 u97 97),(R (R (R Z7759 u44 44) u98 98) u108 108),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3564⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R Z5725 u32 32) u96 96),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1364,Z7111,Z1364,Z1364⟩,Z2364,Z3830⟩,⟨⟨(R Z562 u76 76),(R Z6212 u82 82),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1550 u96 96),(R (R Z7249 u82 82) u98 98),(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R u24 Z2863 24),(R Z4865 u120 120)⟩,⟨⟨(R u79 Z748 79),(R (R Z6754 u82 82) u98 98),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1938,(R Z7629 u122 122),Z1938,Z1938⟩,(R u127 Z3251 127),(R (R Z5146 u32 32) u96 96)⟩⟩,⟨⟨⟨Z164,(R Z5544 u90 90),Z164,Z164⟩,⟨(R u87 Z1168 87),(R Z6990 u118 118),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z7810 u44 44) u108 108) u118 118),(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,Z3635⟩,⟨⟨Z386,(R Z5753 u102 102),Z386,Z386⟩,⟨Z1397,(R Z7144 u122 122),Z1397,Z1397⟩,(R Z2396 u102 102),Z3877⟩,⟨⟨(R u79 Z648 79),(R (R Z6432 u44 44) u108 108),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1771,(R (R (R Z7283 u44 44) u82 82) u108 108),Z1771,Z1771⟩,(R u63 Z3019 63),(R (R (R Z4941 u32 32) u76 76) u96 96)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z6816 u118 118),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2007,(R (R Z7655 u44 44) u108 108),Z2007,Z2007⟩,(R (R Z3316 u96 96) u120 120),Z5204⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z5605 u32 32) u96 96) u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1259,Z7018,Z1259,Z1259⟩,⟨Z2295,(R (R (R (R Z7848 u44 44) u108 108) u118 118) u122 122),Z2295,Z2295⟩,Z3686⟩,⟨⟨(R u65 Z437 65),(R Z5832 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1469,(R Z7169 u122 122),Z1469,Z1469⟩,(R Z2477 u44 44),(R (R (R Z4740 u32 32) u76 76) u96 96)⟩,⟨⟨Z702,(R (R Z6611 u44 44) u108 108),Z702,Z702⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7368 u118 118),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R (R Z3120 u108 108) u122 122),(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102)⟩,⟨⟨(R u87 Z948 87),(R (R Z6846 u98 98) u118 118),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2040,(R Z7683 u118 118),Z2040,Z2040⟩,Z3420,(R Z5304 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5378,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1045 u23 23),(R Z6902 u82 82),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z7739 u98 98) u118 118),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3496⟩,⟨⟨Z285,(R (R Z5713 u32 32) u96 96),Z285,Z285⟩,⟨Z1301,(R Z7080 u118 118),Z1301,Z1301⟩,Z2351,Z3761⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6095 u118 118),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1510,(R Z7230 u82 82),Z1510,Z1510⟩,(R u49 Z2707 49),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨Z723,(R Z6729 u118 118),Z723,Z723⟩,⟨Z1925,(R (R Z7583 u44 44) u108 108),Z1925,Z1925⟩,(R (R Z3225 u118 118) u122 122),(R Z5105 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5521 u32 32) u90 90) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1089 24),Z6971,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2136,(R (R Z7765 u98 98) u122 122),Z2136,Z2136⟩,Z3575⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z5733 u32 32) u96 96),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1371,(R Z7117 u122 122),Z1371,Z1371⟩,Z2368,Z3847⟩,⟨⟨(R Z588 u44 44),Z6236,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7255 u82 82) u98 98) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2920 49),Z4879⟩,⟨⟨(R u79 Z755 79),(R Z6769 u98 98),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1942,Z7636,Z1942,Z1942⟩,(R u127 Z3257 127),(R Z5160 u102 102)⟩⟩,⟨⟨⟨Z179,(R (R Z5558 u90 90) u102 102),Z179,Z179⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R Z6996 u44 44) u98 98) u108 108),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2189,(R (R Z7823 u44 44) u108 108),Z2189,Z2189⟩,Z3642⟩,⟨⟨Z397,(R Z5783 u120 120),Z397,Z397⟩,⟨Z1404,(R Z7150 u118 118),Z1404,Z1404⟩,(R Z2400 u102 102),Z3881⟩,⟨⟨(R u79 Z659 79),(R (R Z6515 u44 44) u108 108),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1796,(R (R Z7289 u82 82) u122 122),Z1796,Z1796⟩,(R u63 Z3037 63),(R (R Z4969 u76 76) u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6821,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2028,Z7663,Z2028,Z2028⟩,Z3322,(R (R Z5258 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5623 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z7030 u44 44) u108 108) u122 122),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,Z2327,Z3703⟩,⟨⟨(R u65 Z447 65),Z5955,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1479,(R Z7190 u82 82),Z1479,Z1479⟩,(R Z2501 u108 108),(R Z4781 u120 120)⟩,⟨⟨Z707,(R (R Z6635 u44 44) u108 108),Z707,Z707⟩,⟨(R u116 Z1854 116),(R (R Z7429 u44 44) u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u63 Z3128 63),(R (R (R Z5007 u32 32) u76 76) u96 96)⟩,⟨⟨(R (R Z967 u81 81) u115 115),(R Z6854 u118 118),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨Z2044,(R (R (R Z7692 u44 44) u98 98) u108 108),Z2044,Z2044⟩,Z3439,(R (R (R Z5329 u32 32) u90 90) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20712 ok20712)
