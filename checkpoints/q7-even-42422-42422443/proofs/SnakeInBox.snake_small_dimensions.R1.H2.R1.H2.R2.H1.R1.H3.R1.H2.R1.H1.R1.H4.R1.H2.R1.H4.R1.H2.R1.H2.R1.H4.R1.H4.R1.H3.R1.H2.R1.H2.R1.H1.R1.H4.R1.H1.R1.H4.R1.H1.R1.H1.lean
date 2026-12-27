import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s34412 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 118760812511306) (lf 90117)) (node (lf 8412490009117514285188) (lf 756683905725431824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 8855256906177794457646) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 882782500026875916) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 878301993364799516) (lf 5033517067) (lf 5033517067)) (node (lf 7315234853) (lf 9150548910053085855760) (lf 7315234853) (lf 7315234853)) (node (lf 123709085573265) (lf 1116994970223018042) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303956283609) (lf 134150351585300) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5570207763) (lf 95668450787374) (lf 5570207763) (lf 5570207763)) (node (lf 11363464596172608782356) (lf 6862963506918730334248) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 15101272279) (lf 936830092729516052) (lf 15101272279) (lf 15101272279)) (node (lf 2105473) (lf 1098992669428416550) (lf 2105473) (lf 2105473))) (node (node (lf 14698373275) (lf 1080971125435793466) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 783720896652492844) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 884831) (lf 843877) (lf 843877)) (node (lf 3522871) (lf 134152767504440) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3441021) (lf 134154378117200) (lf 1597579)) (node (lf 8486322021408760414342) (lf 7895981161854204739600) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832722117) (lf 8265123225404600696878) (lf 14832722117) (lf 14832722117)) (node (lf 140753663541456) (lf 134149814714380) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 9887652997285959254020) (lf 1116999920441557020) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 846771849111306380) (lf 8264898035527627112476) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 133605092909203) (lf 9298122896727891165262) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980598971) (lf 1098976176619536420) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981046450943836164) (lf 1135002774548742190) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669491) (lf 8855220874082240544808) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 11946156082) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 108863060230186) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730843) (lf 1135020368882270286) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091053) (lf 1008900880973856812) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 738665112927502344) (lf 1925315) (lf 1925315)) (node (lf 3375433) (lf 120958896275516) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11074084997) (lf 878297594512916496) (lf 1998956) (lf 11074084997)) (node (lf 101716168335497) (lf 819734300642934800) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 981897974504865844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028083) (lf 7748434233061047418900) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6346382602072256233604) (lf 981891932425502760) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583686701) (lf 8264925057125391384604) (lf 7583686701) (lf 7583686701)) (node (lf 51132995510293) (lf 1135030259721961556) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067049149) (lf 1098987171735978020) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642887) (lf 131954482479156) (lf 14429642887) (lf 14429642887)) (node (lf 1405154423445291048) (lf 9150404808059149271080) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 12839366271999406669852) (lf 14966882372) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3440925) (lf 1098981675117281330) (lf 3440925) (lf 3440925))) (node (node (lf 778267) (lf 1080981569252753494) (lf 778267) (lf 778267)) (node (lf 680003) (lf 927836086876094508) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 107761266884616) (lf 7986798663) (lf 7986798663)) (node (lf 3277139) (lf 8117540277710028996676) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208417415) (lf 981891930814890000) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 8855274904083629555728) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 1080987063388209204) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 7969903248337021779988) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973581) (lf 927836092177694764) (lf 1140973581) (lf 1140973581)) (node (lf 837769598262853778) (lf 8043708243428550230044) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191327264458147414166) (lf 9150666047623862812768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007711) (lf 11006738468) (lf 1007711) (lf 1007711))) (node (node (lf 118759605043336) (lf 1008913531129298998) (lf 118759605043336) (lf 118759605043336)) (node (lf 94905178124558541550665770) (lf 1116985074618368040) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 13959422032) (lf 1843423) (lf 1843423)) (node (lf 3244331) (lf 134152364851250) (lf 3244331) (lf 3244331))) (node (node (lf 417827) (lf 1117024657037197347) (lf 417827) (lf 417827)) (node (lf 1035945575865442498) (lf 9150593961442522431532) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846250187) (lf 7305649320498383061004) (lf 16846250187) (lf 16846250187)) (node (lf 3318163) (lf 115462009143366) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 134153975464010) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 756683907872915472) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328513094792527882) (lf 8855274920576303972398) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 891789699281633292) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 927848736091652124) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 9150593946049359642640) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353681) (lf 9150566947541339553850) (lf 132506252353681) (lf 132506252353681)) (node (lf 1121531563521802424) (lf 6567806592340562624548) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013707411) (lf 837765199141748782) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 8043555127638289121320) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 882795693293994020) (lf 1794139) (lf 1794139)) (node (lf 8658034801) (lf 1098997067474993190) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 113260637093966) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 783720898799976492) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 1999071) (lf 942187) (lf 942187)) (node (lf 3440955) (lf 1098986073834946620) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1098997070427783250) (lf 1089541)) (node (lf 31338833174565) (lf 9150359758868735950864) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027366541) (lf 9150666020136072118318) (lf 14027366541) (lf 14027366541)) (node (lf 7986896947) (lf 7748371182666264117268) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940491) (lf 878296496611885096) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 6420241642551826022428) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1089988771729391762) (lf 9150593980134220103758) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9298289549712696230074) (lf 1098979475154468900) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312389) (lf 107214866432052) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418983) (lf 837761893560385576) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 14966784056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 8117540263416377835562) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730829) (lf 119859854393428) (lf 121508719730829) (lf 121508719730829)) (node (lf 516151) (lf 6863008545114027376684) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 8117315064743311228936) (lf 1597603) (lf 1597603)) (node (lf 3195211) (lf 7969885260326791331908) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 107212047810576) (lf 13221601413) (lf 13221601413)) (node (lf 92919873962120) (lf 963849490866274320) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912858300559) (lf 117653516222516) (lf 114912858300559) (lf 114912858300559)) (node (lf 138555110105330) (lf 101165002326036) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5301985295) (lf 1080971124227833896) (lf 5301985295) (lf 5301985295)) (node (lf 3020234769) (lf 819740897712701468) (lf 3020234769) (lf 3020234769)) (node (lf 65426780905495) (lf 8855419057754612645974) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664395965) (lf 114360215797796) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14563860629) (lf 136352529055796) (lf 14563860629) (lf 14563860629)) (node (lf 1515703) (lf 8264979106917989695528) (lf 1515703) (lf 1515703)) (node (lf 16980353243) (lf 972886377539240006) (lf 16980353243) (lf 16980353243)) (node (lf 3408159) (lf 1098986073163857970) (lf 3408159) (lf 3408159))) (node (node (lf 1269903) (lf 1135024766928781398) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 963864884029325356) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1098992667415150600) (lf 16577781959) (lf 16577781959)) (node (lf 3359063) (lf 120959433146436) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 1080971122617221136) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 7896134284241535614992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465169) (lf 1135039055815114804) (lf 5436465169) (lf 5436465169)) (node (lf 16577781943) (lf 1098992668220456980) (lf 16577781943) (lf 16577781943))) (node (node (lf 82209907356971112272592904) (lf 963864889196724268) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8929061901273685835922) (lf 1116978477548601372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 891787499385962504) (lf 1777753) (lf 1777753)) (node (lf 115457138689183988937637950) (lf 6936777503711955402790) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 1135007172595253302) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 9150548923247225389096) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 990907373118521426) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 1098986073566511160) (lf 3211569) (lf 3211569))) (node (node (lf 1466531) (lf 1135039058432458864) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 9298276000423524368428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 738667311950757900) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473761) (lf 972886378411655238) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1098993771758633040) (lf 1335429)) (node (lf 96218610196615) (lf 9150341744470226436112) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772278987) (lf 9150512897748741242926) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 936825695555420172) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 963877533110681628) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059301) (lf 6346436651858344083484) (lf 103915460059301) (lf 103915460059301)) (node (lf 63228026200147) (lf 9150666026733141884986) (lf 63228026200147) (lf 63228026200147)) (node (lf 8389615731) (lf 93469494558756) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 107214061338670) (lf 12013756563) (lf 12013756563)) (node (lf 65424767508503) (lf 9297933724652820332584) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608357357895706) (lf 14966620196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050849) (lf 16375922726) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280084) (lf 981897979403911246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 8855220876281263800364) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 81372987424776) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 7969930291925018607676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 120960775323736) (lf 1409392645)) (node (lf 31338833174537) (lf 6862972500923845558288) (lf 31338833174537) (lf 31338833174537)) (node (lf 990906280788394124) (lf 1008906378532012084) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16443662547) (lf 738671709997269012) (lf 16443662547) (lf 16443662547))) (node (node (lf 95117487743109) (lf 819747502097350696) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 774704903452196892) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369477) (lf 1008923970718318676) (lf 48933972369477) (lf 48933972369477)) (node (lf 14020102025499227553884) (lf 7305793448880598712356) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5838921751) (lf 13086916660) (lf 5838921751) (lf 5838921751)) (node (lf 1107986675685277846) (lf 981877083783725096) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332555816989) (lf 14966816828) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326221) (lf 11409391658) (lf 3326221) (lf 3326221))) (node (node (lf 990895282651873420) (lf 131954482479188) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17181409464) (lf 8855256905078282829868) (lf 17181409464) (lf 17181409464)) (node (lf 7315693605) (lf 765686710691774472) (lf 7315693605) (lf 7315693605)) (node (lf 3342667) (lf 7969903274725300846660) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7231862348606289805445) (lf 878304191582781456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 1116971880478572560) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 136347495596084) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 1098981673104015380) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 783720904101576748) (lf 13892722831) (lf 13892722831)) (node (lf 1369119578441187344) (lf 1080949679992504348) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 119311441748167) (lf 9298167937122211463254) (lf 119311441748167) (lf 119311441748167)) (node (lf 1139548161054572732) (lf 8117513238520078680100) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12416360585) (lf 878304194132918326) (lf 12416360585) (lf 12416360585)) (node (lf 1515689) (lf 927833887852838952) (lf 1515689) (lf 1515689)) (node (lf 15101304989) (lf 108858899685446) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 8117477217419641045042) (lf 3195173) (lf 3195173))) (node (node (lf 1826959) (lf 1080983770423492698) (lf 1826959) (lf 1826959)) (node (lf 125357547602052) (lf 1135001672419541036) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 120955406614536) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 134153572810820) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9731907719) (lf 1135014318145765392) (lf 9731907719) (lf 9731907719)) (node (lf 3020251173) (lf 963849490866536464) (lf 3020251173) (lf 3020251173)) (node (lf 7584096337) (lf 8265105215404137693238) (lf 7584096337) (lf 7584096337)) (node (lf 1693423836756623448) (lf 8117540251321749930004) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 114908697043081) (lf 1008900885470511148) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661834789) (lf 9150566931048665137180) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510288983) (lf 14966390792) (lf 6510288983) (lf 6510288983)) (node (lf 2105567) (lf 103365233573926) (lf 2105567) (lf 2105567))) (node (node (lf 10537361555) (lf 102265520816186) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 9150566937645734903848) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095471648) (lf 990910671653404760) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375413) (lf 1098992670636376120) (lf 3375413) (lf 3375413))) (node (node (lf 88255274414894044227608610) (lf 6346382602065745772560) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5973352519) (lf 95663149187118) (lf 5973352519) (lf 5973352519)) (node (lf 13429788191944845590572) (lf 6567806579146423091212) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162467) (lf 13288439878) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1098997070293565520) (lf 1335431)) (node (lf 100617059360903) (lf 6715389541134645952528) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 1116988373153251374) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 1098997065730162700) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 15944059559941) (lf 1080953531236483100) (lf 15944059559941) (lf 15944059559941)) (node (lf 846771849111306380) (lf 6862945485923151052828) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102158438020455122562727954) (lf 1080977167783460942) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255135803) (lf 7305712384087305895972) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 1008913530592428078) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 7600842277067709333544) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139035) (lf 14966669354) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105593) (lf 1098979475557122090) (lf 2105593) (lf 2105593))) (node (node (lf 86322065875085) (lf 1080977171206242382) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399599773) (lf 837764092583641132) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990887) (lf 7231862342004387381256) (lf 1990887) (lf 1990887)) (node (lf 3293509) (lf 1098993770416455740) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 756694357259911184) (lf 16376332376) (lf 4630683653)) (node (lf 3825541129) (lf 8264925050528321617936) (lf 3825541129) (lf 3825541129)) (node (lf 120960239304844) (lf 102260219002932) (lf 120960239304844) (lf 120960239304844)) (node (lf 16846315731) (lf 765693307761541140) (lf 16846315731) (lf 16846315731))) (node (node (lf 11611021453) (lf 927833893154439208) (lf 11611021453) (lf 11611021453)) (node (lf 130853629116558) (lf 9150359765465805717532) (lf 130853629116558) (lf 130853629116558)) (node (lf 46734814781461) (lf 1080983764853276756) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050138345532) (lf 107763145932836) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1761431) (lf 123158389325876) (lf 1761431) (lf 1761431)) (node (lf 31339772813353) (lf 1134999473396023336) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057749) (lf 936856481008582724) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293461) (lf 101167015591986) (lf 3293461) (lf 3293461))) (node (node (lf 270351) (lf 981902377450422358) (lf 270351) (lf 270351)) (node (lf 1597507) (lf 8264979109117012951084) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 101164197019656) (lf 15369543845) (lf 15369543845)) (node (lf 3457359) (lf 7969939303522319876164) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 107212048072720) (lf 11208302727) (lf 11208302727)) (node (lf 102816082665643) (lf 8855256889685120040976) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297862) (lf 1117010363385823284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798647) (lf 1098986071150592020) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706439) (lf 819749701120606252) (lf 13892706439) (lf 13892706439)) (node (lf 92487031301390908245950482) (lf 9150404801462079504412) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441649815) (lf 8855446081551400173658) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056879) (lf 972867686713983012) (lf 1056879) (lf 1056879))) (node (node (lf 101165137297544) (lf 107214598209590) (lf 101165137297544) (lf 101165137297544)) (node (lf 1531963) (lf 9150512894450206359592) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 14966931530) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 1098997068280299570) (lf 3326245) (lf 3326245))) (node (node (lf 6509830161) (lf 1080987066810892384) (lf 6509830161) (lf 6509830161)) (node (lf 6912925767) (lf 8265123224305089069100) (lf 6912925767) (lf 6912925767)) (node (lf 8255266891) (lf 1098959682334261260) (lf 8255266891) (lf 8255266891)) (node (lf 3539291) (lf 114362497499206) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11342585993) (lf 783715955829489692) (lf 11342585993) (lf 11342585993)) (node (lf 59926403964965) (lf 1116971880478834704) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206735) (lf 7896134307331279798330) (lf 15101206735) (lf 15101206735)) (node (lf 13872528070710259286072) (lf 120956211920916) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 114358941237384) (lf 1116987276527599660) (lf 114358941237384) (lf 114358941237384)) (node (lf 33538930286613) (lf 9150666010240467468316) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769429) (lf 801722103908155412) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023663) (lf 108862791794726) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 981886984287633466) (lf 12550627475) (lf 12550627475)) (node (lf 1126003273486385306) (lf 9298167911833444024360) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1013431976714764496) (lf 14764728412) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359031) (lf 120958627840056) (lf 3359031) (lf 3359031))) (node (node (lf 95119098552453) (lf 8855139796094808195088) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436383241) (lf 1116988373152989230) (lf 5436383241) (lf 5436383241)) (node (lf 7449927759) (lf 7969840193544191967244) (lf 7449927759) (lf 7449927759)) (node (lf 3244397) (lf 114362765934666) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 1098997069890912330) (lf 90119)) (node (lf 1026913085091496068) (lf 6715371526736136437776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 50033081278475) (lf 9297978763947629002798) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194287) (lf 1098986070613721100) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 837759151358033948) (lf 9597722763) (lf 9597722763)) (node (lf 4094009357) (lf 8265123208911926280208) (lf 4094009357) (lf 4094009357)) (node (lf 16175079633) (lf 8265105217603160948794) (lf 16175079633) (lf 16175079633)) (node (lf 141303956283577) (lf 7305658340891777351716) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570453523) (lf 107214061076526) (lf 5570453523) (lf 5570453523)) (node (lf 11363464594523139899412) (lf 7600833269868454576168) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16711885015) (lf 9932890132) (lf 16711885015) (lf 16711885015)) (node (lf 8658067577) (lf 115459861659686) (lf 8658067577) (lf 8658067577))) (node (node (lf 8043618171440365453450) (lf 1116999922454822970) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 6715398563727063498796) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 1826924) (lf 876645) (lf 876645)) (node (lf 3277113) (lf 7305793462074738245692) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3473789) (lf 8117540285406610391122) (lf 1335443)) (node (lf 8486322024707295297670) (lf 8043555114444149587984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713357) (lf 8855446057362144362542) (lf 13624713357) (lf 13624713357)) (node (lf 140753663541456) (lf 6272631656766815633428) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 9887652997286160605188) (lf 1134996726765027356) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103365704188044) (lf 8855193845887406506012) (lf 103365704188044) (lf 103365704188044)) (node (lf 133605361344659) (lf 8265123242996786741326) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315739) (lf 7674674287159932289060) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981059645083369476) (lf 1135014320159031342) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 9150368779262130241576) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 14966734898) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3219847) (lf 1098987172138631210) (lf 3219847) (lf 3219847))) (node (node (lf 103914386137229) (lf 117658683621460) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 1080958476085526572) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 1098968478158979080) (lf 1925283) (lf 1925283)) (node (lf 3457353) (lf 1098999267974676540) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221568645) (lf 79168327147536) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 837748699420852240) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929432590) (lf 1008919572671742004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028069) (lf 97866467393556) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 1008898686447255592) (lf 1171471) (lf 1171471)) (node (lf 3154452497) (lf 8855220867485170778140) (lf 3154452497) (lf 3154452497)) (node (lf 12544200349672429731860) (lf 1117024657037197396) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 141304224719069) (lf 7969903257133114802212) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 136347495333923) (lf 14429905047) (lf 14429905047)) (node (lf 11511308765289750364200) (lf 9297978760649094119464) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15101305051) (lf 107759388057668) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 7305793456577180106802) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 1080981571400237142) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 8265069181109560524844) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 1098986070345285640) (lf 6912794663) (lf 6912794663)) (node (lf 3391829) (lf 118760409858116) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355901063) (lf 1008895936393117712) (lf 13355901063) (lf 13355901063)) (node (lf 129204361715851) (lf 9150422809263519252496) (lf 129204361715851) (lf 129204361715851)) (node (lf 1712209) (lf 1117015860944044084) (lf 1712209) (lf 1712209)) (node (lf 16577880279) (lf 1098989369685524500) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140957193) (lf 927848737165393964) (lf 1140957193) (lf 1140957193)) (node (lf 1089973376620322978) (lf 8265069172313467502620) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061571222) (lf 9298240000213807661152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007679) (lf 16375906340) (lf 1007679) (lf 1007679))) (node (node (lf 1269787) (lf 1080963977066709046) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1134999473396285480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 14966980688) (lf 1827035) (lf 1827035)) (node (lf 3309867) (lf 103366441533496) (lf 3309867) (lf 3309867))) (node (node (lf 1351843) (lf 1117024659922944112) (lf 1351843) (lf 1351843)) (node (lf 963883583311200390) (lf 9298167914032467279916) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250155) (lf 7674584201973245181964) (lf 16846250155) (lf 16846250155)) (node (lf 3375457) (lf 1098993771087544390) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 7969939310119389642832) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 7895963147455695224848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328519691862294538) (lf 9150422825756193669166) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 1098987170125365260) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 89620667334684) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723173) (lf 9298167898639304491024) (lf 59927477723173) (lf 59927477723173)) (node (lf 1080987069898670224) (lf 8855446063959214129210) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1153058410315055288) (lf 6789167521225479897124) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161191059) (lf 878304193596047406) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 8264916056523206393896) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398278219) (lf 909817291058266148) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034785) (lf 120957419880486) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569877) (lf 113262784577614) (lf 51131384569877) (lf 51131384569877)) (node (lf 33538661785629) (lf 7895990184446622285868) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 76974940848136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506491) (lf 108864268189756) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3383707) (lf 120960372670546) (lf 872488965)) (node (lf 22542605918217) (lf 9297933711458680799248) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832771213) (lf 9298239972726016966702) (lf 14832771213) (lf 14832771213)) (node (lf 7718199347) (lf 7969732111551181389844) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246859) (lf 783718705078321192) (lf 10537246859) (lf 10537246859)) (node (lf 96218744414351) (lf 774704901304713244) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970752647314) (lf 9298167932724164952142) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2072701) (lf 7969840206738331500580) (lf 2072701) (lf 2072701))) (node (node (lf 85771907383428) (lf 113260637044788) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418967) (lf 927833887449972776) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 909830485197799484) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 972870985248866346) (lf 3178765) (lf 3178765))) (node (node (lf 846763051944411276) (lf 123156241842260) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516143) (lf 819749695819005996) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 91268592222216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244363) (lf 8117459212916736180292) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074183301) (lf 819744752043212816) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 981863889644191760) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405666967751) (lf 119852807913524) (lf 131405666967751) (lf 131405666967751)) (node (lf 136355885498596) (lf 1098979474080727060) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9731956875) (lf 1116999921246863400) (lf 9731956875) (lf 9731956875)) (node (lf 7583670313) (lf 837755296490618908) (lf 7583670313) (lf 7583670313)) (node (lf 103366625961301253300994070) (lf 9150566962934502342742) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153060609606975708) (lf 936838889694953508) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12416376969) (lf 138549404860468) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 8855274917277769089064) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 990900776048754758) (lf 14832853149) (lf 14832853149)) (node (lf 3490079) (lf 8117459203021131530290) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 1008926174237950042) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 1008900880974118956) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 115457848393736) (lf 16577781927) (lf 16577781927)) (node (lf 3408215) (lf 1098999268511547460) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2751537159) (lf 1116982327450206224) (lf 2751537159) (lf 2751537159)) (node (lf 8633913990596238000266) (lf 8265069165716397735952) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 1135043453861691444) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577650871) (lf 7969939277134040809492) (lf 16577650871) (lf 16577650871))) (node (node (lf 79724190736521) (lf 963877534184423468) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538930286643) (lf 8265105201110486532124) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332287348821) (lf 972852292678778888) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105595) (lf 97867675353126) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 1135014320695902262) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 9298122875837170237480) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095537232) (lf 14093639762) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3244337) (lf 108863999754296) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 1135039060579942512) (lf 1351717) (lf 1351717)) (node (lf 5436399685) (lf 819750793317351470) (lf 5436399685) (lf 5436399685)) (node (lf 68727060930661) (lf 1098968478427414540) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490145) (lf 1098997069622476870) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 8117540284307098763344) (lf 1597573)) (node (lf 127005338443943) (lf 9297915697060171284496) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893197963) (lf 9298086850338686091310) (lf 13893197963) (lf 13893197963)) (node (lf 7584211053) (lf 1098993767195230220) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624500363) (lf 981874339434151964) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 6420223628153316507676) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033483997203) (lf 963883575726997582) (lf 50033483997203) (lf 50033483997203)) (node (lf 8389615723) (lf 765702103854563364) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161240211) (lf 963877534318641198) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 783718697629237288) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 11140849702) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105597) (lf 6789203553321033809962) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736280076) (lf 981897981551394894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 9150368781461153497132) (lf 12685107373) (lf 12685107373)) (node (lf 1876163) (lf 1098959682065825800) (lf 1876163) (lf 1876163)) (node (lf 3178821) (lf 114361826410556) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 990910672525819992) (lf 2483134469)) (node (lf 3825541157) (lf 7600842263873569800208) (lf 3825541157) (lf 3825541157)) (node (lf 114362766885004) (lf 1080963973643681844) (lf 114362766885004) (lf 114362766885004)) (node (lf 16443662515) (lf 1098968478964285460) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940485) (lf 878301994170105896) (lf 9731940485) (lf 9731940485)) (node (lf 96218677297294) (lf 8043555121041219354652) (lf 96218677297294) (lf 96218677297294)) (node (lf 48933972369429) (lf 1080981565829988436) (lf 48933972369429) (lf 48933972369429)) (node (lf 14020102025499227553852) (lf 7748515306650433257508) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1237139) (lf 117658683621428) (lf 1237139) (lf 1237139)) (node (lf 1107986675685179542) (lf 1008898681950601256) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718605909) (lf 103361341546556) (lf 68725718605909) (lf 68725718605909)) (node (lf 3408145) (lf 134151827980330) (lf 3408145) (lf 3408145))) (node (node (lf 990895282651824268) (lf 136352529055828) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 17181409464) (lf 9150404810258172526636) (lf 17181409464) (lf 17181409464)) (node (lf 6778560549) (lf 1098971776693911560) (lf 6778560549) (lf 6778560549)) (node (lf 3359055) (lf 8117477227315245695044) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 927831143100301328) (lf 4765048839) (lf 4765048839)) (node (lf 32438747504683) (lf 1134986279256490000) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 138546787287092) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 7969876226739257507860) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 878297596391964716) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 1116978477548339228) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 9150666042126304673878) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609204125884) (lf 1098993768805842980) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14563844233) (lf 927841589735833654) (lf 14563844233) (lf 14563844233)) (node (lf 16711622825) (lf 7896134297435675148328) (lf 16711622825) (lf 16711622825)) (node (lf 16980353181) (lf 945866978798223434) (lf 16980353181) (lf 16980353181)) (node (lf 3227941) (lf 114361155321906) (lf 3227941) (lf 3227941))) (node (node (lf 122056126677134) (lf 1117012567442522202) (lf 122056126677134) (lf 122056126677134)) (node (lf 1630279) (lf 8265105209906579554348) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 9127690248) (lf 7315742795) (lf 7315742795)) (node (lf 3391835) (lf 7969903275824812474438) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11342520455) (lf 756694358065217564) (lf 11342520455) (lf 11342520455)) (node (lf 3020251149) (lf 981863889644453904) (lf 3020251149) (lf 3020251149)) (node (lf 6510223377) (lf 8855401025763917086774) (lf 6510223377) (lf 6510223377)) (node (lf 1693423836756623416) (lf 118757188632596) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 79724123619464) (lf 1008913530458210348) (lf 79724123619464) (lf 79724123619464)) (node (lf 33538661834773) (lf 8855446047466539712540) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769431) (lf 9396019212) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 1098981674311974950) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 107214866645050) (lf 10537361547) (lf 10537361547)) (node (lf 846779546229620890) (lf 9298140890235679752232) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 106390194929471083827036192) (lf 14496292952) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3391797) (lf 1098993770148020280) (lf 3391797) (lf 3391797))) (node (node (lf 88255274378863047984037892) (lf 6420169578360718196752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436399625) (lf 963865983540690990) (lf 5436399625) (lf 5436399625)) (node (lf 1957999) (lf 7674611223571009454092) (lf 1957999) (lf 1957999)) (node (lf 3228003) (lf 16376184902) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 120960238452816) (lf 1597575)) (node (lf 6715398561535624495238) (lf 6862963493724590800912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027415749) (lf 1135002771931168814) (lf 14027415749) (lf 14027415749)) (node (lf 140753663541456) (lf 1098999264753451020) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 24740957921293) (lf 1080971123422527516) (lf 24740957921293) (lf 24740957921293)) (node (lf 103365704237220) (lf 756690504942682140) (lf 103365704237220) (lf 103365704237220)) (node (lf 102158438020456222074355730) (lf 8043744299713359953998) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599027) (lf 7674647265562168016932) (lf 16980599027) (lf 16980599027))) (node (node (lf 46731190509587) (lf 1080971124630487086) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 783718699776720936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 846774592856358962) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248952545) (lf 103365502009386) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914386186389) (lf 1080977173353726030) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021037) (lf 927836086473228332) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892547) (lf 7305649318299359805448) (lf 1892547) (lf 1892547)) (node (lf 3342661) (lf 118759872987196) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 878294295977984016) (lf 134154914988120) (lf 4630814725)) (node (lf 10920724715757726105608) (lf 8855220860888101011472) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1695823) (lf 1008908577555300404) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 1098971777499217940) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246853) (lf 927848736896958504) (lf 10537246853) (lf 10537246853)) (node (lf 1071952929991475342) (lf 9297933718055750565916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51133264076869) (lf 1117012562409111636) (lf 51133264076869) (lf 51133264076869)) (node (lf 14020102025498287898684) (lf 1098986072224333860) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12282159251) (lf 131948911951907) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 6863008542915004121128) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767837) (lf 945863680263340100) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326229) (lf 828760195219259442) (lf 3326229) (lf 3326229))) (node (node (lf 778273) (lf 981902379597906006) (lf 778273) (lf 778273)) (node (lf 565315) (lf 8855274919476792344620) (lf 565315) (lf 565315)) (node (lf 134155788124324) (lf 1098979473275420680) (lf 134155788124324) (lf 134155788124324)) (node (lf 3490127) (lf 8117513256112264724548) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355786375) (lf 963859940119330832) (lf 13355786375) (lf 13355786375)) (node (lf 96218878664843) (lf 9150404794865009737744) (lf 96218878664843) (lf 96218878664843)) (node (lf 8191291231262545068174) (lf 1008926169741606964) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986667575) (lf 8117459186528457113620) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 878301994438541356) (lf 13892968591) (lf 13892968591)) (node (lf 92487031319405306755432466) (lf 8264979100320919928860) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164807) (lf 9150593986731289870426) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056863) (lf 1098997067340775460) (lf 1056863) (lf 1056863))) (node (node (lf 118757323341960) (lf 963877534855512118) (lf 118757323341960) (lf 118757323341960)) (node (lf 33539064487979) (lf 981877083783987240) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 945870277333106768) (lf 778331) (lf 778331)) (node (lf 3162407) (lf 120958225186866) (lf 3162407) (lf 3162407))) (node (node (lf 303139) (lf 1080987068958376032) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 9150566939844758159404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181262891) (lf 6125057699778824273932) (lf 7181262891) (lf 7181262891)) (node (lf 3178845) (lf 1098992671575900230) (lf 3178845) (lf 3178845)))) (node (node (node (lf 756683911430455428) (lf 878297595318222876) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964941) (lf 1134986279256752144) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948559) (lf 8265069188806141919290) (lf 16174948559) (lf 16174948559)) (node (lf 1693423836756377656) (lf 1098999265290321940) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 114358941221000) (lf 1116999921515298860) (lf 114358941221000) (lf 114358941221000)) (node (lf 31339638464533) (lf 6420241649148895789096) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901717) (lf 846758100181942292) (lf 8120901717) (lf 8120901717)) (node (lf 2023647) (lf 1098987171870195750) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 981891933633462330) (lf 14698111123) (lf 14698111123)) (node (lf 1126002723126591642) (lf 9150666016837537234984) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1153045214564942040) (lf 14967079004) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408183) (lf 1098999267706241080) (lf 3408183) (lf 3408183))) (node (node (lf 125905692598437) (lf 9150287701274697891856) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973254153) (lf 1135002771930906670) (lf 5973254153) (lf 5973254153)) (node (lf 7449731119) (lf 103363488743436) (lf 7449731119) (lf 7449731119)) (node (lf 3309933) (lf 1098992671844335690) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 1098999268914200650) (lf 155655)) (node (lf 1026915284114751620) (lf 6862945479326081286160) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328519692063694914) (lf 837765193840148526) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 7969885229540465754124) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 878304192388087836) (lf 10403029131) (lf 10403029131)) (node (lf 7315365933) (lf 9150566924451595370512) (lf 7315365933) (lf 7315365933)) (node (lf 15101206673) (lf 8855401027962940342330) (lf 15101206673) (lf 15101206673)) (node (lf 136905641107641) (lf 91270471270436) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10134659219) (lf 819750800632234030) (lf 10134659219) (lf 10134659219)) (node (lf 11363464596172608667668) (lf 774711500521963560) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16711950553) (lf 14966489108) (lf 16711950553) (lf 16711950553)) (node (lf 8658067569) (lf 1098993768940060710) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 1135009371618508858) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 6862972516317008347180) (lf 33539064438813) (lf 33539064438813)) (node (lf 942181) (lf 1998911) (lf 942181) (lf 942181)) (node (lf 3359035) (lf 7748515319844572790844) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3506557) (lf 118761349382226) (lf 1597587)) (node (lf 1384489) (lf 8264916043329066860560) (lf 1384489) (lf 1384489)) (node (lf 14832722061) (lf 9150593962542034059310) (lf 14832722061) (lf 14832722061)) (node (lf 17181843664) (lf 7231862348601457147924) (lf 17181843664) (lf 17181843664))) (node (node (lf 86321394720907) (lf 1135014318951071772) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 9150341751067296202780) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 9298140911126400680014) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846250203) (lf 101166076067876) (lf 16846250203) (lf 16846250203))) (node (node (lf 83418980840616371454885892) (lf 107214597963828) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 9297942731852075089960) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1004421476508172344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 114360618450986) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 117660831105108) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135011022429847708) (lf 1116987273641361452) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990851) (lf 7231871349203642138632) (lf 1990851) (lf 1990851)) (node (lf 3490121) (lf 12617351228) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10000375941) (lf 89619861766160) (lf 10000375941) (lf 10000375941)) (node (lf 828755251310133384) (lf 927820693310439440) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912858300615) (lf 1080977167783411764) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135043461982863588) (lf 1098976175545794580) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 1008913530189774888) (lf 3154255887) (lf 3154255887)) (node (lf 7583686697) (lf 9150368772665060474908) (lf 7583686697) (lf 7583686697)) (node (lf 48934106587207) (lf 1135039055815114836) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224719037) (lf 111061680865316) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10134659209) (lf 136350381572148) (lf 10134659209) (lf 10134659209)) (node (lf 1405189058262892584) (lf 837761895305265192) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 139103322218715) (lf 909835982755938374) (lf 139103322218715) (lf 139103322218715)) (node (lf 3522845) (lf 7748515314347014651954) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614215221262) (lf 1117010368419266646) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 8855364991469339918380) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 108860778528776) (lf 16040911047) (lf 16040911047)) (node (lf 3424597) (lf 972885278900027460) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13356032135) (lf 1008913528579162128) (lf 13356032135) (lf 13356032135)) (node (lf 6862972516324592599178) (lf 9297996761853464100880) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223439) (lf 1135030259721961524) (lf 6510223439) (lf 6510223439)) (node (lf 16577880247) (lf 7969930269934786052116) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361882121) (lf 94568939421740) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 1008892084881096732) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061472918) (lf 1826879) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974943) (lf 134151425327140) (lf 974943) (lf 974943))) (node (node (lf 1946378259) (lf 1080971125167358006) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 8265105207707556298792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 134154377887807) (lf 1827031) (lf 1827031)) (node (lf 3359023) (lf 1098981675519934520) (lf 3359023) (lf 3359023))) (node (node (lf 1368227) (lf 1117024657037197379) (lf 1368227) (lf 1368227)) (node (lf 1035941177349128326) (lf 9150666019036560490540) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772246187) (lf 7969732107153134878732) (lf 15772246187) (lf 15772246187)) (node (lf 3408225) (lf 8117540278809540624454) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 8117513262709334491216) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 8264898028930557345808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 9297996778346138517550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 7969930265536739541004) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 107212853379100) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 9150666003643397701648) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 9150593969139103825978) (lf 1728595) (lf 1728595)) (node (lf 1153058410180837560) (lf 7674611236765148987428) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12013723795) (lf 927848737299611694) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508531) (lf 8855211866882985787432) (lf 65424767508531) (lf 65424767508531)) (node (lf 67626072694859) (lf 1004423674189283364) (lf 67626072694859) (lf 67626072694859)) (node (lf 8657969249) (lf 1098999266498281510) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569869) (lf 963883580894396494) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 8043564137036567134252) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892581) (lf 1098955284019249160) (lf 1892581) (lf 1892581)) (node (lf 3522875) (lf 7969903270327254335548) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 1098999269451071570) (lf 2483101701)) (node (lf 3825541159) (lf 783705503489703952) (lf 3825541159) (lf 3825541159)) (node (lf 14832672909) (lf 9298276001523035996206) (lf 14832672909) (lf 14832672909)) (node (lf 16577896691) (lf 8117306064141126238228) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988683) (lf 92369915904040) (lf 11610988683) (lf 11610988683)) (node (lf 131403384971431) (lf 6715389547731715719196) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 9150666037728258162766) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727732019293) (lf 103365099356196) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1237015) (lf 113262784528436) (lf 1237015) (lf 1237015)) (node (lf 828762948696850582) (lf 92364614303784) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555817045) (lf 972880879981101116) (lf 53332555817045) (lf 53332555817045)) (node (lf 3244301) (lf 1098997067743428650) (lf 3244301) (lf 3244301))) (node (node (lf 990878240020267148) (lf 123158389325908) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17248526521) (lf 7896026213243641315372) (lf 17248526521) (lf 17248526521)) (node (lf 1876069) (lf 1098969577670623240) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 108864805060676) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221666949) (lf 878301992559493136) (lf 13221666949) (lf 13221666949)) (node (lf 101166412513416) (lf 1008885487811067920) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858267791) (lf 123151745450036) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554908754148) (lf 7748479269057321205780) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956871) (lf 1134999476013858856) (lf 9731956871) (lf 9731956871)) (node (lf 7583670289) (lf 85767544537116) (lf 7583670289) (lf 7583670289)) (node (lf 103367511432038939215151126) (lf 8855446079352376918102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609606975676) (lf 1098992669294198820) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14563860617) (lf 138551552344116) (lf 14563860617) (lf 14563860617)) (node (lf 12416639145) (lf 9150422822457658785832) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766813) (lf 13288333382) (lf 139103053766813) (lf 139103053766813)) (node (lf 3522847) (lf 108863597101106) (lf 3522847) (lf 3522847))) (node (node (lf 1237135) (lf 1008926176385433690) (lf 1237135) (lf 1237135)) (node (lf 6778691653) (lf 1080958476085788716) (lf 6778691653) (lf 6778691653)) (node (lf 15503777959) (lf 1098993766926794760) (lf 15503777959) (lf 15503777959)) (node (lf 3424599) (lf 13154222148) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2751537157) (lf 1116999919636250640) (lf 2751537157) (lf 2751537157)) (node (lf 8633913991695749628042) (lf 8855364976076177129488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412305) (lf 1080963973643927606) (lf 53331750412305) (lf 53331750412305)) (node (lf 9150697582724241866934) (lf 945837292856688660) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 114908697059469) (lf 981879287706239020) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579237) (lf 8855401011470265925660) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401685) (lf 990866691188293640) (lf 5973401685) (lf 5973401685)) (node (lf 2105591) (lf 1098976176753754150) (lf 2105591) (lf 2105591))) (node (node (lf 3959644171) (lf 927843788759089210) (lf 3959644171) (lf 3959644171)) (node (lf 138001394393259) (lf 8265123222106065813544) (lf 138001394393259) (lf 138001394393259)) (node (lf 106389051217826615441096736) (lf 14966997074) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3162419) (lf 7969930289725995352120) (lf 3162419) (lf 3162419))) (node (node (lf 29140078370853) (lf 1135043458626453624) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973270597) (lf 837765192095268910) (lf 5973270597) (lf 5973270597)) (node (lf 68727060930605) (lf 91268860657676) (lf 68727060930605) (lf 68727060930605)) (node (lf 3514795) (lf 120959567364166) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 118761215164496) (lf 1138823)) (node (lf 100616656707719) (lf 6420241635954756255760) (lf 100616656707719) (lf 100616656707719)) (node (lf 14698504331) (lf 1008901980485746734) (lf 14698504331) (lf 14698504331)) (node (lf 8657969261) (lf 118756651761676) (lf 8657969261) (lf 8657969261))) (node (node (lf 7453250302387237781643) (lf 981891931620196380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 756690502795198492) (lf 103915460059277) (lf 103915460059277)) (node (lf 63228026216531) (lf 981897974504915022) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615707) (lf 1098971778572959780) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 981891932828155950) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258007) (lf 6715398561528040243240) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003542139091) (lf 14966636582) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018097) (lf 801734199408476202) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663780156267462668) (lf 1008919577168183374) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 9297942734051098345516) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 6272631650169745866760) (lf 1876131) (lf 1876131)) (node (lf 3227973) (lf 1098992670904811580) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 734172510832263184) (lf 1098999269853724760) (lf 4630618117)) (node (lf 2751766537) (lf 783705505637187600) (lf 2751766537) (lf 2751766537)) (node (lf 120960239353996) (lf 1116992771199516724) (lf 120960239353996) (lf 120960239353996)) (node (lf 16577880275) (lf 91269397528596) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293082253) (lf 837761900606865448) (lf 95118293082253) (lf 95118293082253)) (node (lf 130853629149350) (lf 8264916049926136627228) (lf 130853629149350) (lf 130853629149350)) (node (lf 51132995625029) (lf 1117010363385823316) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020102025499227422780) (lf 7969876235535350530084) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1237127) (lf 117660831105076) (lf 1237127) (lf 1237127)) (node (lf 1107986125593821334) (lf 1080956277062271016) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51133398294557) (lf 891820484734795844) (lf 51133398294557) (lf 51133398294557)) (node (lf 3457297) (lf 6936804531906789441586) (lf 3457297) (lf 3457297))) (node (node (lf 270363) (lf 138549404860500) (lf 270363) (lf 270363)) (node (lf 2097340) (lf 9297978762848117375020) (lf 2097340) (lf 2097340)) (node (lf 16443547845) (lf 97865662087176) (lf 16443547845) (lf 16443547845)) (node (lf 3408207) (lf 1098989372906750020) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9597689991) (lf 927848735286345744) (lf 9597689991) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 819734302656217104) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532717199) (lf 1008923970718318644) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 107762072190996) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 94568939159596) (lf 13892706443) (lf 13892706443)) (node (lf 32439284441139) (lf 1134992876326256668) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748119) (lf 9298239994716249522262) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056891) (lf 8117540260117842952228) (lf 1056891) (lf 1056891))) (node (node (lf 14564139157) (lf 927848737836482614) (lf 14564139157) (lf 14564139157)) (node (lf 2039993) (lf 8265069178910537269288) (lf 2039993) (lf 2039993)) (node (lf 1135030266232520860) (lf 972888576562495562) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3260709) (lf 1098992670233722930) (lf 3260709) (lf 3260709))) (node (node (lf 2214830097) (lf 1135026963804553306) (lf 2214830097) (lf 2214830097)) (node (lf 5839118407) (lf 8855401020266358947884) (lf 5839118407) (lf 5839118407)) (node (lf 7315742763) (lf 16375676936) (lf 7315742763) (lf 7315742763)) (node (lf 3440987) (lf 7969930297422576746566) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9731907717) (lf 878294296783290396) (lf 9731907717) (lf 9731907717)) (node (lf 7315234859) (lf 1008885487811330064) (lf 7315234859) (lf 7315234859)) (node (lf 7583965201) (lf 8855446061760190873654) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070710259286072) (lf 972858890620960788) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 936828446616682632) (lf 1080958479508570156) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 29140480991253) (lf 9150593952646429409308) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901719) (lf 14966423564) (lf 8120901719) (lf 8120901719)) (node (lf 2056431) (lf 107763280150566) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 963872585778118714) (lf 12550643867) (lf 12550643867)) (node (lf 1126003273486450858) (lf 8855446054063609479208) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709890961617) (lf 14967046232) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424565) (lf 118759604551736) (lf 3424565) (lf 3424565))) (node (node (lf 88255274414891845003001860) (lf 702640710196887568) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973270537) (lf 1008901980485484590) (lf 5973270537) (lf 5973270537)) (node (lf 7584211023) (lf 765688909715030028) (lf 7584211023) (lf 7584211023)) (node (lf 3309923) (lf 134153707028550) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 13959528528) (lf 1204363)) (node (lf 8486322024707362447522) (lf 7600833256674315042832) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14832771275) (lf 9150548926545760272430) (lf 14832771275) (lf 14832771275)) (node (lf 17181843694) (lf 9396125708) (lf 17181843694) (lf 17181843694))) (node (node (lf 9887652990688889487364) (lf 1116978477548199964) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119165653132) (lf 7895963154052764991516) (lf 95119165653132) (lf 95119165653132)) (node (lf 133605361377491) (lf 8265105228598277226574) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599019) (lf 7748434241857140441124) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801187861) (lf 1116988376039227438) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 7895990182247599030312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 882803389875388466) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105585) (lf 846770195682263082) (lf 2105585) (lf 2105585))) (node (node (lf 121506572230805) (lf 1117005970372755534) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021021) (lf 94563637559340) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 7969732104954111623176) (lf 1892515) (lf 1892515)) (node (lf 3162439) (lf 972880880853516348) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 774708755769425936) (lf 16376365148) (lf 9463472261)) (node (lf 101716168335525) (lf 9150368766067990708240) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523139655) (lf 1080966172666970164) (lf 44535523139655) (lf 44535523139655)) (node (lf 16309182643) (lf 7305712375291212873748) (lf 16309182643) (lf 16309182643))) (node (node (lf 11610988677) (lf 107213658685480) (lf 11610988677) (lf 11610988677)) (node (lf 3154485289) (lf 783712100559470620) (lf 3154485289) (lf 3154485289)) (node (lf 51133264076821) (lf 1080987063388209236) (lf 51133264076821) (lf 51133264076821)) (node (lf 139105067245789) (lf 7969885242734605287460) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 131952334995508) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136297) (lf 8264961092519480180776) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 990899676335603775) (lf 68725987057693) (lf 68725987057693)) (node (lf 3375389) (lf 1098979476093993010) (lf 3375389) (lf 3375389))) (node (node (lf 221207) (lf 1008923975214694486) (lf 221207) (lf 221207)) (node (lf 581699) (lf 9150422824656682041388) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 103363220307976) (lf 1892455) (lf 1892455)) (node (lf 3162451) (lf 945863681135755332) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 963877532305375248) (lf 11208351879) (lf 11208351879)) (node (lf 129204361732267) (lf 837748701165731856) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125297806) (lf 1080983764853276724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712130791) (lf 108861583835156) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842263877932630150) (lf 837764099630121004) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 9150422815860589019164) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 9298167939321234718810) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007735) (lf 120957285662756) (lf 1007735) (lf 1007735))) (node (node (lf 118759605059732) (lf 981884785264377910) (lf 118759605059732) (lf 118759605059732)) (node (lf 67623924949035) (lf 1008898681950863400) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 972891874627551295) (lf 778327) (lf 778327)) (node (lf 3424553) (lf 1098999267303587890) (lf 3424553) (lf 3424553))) (node (node (lf 319523) (lf 1117015865977405536) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 9298140892434703007788) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 6272631652368769122316) (lf 16040943819) (lf 16040943819)) (node (lf 3277149) (lf 7969939304621831503942) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2885787659) (lf 107212853116956) (lf 2885787659) (lf 2885787659)) (node (lf 4094009381) (lf 8043744265628499492880) (lf 4094009381) (lf 4094009381)) (node (lf 14027448465) (lf 1008908577555513402) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554777) (lf 9932996628) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1204243) (lf 1135001675037114412) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 774711498374479912) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120967257) (lf 882786897200971796) (lf 8120967257) (lf 8120967257)) (node (lf 1958111) (lf 111061815083046) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 1008913531397734458) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 9298239969427482083368) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 120953527591004) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 12348915768) (lf 3424567) (lf 3424567))) (node (node (lf 774711505958748292) (lf 6346436645261274316816) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973352457) (lf 819750795330633774) (lf 5973352457) (lf 5973352457)) (node (lf 16175194347) (lf 1098981672567144460) (lf 16175194347) (lf 16175194347)) (node (lf 3342701) (lf 7969939306820854759498) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 155659) (lf 3252619) (lf 16376217674) (lf 155659)) (node (lf 1368103) (lf 7600815242275805528080) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 8264979110216524578862) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943791) (lf 108861046964236) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 927831143905607708) (lf 11476770955) (lf 11476770955)) (node (lf 7315234829) (lf 8855446040869469945872) (lf 7315234829) (lf 7315234829)) (node (lf 16174948497) (lf 8265123232001670463546) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410315284696) (lf 1098969579549671460) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10403094675) (lf 878301994572759086) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 7895981175048344272936) (lf 1499191) (lf 1499191)) (node (lf 136354476007638) (lf 81371108990996) (lf 136354476007638) (lf 136354476007638)) (node (lf 8658067553) (lf 118758396592166) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537050976269) (lf 1135014320964337722) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 7600842279266732589100) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 1998943) (lf 876647) (lf 876647)) (node (lf 3391803) (lf 107764756545596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 972892975481421906) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 8855211853688846254096) (lf 2751782949) (lf 2751782949)) (node (lf 14832771269) (lf 9298167915131978907694) (lf 14832771269) (lf 14832771269)) (node (lf 1990771) (lf 7674584206371291693076) (lf 1990771) (lf 1990771))) (node (node (lf 95117487743115) (lf 774711505823563816) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154468903) (lf 9297915703657241051164) (lf 3154468903) (lf 3154468903)) (node (lf 981902380672499858) (lf 8855446074954330406990) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846119099) (lf 828752498637864996) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312403) (lf 102265520603188) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 819747494782468136) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 12348809272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 936842188229836842) (lf 3293443) (lf 3293443))) (node (node (lf 121508719730837) (lf 119857706909780) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 1135001672419278892) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 7969741112153366380552) (lf 1990819) (lf 1990819)) (node (lf 3162443) (lf 16376102972) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 79169333919760) (lf 11074117765) (lf 11074117765)) (node (lf 101166412513444) (lf 79170474770448) (lf 101166412513444) (lf 101166412513444)) (node (lf 131405666967755) (lf 1117005965339246644) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135043461982863588) (lf 7674674278363839266836) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 1080956280485314600) (lf 5301739535) (lf 5301739535)) (node (lf 7583686673) (lf 9297942725255005323292) (lf 7583686673) (lf 7583686673)) (node (lf 65426915254355) (lf 8265123247394833252438) (lf 65426915254355) (lf 65426915254355)) (node (lf 141304224522429) (lf 7969930278730879074340) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12416376981) (lf 136347495456820) (lf 12416376981) (lf 12416376981)) (node (lf 12416639145) (lf 7896044225443127574568) (lf 12416639145) (lf 12416639145)) (node (lf 123709890977949) (lf 936857580520210502) (lf 123709890977949) (lf 123709890977949)) (node (lf 3359007) (lf 107764085456946) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 1135024764781297750) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 9150512896649229615148) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 114358336749576) (lf 16040911015) (lf 16040911015)) (node (lf 3490133) (lf 1098997069488259140) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7305658333200028598407) (lf 1080953530431176720) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913991695816810658) (lf 927820693713305616) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7583965263) (lf 1117024657037197364) (lf 7583965263) (lf 7583965263)) (node (lf 16577781975) (lf 114359142055956) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 107213927120940) (lf 5435957261) (lf 5435957261)) (node (lf 1089973376418857106) (lf 1080949679992766492) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 882780300131205128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 909407) (lf 93469628776486) (lf 909407) (lf 909407))) (node (node (lf 1946378251) (lf 1116999922186387510) (lf 1946378251) (lf 1946378251)) (node (lf 103916399648939) (lf 8855401018067335692328) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 972892974609006674) (lf 1827023) (lf 1827023)) (node (lf 3178801) (lf 107764488110136) (lf 3178801) (lf 3178801))) (node (node (lf 1400995) (lf 1117024662070427760) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 9298239971626505338924) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1126030764498567338) (lf 90169349013516) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440993) (lf 118760544075846) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 115462680232016) (lf 1204357)) (node (lf 100617059377319) (lf 8855193839290336739344) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698537163) (lf 8265069182209072152622) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 114358605185036) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 963859940924637212) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723149) (lf 9298239956233342550032) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033618231379) (lf 9298167921729048674362) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 7969759141945038684196) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 95668451049518) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 9150359772062875484200) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357961242) (lf 11006631972) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050865) (lf 11140956198) (lf 17249050865) (lf 17249050865))) (node (node (lf 85835946946058649289785356) (lf 963883583041880142) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 8264925065921484406828) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 6051198663690790535176) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 111063291478076) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 16376283218) (lf 4630585349)) (node (lf 2751782921) (lf 6715398548333900709904) (lf 2751782921) (lf 2751782921)) (node (lf 120960239354052) (lf 837769590141796404) (lf 120960239354052) (lf 120960239354052)) (node (lf 16846332147) (lf 90169885884436) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720901) (lf 107213658423336) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971407) (lf 6862963500321660567580) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076883) (lf 981902372551442516) (lf 51133264076883) (lf 51133264076883)) (node (lf 68726792364093) (lf 1098981674177757220) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691175943) (lf 10939433012) (lf 3691175943) (lf 3691175943)) (node (lf 1107986675685277862) (lf 963862685005807656) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057755) (lf 12617244732) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293453) (lf 1098999266766716970) (lf 3293453) (lf 3293453))) (node (node (lf 990895282651873428) (lf 131952334995540) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1540280) (lf 8264961094718503436332) (lf 1540280) (lf 1540280)) (node (lf 7315693637) (lf 93467615510536) (lf 7315693637) (lf 7315693637)) (node (lf 3293515) (lf 1098987173883461700) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221798021) (lf 837759150552727568) (lf 13221798021) (lf 13221798021)) (node (lf 101166412497032) (lf 1080943082922737680) (lf 101166412497032) (lf 101166412497032)) (node (lf 131405666967695) (lf 131948912214068) (lf 131405666967695) (lf 131405666967695)) (node (lf 138555110105316) (lf 103364025614356) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 11745239183) (lf 1135014319756378152) (lf 11745239183) (lf 11745239183)) (node (lf 7583637521) (lf 1008892084880834588) (lf 7583637521) (lf 7583637521)) (node (lf 103367511432038939215052822) (lf 9150593984532266614870) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060609606779068) (lf 7969939285930133831716) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14564139159) (lf 837769597188259894) (lf 14564139159) (lf 14564139159)) (node (lf 16711622839) (lf 9297996775047603634216) (lf 16711622839) (lf 16711622839)) (node (lf 16980386013) (lf 14966898758) (lf 16980386013) (lf 16980386013)) (node (lf 3178789) (lf 1098987172675502130) (lf 3178789) (lf 3178789))) (node (node (lf 1826967) (lf 1080983768276009050) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 1116987273641623596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108016365720617126) (lf 118756383326216) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490135) (lf 16376168516) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2751602697) (lf 1134996725959720976) (lf 2751602697) (lf 2751602697)) (node (lf 1417261) (lf 9150512881256066826256) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 1116992771199762486) (lf 62127843434513) (lf 62127843434513)) (node (lf 2039929) (lf 1098993767732101140) (lf 2039929) (lf 2039929))) (node (node (lf 114908697059465) (lf 981891932693938220) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579221) (lf 8265123215508996046876) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882133) (lf 9127583752) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105583) (lf 101166210285606) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 927848738104918074) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393243) (lf 8855419032465845207080) (lf 138001394393243) (lf 138001394393243)) (node (lf 106390194929471084095537184) (lf 115455969452114) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3309875) (lf 114361557975096) (lf 3309875) (lf 3309875))) (node (node (lf 88253503491431971867082756) (lf 6198808649475800924176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294601) (lf 927837185984856110) (lf 4765294601) (lf 4765294601)) (node (lf 13429734148749317144620) (lf 747674511205515276) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3539297) (lf 1098999268645765190) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 972891875969794128) (lf 1204359)) (node (lf 127005875314855) (lf 774698304234946576) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 1080959575597416494) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194641) (lf 972854492574449676) (lf 7584194641) (lf 7584194641))) (node (node (lf 1155085) (lf 1008913529384468508) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 6715371533333206204444) (lf 103915460010125) (lf 103915460010125)) (node (lf 102157552558725185994768402) (lf 1008919572671791182) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615675) (lf 6789203550022498926628) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 1008901984982138926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 6862972514117985091624) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439131) (lf 882798991828877354) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018081) (lf 828755797172748330) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736230924) (lf 1008919579315667022) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 819749693805723692) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 6789140484234552836104) (lf 1925351) (lf 1925351)) (node (lf 3260741) (lf 115461338054716) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 878287698908119056) (lf 14496399448) (lf 2483200005)) (node (lf 31338833158153) (lf 7895990169053459496976) (lf 31338833158153) (lf 31338833158153)) (node (lf 120959836651660) (lf 1135007169977434164) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577880243) (lf 1098969578475929620) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537279629) (lf 878304193193394216) (lf 10537279629) (lf 10537279629)) (node (lf 130853629149326) (lf 8855211860285916020764) (lf 130853629149326) (lf 130853629149326)) (node (lf 51132995624981) (lf 1008926169741606996) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672121417788) (lf 8117450188125295378468) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1499287) (lf 119859854393396) (lf 1499287) (lf 1499287)) (node (lf 1515577) (lf 1116985074618105896) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 909834883244310596) (lf 68725718605853) (lf 68725718605853)) (node (lf 3277077) (lf 7674674294856513683506) (lf 3277077) (lf 3277077))) (node (node (lf 270359) (lf 138551552344148) (lf 270359) (lf 270359)) (node (lf 2097336) (lf 837764094328520748) (lf 2097336) (lf 2097336)) (node (lf 16443547813) (lf 1098976174740488200) (lf 16443547813) (lf 16443547813)) (node (lf 3440975) (lf 114362363281476) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10134560903) (lf 89619862028304) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 7896026197850478526480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532684431) (lf 1080981565829988404) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896951) (lf 882786898073387028) (lf 7986896951) (lf 7986896951))) (node (node (lf 11745222791) (lf 107213926858796) (lf 11745222791) (lf 11745222791)) (node (lf 63225878454323) (lf 819740899725983772) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804250415303) (lf 9298276023513268551766) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056887) (lf 118758262374436) (lf 1056887) (lf 1056887))) (node (node (lf 14564139145) (lf 100066497560630) (lf 14564139145) (lf 14564139145)) (node (lf 16711622825) (lf 8855364989270316662824) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 13556768842) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 118759201898546) (lf 3309861) (lf 3309861))) (node (node (lf 6509830173) (lf 1135026965952036954) (lf 6509830173) (lf 6509830173)) (node (lf 6912860231) (lf 9150548925446248644652) (lf 6912860231) (lf 6912860231)) (node (lf 7449960523) (lf 7231790286609372577804) (lf 7449960523) (lf 7449960523)) (node (lf 3490139) (lf 8117504250012521594950) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11342520453) (lf 878296495806578716) (lf 11342520453) (lf 11342520453)) (node (lf 24741897609229) (lf 1080943082922999824) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 9150666024534118629430) (lf 62128917192721) (lf 62128917192721)) (node (lf 1693419988264353848) (lf 1098997066267033620) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 114358941237388) (lf 1080971124496269356) (lf 114358941237388) (lf 114358941237388)) (node (lf 33538930286629) (lf 9298167905236374257692) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510288981) (lf 738671709124853780) (lf 6510288981) (lf 6510288981)) (node (lf 2056415) (lf 1098986072358551590) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 963877535123947578) (lf 14698127515) (lf 14698127515)) (node (lf 1126003273486450842) (lf 9150593959243499175976) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345441489) (lf 134154914824255) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522869) (lf 1098997068682952760) (lf 3522869) (lf 3522869))) (node (node (lf 88255274414894044026257412) (lf 702640712344371216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5973352517) (lf 1080959575597154350) (lf 5973352517) (lf 5973352517)) (node (lf 7584210991) (lf 1098979473543856140) (lf 7584210991) (lf 7584210991)) (node (lf 3178861) (lf 8117504252211544850506) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 16376266832) (lf 1335435)) (node (lf 8486285992611741450374) (lf 774698306382430224) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027415693) (lf 9298122879135705120814) (lf 14027415693) (lf 14027415693)) (node (lf 16175186128) (lf 16375709708) (lf 16175186128) (lf 16175186128))) (node (node (lf 9887652997286160605194) (lf 1116978477548462108) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 103365704237196) (lf 8043537106642709839900) (lf 103365704237196) (lf 103365704237196)) (node (lf 120410953375891) (lf 8855401038958056620110) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599003) (lf 97867541135396) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836931262867980292) (lf 1116999921649516590) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957927) (lf 8264925063722461151272) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855771) (lf 972875382422962226) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105569) (lf 107763548586026) (lf 2105569) (lf 2105569))) (node (node (lf 103914386186381) (lf 1135020366734786638) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 963864884029063212) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891)) (node (lf 3211591) (lf 1098997068951388220) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 878296495001272336) (lf 134155183423580) (lf 10000343173)) (node (lf 92919941079177) (lf 9297942718657935556624) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556295) (lf 1116994970222805044) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224480056519836713138) (lf 7674647256766074994708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11611119757) (lf 963877533915988008) (lf 11611119757) (lf 11611119757)) (node (lf 3154485265) (lf 783712102706954268) (lf 3154485265) (lf 3154485265)) (node (lf 48933972254741) (lf 1117015860944044116) (lf 48933972254741) (lf 48933972254741)) (node (lf 139105067245757) (lf 108862657576996) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 131948912074804) (lf 12282159239) (lf 12282159239)) (node (lf 66524279119913) (lf 8855256902879259574312) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718556701) (lf 13154115652) (lf 68725718556701) (lf 68725718556701)) (node (lf 3391773) (lf 103366038880306) (lf 3391773) (lf 3391773))) (node (node (lf 221199) (lf 1008923977362178134) (lf 221199) (lf 221199)) (node (lf 614467) (lf 9297996777246626889772) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 1098981672298709000) (lf 7449927751) (lf 7449927751)) (node (lf 3227987) (lf 1098993770953326660) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355835527) (lf 981874338628845584) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 7896044212248988041232) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125265038) (lf 1117012562409111604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130775) (lf 1098987170662236180) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 878304193461829676) (lf 1187857) (lf 1187857)) (node (lf 133603213631667) (lf 7896134290838605381660) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571270) (lf 9150666044325327929434) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007727) (lf 1098999266364063780) (lf 1007727) (lf 1007727))) (node (node (lf 118759605059720) (lf 981891933365026870) (lf 118759605059720) (lf 118759605059720)) (node (lf 94902964506261946789871642) (lf 1080956277062533160) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 990906273405468735) (lf 778319) (lf 778319)) (node (lf 3162411) (lf 16376021042) (lf 3162411) (lf 3162411))) (node (node (lf 352291) (lf 1135030264486920288) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 8855446056262632734764) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 7231862344203410636812) (lf 16040943787) (lf 16040943787)) (node (lf 3342685) (lf 8117513257211776352326) (lf 3342685) (lf 3342685)))) (node (node (node (lf 5033271307) (lf 819744752848519196) (lf 5033271307) (lf 5033271307)) (node (lf 3020201997) (lf 8855401004873196158992) (lf 3020201997) (lf 3020201997)) (node (lf 132506252353743) (lf 1080966172667183162) (lf 132506252353743) (lf 132506252353743)) (node (lf 136905775554745) (lf 16375775252) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3422724115) (lf 1135014320024813612) (lf 3422724115) (lf 3422724115)) (node (lf 11363464596172608782372) (lf 6715389554328785485864) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 136904298930391) (lf 909808494965243924) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058960071049438) (lf 114360350015526) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 14698111115) (lf 1080966176089964602) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 9298275998224501112872) (lf 33539064504365) (lf 33539064504365)) (node (lf 1153045214564909264) (lf 134155183292479) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506487) (lf 16376070200) (lf 3506487) (lf 3506487))) (node (node (lf 1026915284316102818) (lf 6420223621556246741008) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1477229061658427400) (lf 8264961095818015064110) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 16175194343) (lf 107761535320076) (lf 16175194343) (lf 16175194343)) (node (lf 3285391) (lf 1098993771355979850) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p34412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79c13345218ac6148220cc3c7083141660f4905888b7159c22d44598ace116222fc56708bd12961e484a484430794110421d83ca0872111c1e5044509ae0f3826a85c307a417042e583d20b92256c3c90959129e1e484a68437079410d43e7878a0f9a273c56509cd13962b284e489c7159427142e983d20ba2171c1e905c50b9e0f482e684db079c13643e9878a0fa21f2c3c507c90f861e283e087c70f141f144ab879212aa26fc56509bd13862b284e08af715842bd45298ac614a2292c5630a49148e2b185228a4f158c29345798ac215e22bec5610af945261e29150a24b0d3c8a4511987924462886c1e7221916a62d49124a2df16dc86250eb83c643aa844c5652111429e0f490a6a2db0af41658c6722d71a345fc508781f2017410f473f8ab215bc3f2881f0e7e0e9c0b490870326030c04b80f2a2d32fe406781d2a2c704b409b813922c630d28b3c21b0442171c15b516597f20b14633516398b2196c18e47498e9207128b0c19b03a5457e2cc86468ebb203c3ae515d85862fe2782c1391e0a056a3e7c7ed0f9d1df6407877ca2b701740e951598c0618728abc1750355455610d821d00161634101515380ba453c10f42b18dfe0ac40e9515180ca17341f4514f81ae034c013514d8026164c100514b8b36006c10f51498cc2451e09b83309e7b05f479e44a9879212a28a2c0cf20f1450e0b48190a28305fc06581d2a27f1c2c2ae8eb3091e1f443e9882b103e1f8c3e590db036e133289ec70b09f214ec894913b83ae3ade3f781910e8b1e443a24eb382de1a64247850e9c531a841ba4e259c523acc71284b71d6d15ce2ac857287a3010c1e851398aca158428351378bfe17f42d55135826e0cb2899c171004d44c60eb853b225f156438590db225b19c4895c7e7101b203c40651298ab2075c29d856ea24f36f46c581871b2143862dc90e09f7f39647e384b31f7d3f2e73d8fcb097240b27ccc6ed0de61b2a254c63d09513c162b2905f2236199c2724ef79c6e3c1425c8ef69f1339447cc84b91f1112a608a84a8a24b166c00d8220a247071c0ac5121839e056288fc10b0955447688b911a895f447425a84af1d69447676784bb1d65446e02c8220a233158c2b284a4a22f172c2e386fe85b3078416c4ed18792042c2544e2d8d420dda714ced11c5212d47164ed1898212e476851158e260eca889c3c90951444609b8332a21f1a841bc510d8bca024c135510b8e061ad2102c1e30b6e081278ec2831e39442615a91078c16181c2d5425783be01f412b51059f860fbc7f34af197b62bc404d8a84a2071c7c1db510183c608f41988222a1ff10642238438a1fb1d7c39550fb845e37b287cc7050d6943de09c84e2a1eb00d487750f3838e056a878c1e3052e4392877c5af079d1e663f08798a1db071c0af50eb8b72013c10150e98b6e191a842d08502451ce63f08738a1cf011c0fe50e5808e0812871c6c90c911cee3c7873aa1c3013c10050df8b2e1664354505f8b9a417a86ec11d0321436e27c856ea1b31c7c1d950d78e261b3a86ac71f0769434e06780f6a1a30e8c867c713076943362ac870d08ee15c2865c3c50ace15941f450c98e3e15fa863c08104a91db640b876ca18b078c0258202a187034407a4fd18b623f42860c11509590c6e1d4831aa17f0f1402f80db07d142f618f905ea177011c100476590561d9285cc7e5216f207c39f50b58272057a34ec69d0d3616aa859c0cf01f108060f18200843f079410f505f83ca417a858c71906960eda857c16b0a2111762b380db08b91fae3f687eaa15b04dc1a4815ea1571a640b78362a153158c35386fea14f18f408a82e4a14b033c079465d8c5a16ac32e864aa147023c2ce859b0b2e09b4850c179004d1a3630186208d131a343768688a13f1fe43a9509d8b2616341f2509b83b600cc14681f68e6f174c2f747258f2e1c9439b8120a1330dac0e950978f2a1fe640387f8a12b067c0e9509381a6074a848c66b02860cc2847c085211d1e9e3d388170f25423e041908d828a074a845c63b0d4e0b9a844c66b0286138a843c1d7038a15bc3a3882b0fc542163aa87ff0e6d420e05090818f4e205c395507f8312028a83ec47b20f7180431050798c060ae283bc69f0a4941d604380c08aff15842bf4625828e074a30fc61f0dde1892839c5d30be10416083810503a51176306845c8da7159c30684608da31b4437586d2a0a707a482950718ace1172837d06103a51e7640b87a68e431c843ce475f902e1d7a3e0c13903a51e7e39287c08e471c8c3cf506d8b72419a835c7ab100e1efa394c7290ec51ebe2f887a7102e1fda394c7290f5d1d6e40b875aa0d30f0c1e84761900e1d82833c1e304094196085812aa0c71fa439ac8050e6904fe09e8141004d04ee09f813b004d418609a8133004d417e0328220a0bb0e541da505b8f0a20ac40d505982120b92327c25b056d192632785910c9137d6140827f04e237d282bced9050e379282acee5050e37aa78ec28704e63c727bec6171ef9414e084863305c9414609b815ea09b07240d841f383b607ca16fc1e50b320b7c11142eb85d6413475782ed1e813cf6375825f06f10bae79e82eb05ee3a82827c6eb02ea0dda826cf651e7b3aa41788f3ca097185c7d250498de2411e02e806103a5411611e82a2a0871bc437581810a49) (ReplayFast.packedGroup 6 0x14f48c25199890e34328c4c48322b91a3634684831a1945762a7857c8d1b343438d806b03d6343459b916b174a4624346915d14a145ae59b82bd22d546261c99189017215c434680cb053a17f41364d0d9a1a319c59b839f05962e92897c1770a4d34368ce8c6315a6075c68686ef0e02319c59b871318d614f423883db233217b41628ba517f2059414882b7019e44ba8cec71f1a19466e0b585370a231a54288519986fa1f943ff86b70d2e30fc16583931749461e3d288249a1b2cdc6338d0d230d465e2078526a32b16c4146909b213e17c28c0c1d72301464e2388c62a30f319c03581eb166e461c6355191881e11728c7c157076d46360c086a70a4d462e0689189817203da8c3c705059e0b2c1628a51174a2fe406780b9073e03dc5698463090a318c29e81d7230b05941ed518386ca094415b517d819e0ada8b2c041040501ae0358b3722fa45928c0d0cd22ff42e40c9517d80d645b659b8d0d18ce121c8b65179819e0c528b6cb371a1a187c633516982d2064a8b3d0b907b545966288a50a2c71a7c293507f8bea0f542214c51859231426d3c52b1b4b12142be4d0d859631461d08ba480d701ac6358d0d18c614e46284d0d80d614ac59b91670af930d61ea83fe80d701ac1cf8ba5166e30d462cc2c914a130d603583b706920e7c62c8c3500e22e9459b907f0596086c633848721a531661cf8ba5166e25244a2819f015e06a4052906121ce343415e9168986b2e9459b90a5128f0af45fc494380ae01ea3b7c157035203ea39fc4852201195e0b58695091e143a035c06b076d0c5630182b683c3183415b416787b6118c0f0406b95a631ac035853f18a101ae5698c5918c6059c74181d718d61c1c2ac8349186a0ea459b837d22f2294403584e902ae15bc85280f30fc62fe40688785057a311c5d285fb072630fc0b486970e7e0d8c18a87f080d73a0c0eb8707069230d419b8b3706fa01ac32b804100e2080c0fe858d052208843b790d30c3e45923b7c1d70e0e118c07783db05661f9c5fc875d041208ea32bd0eb186a2cdc4a290a501e603ec5fc9155018603442318209188e0f6c6d38da50bf61f8c1f687b30885059e5698c5918c631ac59b81670cae45b45d2465783ae1c1c0b283db03c311c42328c6720f6311a0b3c1d718d61c1c59b846307b605945d282c9059629442438c6682cb1f9485b87e30f0a0df41c98c3f02d21a5c1b2819304a2025c14e406b83ae01a4117806b00da05942b783fd07b505961d4894712861f9c3f2877d216e458c0ad8119032206f40b4816502ce0c5c18e80090cae1dbc0f04c5998b23a0c8bc8a51090a15fc8bdc15701f53a0e14b90e698b30d2459b8c5922ce15fc0ab8d9e98b32cdc034822f00de294424290b30afe03e428080d1019a316462383e304360f547415179966e0b0c1678bf922b2319a8bbc4850afd45d61c982e6a2e71a542875167890a120c89851538ffe20a28a2c1cd02bd450635b913f8ffe1f92898cc67225f0b3c528511d816e06b2880c5510af943fe3f887e298bf05dc62f405780aa015c0e9474b80121d2a877c1c50fe9436e02081fca18f1c1c29e856ea15f180c15a507f857a0b2c1648bf918ce45145284f058f1a1fba759c1150c7a0b9a419c00b002e04aa39fc1d70e7d20c61e390fe905f440410f482d83ca459a415c1e51e09207e329913e903b13e4897481983ca447240bc1e522a5203e27c9130900f1c2c86d4805806241fa3f6c56322811f862ad8eb28faf0eec87747918bb6431a2b8c71d0c4110362ad90ae83df076c0f7425583be0952204c3bf08190f6e2ac8570863b0ea418e420b83ba082a106c1dd04190d861df840886330ea418c431787520c5a16dc3a706c10aa61d582a883eb076c0fa41f183b607c20fbc1db03ed07860f082da879f0eec1e743bd877a0f6a24dc3c10935125e1e084968a23156c28844418abe11023a3c7910e8d1e363c8878c8f031e443c047778f221dda0e2c7ed03891f1e3f687c68e871fb43a147bb8fda1eea3d2c7ed0fad1e3e3f687a48eb31e3c3ac47318f1e1cc2004c7e100111cbe3f0872e9007201440147b9900a1ee23d1c8050f451f1640787c48eeb203c3ba47cd901e1f323ffc81f10391f4e40f87d28f87207c3e14787903e1e1a3b9c81f0ee51fc641587f08e4f20ac39347d190561f423e4c82b0f911ece41587b28f0b20ac3c2477990561de23eec7ff0fb91e0e3ff87828f57201c3d5476b900e1daa396c8070e591da640c87688e9b205c3a647bd902e1ef2374c8330dd120a641686e88feb20c437447f3905e1ba23f8c8290dd1162e3f9858a8e9b1fc42c5474b8fea162a0e2c74b03891d1e3a681c48e4f1d1c0e240098e4e00228b8c1d70ab215c43f2881f103a1a5c35a51518832111421c435f874e0d7a1b1c3a706c50d961d383648a1f156c28744cd8aba1332265c55d0995133e2ae84ce8887157c2214407877e101a205c3bf081510161df840489330f0424c456f8ab215ba2b5c5590ad515b62ac856c87a30f0c1e850778ac641da88dc1e5223543de2b290f6a23f0f2488f50bd8b9a42f2872c1e321c9439e0f190e6a19b076486650c18c7a430284dc5b12135427602d909ca11707a484550ab874e42aa101c1e3040507f60f181fc83ff078c0ff44618ace1182132c1e704c909a60f3826884cf)) (q (ReplayFast.packedGroup 6 0x2a345788dc91479410e1c98a289b930b048fd8a2895e32a3429e81d70e0e465c51485ed15e229bc23591dd0fca1ffc35d4af1a322117454284010d2a10348c386b695bb05b432c8add059a2bc416391ff17252bc68cb8af1059a0d441678b0e95e3465c29e90cd0fc61ecc3f387c5059a11dc03583b70dd62bc436f869517b606048c88bc7018e11042008529091a2f3c08e84f709852bc629e91a695bb14f40eb816d00d611cc8ee87e5216e410a348c045018105b632c816c8bd314f48b8416d80d61a4457c89fb15ba17a40b64ad9858e2b1244fc2cf154905b623b816c8d231c1c29e8691151a298c23891708d2314f43838691192211cc8b8489d874e1e143938363025a1d8616983308d2314f4383806b08ee45c486687e5216e075c35586491902047427b81971cd2406407181531b9119660358af115f227ec16382cd158a2ae48e889fb15f2118c0b685e98a722ba22c5c1c90a4d05b634b83a7059e2a940ec82cd058e227c44e87070ab20f6c8fe91410fc61f943f885eb0bd21e143ff869102da0d1c56c82d50cb20b6c2c5876123d60d8a0b6c651158a227c44e83b723e61bbc1b182db23f205b412a8ad90ec219642c54af188c61c1c0eb853d23ba45c43f287ff15e22a3453191fb145217b435d51fb87260ebc8eb8a3d058a0d445084af188c6075c8ee87e5216e1c1c035853d22e22bc46489043a0862f9404d91a3832e0474661504387260ebc8eb8c2905860d445bd4af180d60b3416791a323fe2c3c1a882cd08c6075c8ee87e5216e1f9c3e2853d076e1bac5e7811d21ba13dc0cb84c302c605ac578848d23f6410a8ffc2c7059e0e4c1d791d706a22c8a8fec6df0c2645028d1c2cf08c61c1c29e9171169a0d4423187070a7a45c41db91a309ee32028d1c4630e0e14f48b886eb03ae47743f290b70fce1f148d186951912320408e90dd0986058c246852523f7107429451a38a7a118c0eb91a323b947e610782b9039a0cca8fbc7390ec547d62e6806507cd47ce16982d515b2083c19751eb82da09528e8cadd232f0e4c8eb41e181b60782348c69121f1464e398879a801300243b14c638c1a122a035c06b18c508ee231861e80d708ec03590d52325430e05b90c298cf00fc02b802697f344fc2b74ba5839203e259bc5e520e1294634f91968477294411d806b23c20ebc1da91d118ce1bbc5d282cb05822cdc5fc80cf23d642ca8f8c13702b947be06580f6a3db163c2cf864aa3b716dc0ff51d194a202e4528823b01f601ac86991e117f2319c1628079166d44ce3e987e498d70d2486c4c6380d647846334c5f8c0215c2569c075004e05c409381aa847729442438a51090a08ea4a4c16923a125160b88173004d1d760bc81d28477318c6338a5100d625244a2823b03ae2b4c05b83af076a0d443778b37058a0b2c5fc8ba5019e429415b815100ea01c412d9133035508ee6338a5123b62b4c05b8c630e1a01ac1d790d1076a31ac3778c5f07b61f9c3ae823b174a0b2c1608b3717f2033c85291eb84820ae211dc23b14a1476e5288c6300d6433c63591dd0fce476c5d2875d0475476e03583af0596476a8e8c38923a108ee05c806b076a1bbc1d78337054607ac1a88b37058a2fe406790a5057201a4103823aa3d301c401351e7864e0b92887c175221d479633186fea3c718dc37f51e18e3a0ed2102c04b0409477e0259066a3b70d4459b51cfa2a210da62fc06b0a5614bc62f81b0a35f07548ee9131871246ba528d1cf14a2476c89851dd8a7a1c1c1ed51db966e0b0c5fc91d98e3a4562898d1cf22622cda8ebc3b504b21bac3778379039237ca8eac6f506f1474e0b491d18d2e0d928e7c06b239b0d441d751cb8b6a41a23e0c5650f81440638d9100a3931e8c3f451c78252049c013416784a60d92035c167237201aa8dec7cd099d460e28090b4837f030c0df9182a35705dc8cb416798ce46f40b3839f174a01ac05b82c1235546f66338a5102ce0e7c8de51c5a29e0ada8a0c70d228243326d2c7110a9e36928e1c4870c3d059e035816718a1470615982b90c0e09aa8dfc1c920ed059e3898166a37b0b345d251bb8eb21e6a8dac1cd02b146263879188a30b0324221416798d62b4c035918518c6059c5d291b518ce46e638e8c50a36f1a9c29451b588e20df48d9c53d0bda1c1c0eb83db0fca1fa43ff88030d6e1b7c30c51b18dde31428d2c0b1014e009a0b3d1a515a631ac8c2816718c530fe32d8131099d059e633853d0e0e075c1be871d072630fc0b391af8d2e14f438391ad8fca1ffc35a51a595a631ac8c291a518c546ae5fc80cf235301e407951a580d60e4c61f91a52352294405c807901f546a61c98c3f0d2e14f41be91a7a34643328d2c6970a7a1c1c0eb837d08c60f6c8d1c7e50ffe43e28d0c65905b1467e241861ea30b01ac8b6c71f18a145ae00782e49be7096415b4d0d8fa21cf262cc3d1083210ca628c351076d311e3a28826928f0a346f9406b80d62cdc628916d14a11a36136829c82cb07340ad406ba30a01ac59b839f174a316459b80b7174a434c4a3406b988e1a346318c6b0e0e2b4c0eb853d07b64614686871d00d607ac0b2916b1749467602c821e988f343438e868d18c641f42328c46a33345041ed518588c6343438e806b03d61a346318c6b0e0e2cdc8cc8a5103b20b245d2839f15a6) (q (ReplayFast.packedGroup 6 0x1a14325529f8baa17ba94ec3cf212e17ba94dd27503e54a6600e82e0a52f12e41e75275a4ea1d5a94ac28d03e54a4e03f850b0815427e84f85eea2ab08d40f9476383ca455212bc2570ec61cbc93752918c62444a947c59f04d94a362cf8646a51718c47685289810e09b2943c07d01394a162f2809304d94a0e11e90c4a5031f3c267527f8b9a0194111527d89a249ee02d83e6a4f302042ed840aa4ef01fc05052758f320f3a939c04f0b7241a2938c63305c549be03e80a0a4db038c04e425786b6175412b472d8e5a1d4a935c04d239549a60438264a10b00dc842526789a23b42842d08503e949960269068a4c716d41e852618c62447a92fc4f716594976020925b8b6e080a92cc0590435495e23f9242a4ab0e9c34b87f0a37746ec0f944a18b320f94250525383ce079415a44a18942139a8f1c7150c3918ee31d91e2a4a3195416a833b0631493e34b86b68c9f009c8a7864e83df00dc0f7524d83aa064a925c71b091215f2924c1390af61bb427252478ca613d433852458912490e38d857ea48304e40ad523f8dda48f637c861ca47714bc34a870703ae47741c791aca473023404184328883076406384410ae548de0c086a70a49461e3839186a46b032c0668026a4671c5c2bd523182e605c48f4c07523d14576388915ca45f05a434b8362a45b153c388839b0d9d48ae3348334a4531c1c29783daa44f0e7c1da52258dde412415c522383b211cc2b952218cb604c418e521f86a6485290ec2b923821bbc82e51d38722094c8e9521b8a7a064a90cc48521651e1e3c38828a42f14f45b152158e320eda909cdb9046a3a92908d203004d32b62388caca41f075c0b5853122ff45fc2b7520d850e0a046f3520b9dc209fc70e5209850a09f47704ab38a5e14f45594cd789fa13c4665852f19ad415e82b828104fe385a903c14309cd48163298674a407044c08781d2a4032a8455a82cb15e5479e0ba81d285bf0b7c8f34b3784d2181459b51ff88ce32a2656c465195947f630680db08bd47ee134808b010e03da887c39d221d47e62a986cea3e705d471651bd8c66192a8d3c16b0a6a43728d1d0e703fe07f4875858f001a42ae20c8436a11704c432d81c50efe0c6a821c0d704320ae26fec03d01812a16542817b05c1279630689e495f30acc0e68334950b429c54282e29513178c13546598d2a1ada0b6c65902d92a1631d852494df1bcc845833094c714e48d3444188821ee63dc87e894b70cb433282e68cb31aac03586490cb22a3453c870514b60e540ba905d209e0ebc86a82d3066e2a2429c8fa30a962a1434a86b510420d443ba8a1106020b2c08c8a29017e06aa52dc70514c61a5c57c8a890e3e1544881857d0af60cdc1a484790a02296c537904315012be653186970e0a14e435a881b0f0a2be41cf83af1f460d242a58a5b150a31be16a90aa95f3298c34b8a290bda0b041658a3d14222be456e8cdf14b606d416a83628cb31aac3248659072a0ebc1a88dfd23220e541d78175017e06ac0a88c6e9bfb2dec16482c317ca465c6144c6f9bfa038c6df4659a37a0d4463790d5073e464432c50438bea32ee09890428cb319645bd4c6fa37a0d441a4806b197646441cf8c6f059e2ddc8e88b4c98df31bc65f4cbb99c21c1c8d14c8182120b82637c0bf190231bc16a91f30a5614bc0d88177197547ce7d090cd0a961f8c65d8785215547ae0a184e4a3a314e434b91a6a37b0ebc88183b7073e1c048d182cd17c22f3c5de85390d2e1ad489f90cca34733846488cc303b21a5c29c86b5104a1fac23983daa33304e42725191859e0b345875187a35a15ba821c55d074e196c16a831b0f031e043744cdf8e0e466257cc46308d60b5c5374af5a29e0ae24fdc3c9078e148a4f2c0db0571227e1638b928cb30b245f242d788ba44340f0416d82da0b5c57a8af913f61c7c628889e85af05b4355806b05ae2a2454690d50e3e0edc3248a790a7e047432c8a850a8627940aa857a8cb30cdc34a90f910421dd4628834906020c145088a5b05aa07b48218a6285af05b432c82d68d73103c66f465980d6196488186b90a7e0b3c8c346b98e3e440c355864900d60b3c35c857b02aa27948c3c35116c1279608e8e7a8d730b34167910321aa01ac2a1834906a22dc45a08b0f13ca0e4c5a6465983aa32fc29f86b90cb11ede8de87b6a2e304c432d90eea28305ec0e94dc98e3e15f266fc6eb0dde32362938c89839241c2578c6970d2a322256ec347076e2b6637686ef23f1279634b870505aa42ac4f0c7850e67206c35a46d9988e064a35cc2c7059a30948cb8be08cb332fc646811d02d21a5c0c88c4721f10b5e0ea816d00d6338488190d505ae0e4c5f2809b0cb2118c23c8cad018e1b640ea835116f601bc0748733216e468a32ccbe522060cdc38f806b0afa14ac2a18cdf198605ac34a811d21ba1d043a18775104a0c1414086b885af0cdc0ea86ab00d632441d2826f0cb22b6423c8cad018e0b5c36cc53f19850b5e34b816913c22794661811d21ba1d0439e87430eea1e143d98825060a0c041b286b90d6a16c416b85d50bde1b643fb844307ae1d3256cc71f00d643242be90e3198604740aa8e688cb305a438f8463219215f4295854319be330c86e873d0fa21f842808cd282db05b432c8af913f62b648cb82cd157119660b6865915ba) (ReplayFast.packedGroup 6 0x1fe420592a30102348c68c863302120b9c1b38d310d5e0a2c2f8418b8782350407a8d7b04ae35b425a80e51ab2142c6c185d3007204043eb87930f361e743de873b2526102c95184990242048c67a80811a46189c0c58d191b1234c414a836717160b8c688834905f634a212bc0f51af6360c1e08d410aca158c1e490c11a464b446828039098203fc3eb879b0e760484091818903160bd467a8d311b123444102c297171503d61e08d410dfa1bc42b285630542358c30d80f5040a100c12b8d6d094e446400b85992196332212bcd830782350452b84950d1633c41df87930fae00e412b8d0502a635d21dfcd83078235042d780e51ab2174c1df85650ace1e741b0843d1a9e452402d8d15219607742de874c8d170f041fc8d40880703d40728d590ac2159c201868b192d03d61e08d4114d234149688d6d096203d46ba42a19b0603946ac83c11a82174c52b85610ac610ac67a807f006a0a842aa81850dee29a468292d1034e35b4698848f051e420c20546f78ac2158c1508555030a0f046a0842b19ea00d40728d5900fe360c2b287d70f361cec39880a1051e34c40d38d050e4a04846b680fd094d0a862158cf505421aac1e08d41006a03946ac807f1b0616bc2e98a570dee1bc469886cd051e4b4c2f88d6d0fee1fec3ce87990816123c3eb468b88e23262102c5670ac632542b08cb70dfa1bc46b1861b04090f061e08d88895b164483443c194be16d41e08d7507a249ac890868522710f062da8a57039e13a42628d4f06f249940ad43798aca159c9674257990a0fb46a7420588d632e20c6c59f095903962b2856301ca35b42b3818d08320074253418d81ca35b42cf911881cb0f0468c8a570ac6159c0728cf50112360c2128423083217546bd8d410b2e163c2cf85af096a29f40c68d05020200e41e7879b0f2a1cec3fc81210246062c69890f11a220bec13c8d290be2362434286ab0c8d063652b85670ac6039467a841f0846022420c859714fa35046b180f582a60fe467840e58396025c07a8d0501ca063412b81b1073e08146c4425781ea3414072804b0de2158c2b3812b003a10642c78c510405063607a8d0501ca06340d3825705431b246c442578ac2158c2aa418d9b060f0437b81cb1a620de40c683c11a3209ec2b085630aaa10840c281271a8200d412b8d2305ce18cc6c4418d8782025c37b86f10d9a0a7c10240e58782360c04b8d11051a03941508b471a62360c04b86f70de2072c6bd86cf03621abc0c68aba81cb00cc07a8d051b060a342d883c11a3201f42ea8a570aca159c072818501421cc439787fd0eae17c40f986ab1b121924345868502a235d467884c515011a2e37886fb1a521a2c11b815319e103960198d83051a16c41e08d1900fa1754072872b0e621cbc3af87fd0eae09542f782c503e50f062b185670126179420c40e5806603d46828d83051a4a1c1e08d4116a633c4072841b1ac52d4e52b815316a50f061e085610ac6335c25a8d7b1b123396364855499af01f42ea8033051a16c487a87930f361d7c3ac92bd04a9335631982e681eb360c66a87251a82362408c809703a2072c9318cf10842106c6bd81ad1ac603d425b80e513ed1c960188101078212e439290f499ab06245a38d7a96a72d4c6ba4b47884210746a08d63168e33261f58d4e993f00540604c858aca159c1fd83e300b633c25a9c4c516a52e2e2db90e496a7353c5a3c5650ac6159c1f083e30b2e2c7600a841895db00ec94d4a7d8aca159c6ba84c507c2353a52bca570de20eda52bca7d14ad2a7624386229503353c11591491a2929f637e86f10c3929a625c8d8914bf4b4c6b64a578ac2159458e8a57199a327c2b08565199a1bc41aa83b50726489c669837d07423214576870b0bd2335252bcce50de22e2c1a883b50726489c1be83a114be0b3c6728b8b06a21bc41da8393244e0df41d08a5f058a0d541a4870d03a215842b2856314ae02e407981571aea335c2aa8d7a94bf1c342b2856716a62d1c54e8b6b08d617a252bc6fd03a215942ab85630ace29a45248a7d146e295c54085f5057237cc32a820714be494434c8780975b02e48d44b8b8ace15842b28c9d0bea158c66386f10aae0d241aa83b5072631546388ccf06fa320c32a87090f0f1a643c38c6e963b15842b28b1d17a63334165835116c92c762b28563163a2f546648c9f1ac62e2c2158d7b0a5a32ca5c5ccf5050e360a58ec4710aca4b5437e81d10ace358c5c582cb05820d441aa8a0b16d22c7415c914909fa353c6ba815719e203cc1f784291a812e2e38683370dfa07442b2835106920d545838bad17ae0b1432a84fd171619e415c88131012081c3f58779063a06dc2b952d5859e0b341a88b06993f11c42b2856708ca327a968c5650ac64b42969c63122314b4608584a6a59f016c1f152cd8e0e1aea965c5d3253b16bc94e510189064402964d0d515414b1e1aa83b6a58b07940f18246a587156429c8807258344ac33a52bf869a0cca105c053041516262c48498a57b0b0c0f952bb8d3e148295cc59904414ade1348597043d4ad603f809ca567053c0e952b182ee14a2957c07f0ba60d82956c31f04414aae18f82e4a40f19ac90347af80fe174c3d78360a55300ec2d983cea54f1db43a752a58d0a438a951c1030c5612621a1c309068549d693a81f6a543)))) (q (q (ReplayFast.packedGroup 6 0x4bdc99f9351161a1bd437e86ef26060d245d8881926aa3a141048b90a6ab033c97f9354a6070d545f28b0d144e0b0c5c8860d178a052c0ab8ed70df211a427a8ec917aa4c0c27253519b3a4cfc97b86ef18a24db499a932126a2367a9b6cb0d26da289a64fc00b193d4db60378d9ea6d710a42dd4d9d9b3a4cca9b4c3671a814d9e51282cf16154d9658282cf143d4d8e32485baa6c3067c0604eb19d620b141678a14a6bf2bf41628b80a6bb150c255535b80c642668e0909905654c1e95183e1002a035c95091c106d60aca6cec351267e366c97b858f0b1a1be46ce930326b603bc97f930726ab1bf498a814b03a6023c9aa52ff8dea1bf437792fea6ab4d5498a535b9a46052c0ab91911dae139427a92d5a5aa28826ced33f1b364bdc6cf8d9d26424d469a884291d714d4e1538afa86470c8c110535181da163c2c686fd07de0fec75f8ed708964d5c1f0860f262a136484c8d409b3b367c2c683491b3a183410e8e85045e3ac64fe82c715f536766cf858d26a2367475c85b51dc536761f783fb1d7e4d4c76b4d9b9dc2185c7644d999b3a3ac46cc83ed1b353ac61fa83fb1d614d660ab814b09c94d5e225806507c94d561b591c0a6a714041f0535194d6122c764534f8a0246626cecd9d1d6a0fbc75e47c987aa30d426787c90f4147268e48572a69b121499ac58f0b1a4cd2400c70910014d2e1b5808f23814d261b5826aa68f387c0718dd4a67f1bbc1db8351267d4d160eb9328a687021c159533f8b6e07f4873800b00824c846ea8349267d4d061cb82e6a3234644514533f8b1a088470f80e3263227f299ec1bd031d4cee2a786caa6434c8499cc1cd01e54cde068860ea66b42cc30780d101f14cce37783b6a6631a6487f532f97020b1c50b416d82da2fa2996c01d01814cae06880f2a65313f4993d2c10ae54c9639792b4a6470b3c4f853218b1e163498780f30ace033c30740a38caa19e204fc655176900060518001013d4c7e2368bc4a63b0fe47c9531ba25615ca98ccf11045e375298bcb11059e28aa400c6550c3219e44068800a62b033c15953138fd2200c30c53118ef24bf2987c1c901e54c3608682e4a617016c1f253098c1a4a8a983c47d0c1d4c1622592a2a607112c84e52fb8b1e163497d5301809607f2392c31f0e4a4ab297fc34910314bf64048674a5f70ab410f92f9802a09a297bc6ef07694bae2c8858d063e4ab400b82e88c9f494c327508b8aba422a418c5dd106134162968d04a52f00e494b52c38e064b0a220c46d08810b7e03082dea4174834905521b83ae486a40fc4f3103d17a61c185e8a2834bb49755121a2824482860c1112181420e0eb90829a9f16cc6a74d118a62344294ac03325292a0601b8a80a5eb00d41e752e58b5e41ca912c0d7244941fe233907e8caf14d432b48078ab2201a95fc27b25c9492638e83b6a18711f4861522f826e4afa916c501249147761c4922ea3571a8491650f583ae4772528c54914a11e462a591aa87770eec87a41df83be1e426bac4791ae94bce0f281e725e33c941538efea5df072407b52ed85860afc45352eb90720af441e52e98b7243c2973c5b30982353a909d2130466367a972c07d0baa0952971c04b25c3069c09552df820a04aa8f5c66b23d50d0e11482ed06854b0e27c92c2a5bb195418d52db810e020c15b47b987b61ee422152d9a00240c428590249fcb05dc2924fd39fca3f742858fd2a5af0bec6d152d38df21bd431f9136a57b018c1f14ca7838e06b2250c017027a1282535d2bd14d611a423a8ca694d74af45358467150d4b462ee8418a57b11cc238846514d94a8e2e283e4a5431be42b2814109ca4a6e02f81d2a4eb08e49095139a27244846e05139a28244e47db514187f2450292fcff307d6407a7aace6905ea3d52914cf4f05ea397a8a4cf5f05ea39fa8a0c3ef1fb144e61f98faca243371c1f58dc4a233497c59950cba22e411c11050c1839618ec17345678ace03440e950838a6215ba66bc4f319ad37ce2ac855d199d362616a83009b070e848674d7b8c0a16aa6bac5430d7215f26b6c6f520e1358e063846f0bea110a6acc71f0af5126695785d3087612642f74d4f807649d26a0c08704d534c637786f50d9534a63f691e90ac7158c8a04d238e324b1a68cc47d2315345683081589a2305ac6784d0589d61f84899856c99eb0764236922899e3075c0c94cd78e164812664c34902b9321631992aa96a718cc3234b4796a22d742358b5e95030bec0fa4a7d8b6e011c11e820294d31c2c9074589847e01ea090c50b0b124a4a002c0050241297e2c8820294af16dc9504739821204aa08fc7570e72047a3d3c1a30d211e565ba846516ad1c9600b82e48df7090488d46f7810e09a2357c31f05c51a2e172837a8be3007409545bd8f361cc494344a7830a1aac2aa44998c22122a24ac6330807042417343c1812e10da1dfc24322c90a862db82578082419a0e7c671031720343f940e581ca362207ac7a70fad039612b8d6d01ea35ec0728d590a160f046a084b51b060efc9518d230316341482981cf054234421dfc5d30f7e1e7c3d58797081600043eb41cf831634148b783c11a82073c2b286fb0ace4afc8a4823f1a9e0fbc67842a1831634141e08d4101ea35ec12b8d6d096a03946ac850b1b0616bc2e9803b0fae1e4c3ca879d0f7a) (ReplayFast.packedGroup 6 0x32ec1cb86c916020b8c6ac8b0505aa05549b45391961e0df4324839716022c149c4c169268f047489e4f15891a130a710c16d21a232ee691864882db1bbc1db8e21161a05b499189fd0d0a4e4473f8151268d05b67108b0d1d62183497b83951c422c0c2af83a306fa0cdc2f993171a460d2465d816c9c430a0413f8e208d0b4e2459a434b8dde0edc22780971d620cdc97b837d27160d2c11386851e2a4e340f69393156e348c1a48be51762195450486730cee1c0c38584e917ce2f7c3648d58a72716442c68395033e4bfc71a82f51dd60d241714f15844e0df419b809705960b3c50b8f1507464cf61aa8648a5ff1bd437e86ef0df20c8c1584685869608d411386849e2b4c8c1aa91910e120d2450c86550ce6282640988090e861de418c831d05ea06dc99e46859baa4bfc788434ba5ee16442c7834b0d0a2cd4586828104e20d541a48b3f0c920e5c6a08b4b05c61ace16a8f148d0b0d2c75892f72716163c9c48685050209c416686b326460d5432483971a82282408e8e388d670df41d183951426350450287051c721a5c17a86b320b60b6a342d38906963ac497b938b0b221a14991835506922bfc324839716020b8c58282d526d30474721468593fa0df437783a3072a06a498b8b010d2e1924342857b160a298c585434b9d624bdc9c5858f06962cd49b48b0ca7171bf40d1939286973ac437e834b27164e4e348814701a602140e9538ba7124bdc2c7938b26d30a041388f339d020bd479993691ec14e2e0f58eb1069618349c5932327124dac7349391823a2c129c7c53d21ea42e40cb434ba5ee163c1ca8d4106960a041388f3286974bdc0d1839507464e2419b8eb10c1a17cc581938b262e2c042af87050d2e0d2c8c8834919771c145808aff0caa495427fc8090ce50d2e58083370b221bbc2f9834b05c62bfc7aa8cbb160e122c27f934ca71b2e8c1648a4ea71727f42378b02a7132bf41668a00a6474e241659322a71327bc1668a909d634dcc7588b0d144e0b0c5c845e98e0e17a29c3c3e501ae0aca984d2f900ca4c22745c2751d154e161168e84a0df468c837538398520afc546538194220b345bd537f9bee0a1c7c0444f889e4cca504c2cd059628229beca0f140e4de62358a0c9efb3df47b7536380c208826f4cdb9045e3bba6eecddd1bd14cde2c7858d21a64cdc07b5361810a4d829a6c48b085615ea227d1b1089d36766a0839520e9113e6ce844f18c64d349b180f124154d8e227934d18c636749b9860d1a46055c9b15373a6f20b3416082cb13fd4d8e2458d590a9e109c9b1534d8b1e4bdc227934d26aa163430780d101ee00f42c986fd0df2055c9b9814b00e2159c0428423004e116c90190f707cd4dce97b8d9d089e4d342c7858d26aa183c06880f7007a318c6cd85930dfa16ec0a5815100e2159c0cf8085004e480c0bc83a50d92389460b82bd16bd4d3697b844f18c6366c6ce858f26f218349a68a6b26a3055c864534da6b64df47498087072a37f2749cecb050e378a631c24321b529b62a486ca889f113c5368d9d18c6163c2c693510c1e03449a586f72351318e2278a6d1b3a163c6318e932641318e631844f14da367497b90a5216616349bf909908523662631c44f14da36742c793211d264bdc6ce8a6d089e4cd499080ed0dfa4dfc63152f980ca087a191c06106453a4e37b934a98c7468c959444fa5ee367453691b1089e3a4c6318d5925f24d32631ce93089e4d346319378a69b43249bc860d14d63b2297cd3790b1a4dfc21390991b313a3e76c82751d1d113e2278d9a9d273a4c124934d0492163c2c6834726964be41114e939d264de49bf91a31dc209d437e814f03a60abc7484e93a6e6113e2c7858d0dfa4e041a38249269a183c111844f1dc2002c00a8061241a4d840e94de99d2609cc6f4538185960b342c78ee104ea17b49068e9114260e5c6a0537fa5f64d2a9bececb26b60a1c6a08de28ef71dcc3bd534381a64d0a6cac2751b294dce8d893729bbb0a1c13a8ddca6e7366c9bc860d1d9229ac6e492a50b7610b482a535b9d9609d4746535184924d36156934b9dc209d4748533b8caa4c9a7f2c655258529b69a892f71b3a4d6c9a6937308f216442db8fe50dde4cec6288a6ca34707249a582b294db1bd498081fd00164a8c53691a326f64df2536c5750aa2056c09c937f059229b453f83d51fe54dfe59a8b7b15462d7c27d811d1ced4df60fe800f234648b48898524a6f706040bb83a49fcb0d4c7f2860d26f34de450782bd14754de615f82c916414dce37790c918a24dca9bbca4f057e2fda9bac06309b20f9a3bbc7770dd14dce2dc858d03fa002c89c850107cd4dc61b482e6a6b74d446ce86ef18a24d6a983c7750e8142669839099217d4d6e2dc858d03fa439c005932126e2283c15e935b14754dc615f82c916424d6e306848b07ca44e285fc60d0dfa0fa485f801526b539f673e8e66a6a336748d89350a6df0b5496e533b8dea1bbc99d53078c1a4c1a84cc60d0dfa1364951801501ae42629b6c481266939f630b8e7ca6a30b2c16082cd03fa002c87385b70b72163437a86ef264227fc30683e52272122c9a8933b14254d462f690409fcb122c0fe800f0dea1bbc37c868709fe15d488991a31a6248dc7f283a49b3b4ccc3778c511b394cfe65d8bd4a6071c0c33a4d9d9b3a)) (q (ReplayFast.packedGroup 6 0x36c26eecdf51bb915362a6912ea6d34da433a53d3a6d21aea359c2530d654bf692a92fca7a32ffc16a8c06a79f1c2c2b953cd979e2ef429d81691d6f3adc2b6433582860cd29e5d3cb05920af451653cb94020afc58953c9964a0afc50953c7944a0b0c5c752cd97f24b329e2ca1715fa0b0c5c053c3961e28a41618b92a78327c41618aa8a77f28ac1618b94a77b04c426651b3871646ca9a1d34323814ee69dc8aa28f0f0ea43c3513ba2760f6a9dac47727694eee16082cd14594ee655b82c913f14ede54382c917bd4ed62358a1ca767281c1668b02a70346441659380a7632dec15e8c28a75f42e42b753ad8e162dea9d5d1491dc53d567aa8ecca6bf4d7c16582c116254ea685c8cf0a74f2dec1648a8ca1334c2484c538da71a1a129d2c05b08b54e8e16082cd14794e861f58eb8a73f0b041668a2ea5ff11c497f539da73a0b341638b8ea73b28e41608a2483171a540c5539b8e0e14e42b747b78f6e110a9ccc13d09554e5e00583e4a2d3075c1c29168a727149c290817b22254dc676482351b8d4db632984cea6d31ffc40553558e1a15ca99fc70d0ad548a69148ec09c7738ec1388e32a66f3c7c1388eb88387070c2215105a20a373a99ad1a303a54bfe27e92fea64302cc09d531386e2074a97fc70d262615ca97dd2f10c2e3c3c1538f3082db16540b645c38b860ef2975c18102f212aa900c1430665459e2388a249c130fbc704509587f2374a837c03b03e9418e27d867a82db46c40b64ff18dfa1bbc005801500ba0184060909507693116527846918893886239870b1c413d5e1ea8d629cfb374c7e683ef1fe138860ec84fd0ae637be83180e88417170c1054da788ea119c50e419787ea3f620b6c16d032e369a6d4c7790639369e99b847d26421bbc1da83b70b1e16349aa860e97bb39cc17a8f568ed304449b84751890a03da396c46b1615113e019844f250d16b691881d2889f1cb40f9419782da113c0cb8271050216b20dac6ef076a02940cf81b48b5b163c2d686f71e6116b606780b301521bbc1da85930dfa16b4837474182d61b6432c45ada5f63cc20cbc16d089e07ac2c7858d032e1d042d6860e8e831bbc1da83b7090215f486492a5085a16ea2d6c4850ed64cd20cbc16d089e065c11a82270e8216b43a8858f0b1a183c06886ef076a0e8c55b8ba30dfa02cc23e8bcd25be4cd408e919d1c691d4606786ef076a0e8c1db86fd01662f3496f93550ea116b63a0844f032e1bbc0b68bdf076a08cc5f3870717ba16b41d2858f0b1a183c37783b70b2602a423e933502961da22d6c74117be05b4227819704662f9c3838bdd156e08d4113876b0b592f7637783b50b26163c2c685f320ba0294057819f17762e8c0da86970c1e159c09d813f267e2ec23a0c6ef02da0ed43a083a3032e0b142c7858d0dfa02cc5ee860f15524d7c5c480d108fa047496f8e7c97bb1d04377816d016602a41da839707460edc2278197046a1bf406791c125be4bac9aa8751173a2ace9c98d908ea34cd4214842b1ba237042608d908e831634227816d032e0b14113858f0e82183c5c7847d266a46742388efe8e83113c0b68197016e1bbc1da837d046a089c04b86f50e821dac99a84630856107c2d6875117c62f7438681d70a62459c688476b8dde0ed49aa83b68ebb009c830875c8b5b1bbc1da83a50dea4cd4215841f0b5a1d445ec85371ba11d469bd85268e83113c0b68197016e1bbc1da83a5076e08d4113920115764d542d6c6ef076e163437a93350856107c2d692ff0a4e2acc6d445ad83022acc6e841b58dde0edc06792ff2439065e37783b7012e05b422780b715221d4458581971b4a2c420cbc6ef161a037c2c785ad0b1a065c0f987530ed60b44152860f26da12049a841979b4e0ed41be8337006e0d545878741032b06540da81968e831c143a08743101a20948858a098dba19ca3a8c16d012e113c05b8a910dde0ed41be81d70ea20e5c580816906aa2c3c5048cf1216e1f944038b04941314ec5824751812e2a4437783b506fa2c3406f85930b1e16b42c683a516221d4430780d108fa02a405980f920c21da62b3817923d11d460eb82a50c1a0b44581876908d61d449c7834b806e07ca0b6c44f069605b41138a09050237d413f92fb1bdd282637783b726d2289c758860d178a05b411382330dde388455b938d076a0df49cb8bdf1a460d245f28bb10caa282433b867309d21c0c6ac854f17cd282606385f30df2204c4048a090f761de4073831d2442110c0968bd507a61404272539783aa11b4691834917ca2ec438593918caa4ca2710ceb10c1a2f142af82270dde17cc82e90d117762f9c9c683a70d2e348c1a48be517621c0c710536982da3ac430686ef26d20edc99182cb059e287411a8227046616443778a171a460d248c88a1927220ed43848655072e0df4339931710264e5c3f58a2508d643d29cbc81310121d0c3bc922106320c7451082f5036e06f428081910a5635629cad0f5225619ca9b4c16d05963ac430682cf143a157c11386ef0be641748688a1b262e0edc50b86970e0a4da29c9c2f51b694e4650b8a1b0dea1bf43778a1905c60b5477588191b694da61d38d230692464450c8e218caa1e063c0925082db07ac0b6920b161905b60f5920b1c4205b43778685076e4c8c2c892f71a460d2457f93911616) (q (ReplayFast.packedGroup 6 0x2fd23b7d1b923122cca359c2530dde0edc1da848902da180c0c5837d066e1acc15e81ed0ede1ddc17fc2d50caa0bfc5198771037a418a519c2ff0ee21dcc3c2880b06c61b543394777876a0e5c8c48c068edf0d248c48bfe8d670edc2c88349076a0e5c171858f04ce46e43b787770d6646245a44777869246e48c48b3c8edf46e48c48b1e84a705b4301818b1a4646e41298c02862701ac5918b410d662d32129c5590dde0ed4244839721a2062c1be83b7069205b48dc86010be61c2c3b783ab057a1ddc5958b27152a2ca406481d702d2094c27e84650ae61f8c3b287850e4e0aa4189835e8eef05b48dc86ef076e0d240c58489076a0e5c301858f04ce1644171876f27aa0af415f8a03140a1ace12982d50d660a041438e8921ce37c23b7c70b0dde122486883b706920cdc0b686010c061ddc5f78beb0ede2af23bbc18b02da180c30086ef076e0cdc1a4848921a21ddc16491c30dde0ed4244839702da180c868837d0c0228cc4f98a3102d23adc51a47778e1646e458c8b1515261dbe32a81d708ca4ca2244c18b02da180c2c691b90dde0edc1a4821d1a4618042c78b870ede36b43bb82bd16ee2d6492284890a0219248fd83e116d20f5477d82a71e451dde0358c2516463044922848903da14040ab864907c21ddc60e476f970e062c37783b706920cdc0b691b90c02180c77582bd0ede4f2c5f78beb17f62fd432a8703248a13a428080a325022fca3b7c16d0c062e1c0c58eeb05920af437783b70692348c8dc86010b1a07b4780876f1826309c92284890a02055c32483e1183e1dde07d83d521ce3b023b7c16d0c06180437783b706922e1c775818b05920af40f68f01076a0df419b85f3184241743b7870327a2301c6078bff05fe0e9c34b855f0caa1dda610c58f02da180c30086ef076e0d245c38eeb03160b2415e81ed1e020ed41be83371a4646e41d28c2124964914244852b09d2055c32480fb21ce3a52610c7030dde0ed41be83b706920cdc37a85f3181e2ffc2af83a90caa19cc404880b0fe21dcc34a82ff18420b4c9bd837b0dee09a404587ed029603ca9cac4890c3d3c0637783b506fa0edc19b85f3147e28bc51987030caa157c3398809101649543b98a31060a41744f9811d14691dbe925924509121dba775c18b02da2e1c7808eeb27294a0640983d502624a029cac2bf2372467c5064f018c0646e48cf8b1e970f05b430191b91a46062c5c38c03a38636b25c6c11d09852e1e2ac818b0dde0edc1a4833702da180430185f30e162e1c15e8b8d17de2fac5fd84fd08ca195405193291012075c92a8abd20ba2fb25c6c18b170e0af438585690dde0edc1a4833702da18043018b8d20ba3c049e98c03181a13f49c8c65501460b549948809036e418e3bc92dc9e031bbc5c6905d170e062c15e82c9076e0d2419b816d0c0617cc775870b0ab228bc51884fd0caa4bf25c6c18b170e0af438585690dde0edc1a4833702da18043018b8d27a6300c9c88ac6971b062c5c382bd05921bbc1db8349066e05b43008603171a3bae8e1816c971b1c2c5178a33272a27ca5c3c16d23721bbc1db83370692062c5c382bf23861c2c2ac86010c061bbc2f993c9140e280c27e84650caa19d440988090fd6495487a8b8c970f1c2c2ac86010c061bbc2f98b19162a2c9427e84650caa19d440988090fd6495487a8b869b5b36b416482bd147936b659182bf14212e364f7905d14092e1e549905d162d062e0b6860327da062c8dc8b87278a36945d04b878dde05b41db8349076a4fb40c583970c062e1c2c882e30b1a46e410e9189171e2ebc5dc820905aa3baa5c3d1b923122c2a0c5d3ed02da180c2c691b90dde0edc1a4821d1a4618040c593c317262f845878bb3178e491410485010c920f845eb83d51df508ee0ab8dac831705b430186ef076e0d249f683370c0217cc0c58d230c9208ec2c691b9069208748cf8b0b175e4f1c10484871e01062e5c78b8717122e0c5ca84831b92150c2af83a90caa1c0c831818b17194fe657f8b010caa1a5c92a881b22153ade08e8eb6a7ef1c2c27c856b0fce203433d53f58caa4d163859344813f1f9c406867527ce027a9f9d3e70ad54fc6231856aa7db05b43018d230dde0edc19b834927ca46e41da837d27da43441cb91c327864f1450f93c1023a44f40b48a1b27df0b0c58053c1a7822a429f6c16d0c06348c37783b7066e0d249f291b9076a0df430091c327d54e56232865527294fae9e1870b277e287c27c853927ce201c2b581d927d3119450e53e78fce1f9440687ff0cea1b748854a1f943e0b0c58253bfa77e2c429f2c5590dde17cc5c48b93170613e438583a90caa19d440988090fd61fc48948aa920ba43445c2869717294ea69d4856ca7ab4f5430f4eb788ca13dc0eb853b1d6d4e66272939909bd4f8e0458268a7c33a3c37b9056a7bb14a40e384e69e570a049ee4e8f9e563a3a9e9cc1308ca309a3dbc1310f6d3a5674a93d2a7bf1ad462381909d2b0a0474a53dd9e4e09c476553d38e064f4c33d50558d2e0b6a5fccbf9249d3a5682a82750dee3a523dbc3d50cb61eda795c27105023caa9edc6f704d2022c07953d9844e36aa92fd25f1f9d4e460eb9390a7af119458153d5890e05b2897cec9044e3bfa6d9c0fb1b5a1bdc1538db2a10f46748434df5845e08d47424db184e2) (ReplayFast.packedGroup 6 0x18fc29f8f14863b2e0c57f82c314310c665c48a1f160a2eac92282091bea055c6d542a9813e1cfc5e6818b0e7e2e440b686ef2206314419b8349161a07fc5d8820909f619dc4048c110ef214049108bd484cf369c0b0424583ca078c122423b893a18fa04fceeb0bfe18042fe818b02da1bbc8dc83b7069208740ff809f17c22f3c5e384f717262c3c1db8349176608241da82a91572434482e864904ce3a1c796823504750aa60358bcf06fa075c08e82a9072e11949e642a98c922f4204fc6ef076e0d2477591b90c02062c2f98bb7013e434482e82a909f22e3c5e18b0b175e2e845f18bb90756157c32a82090e061e02154c6ef076e027c868905d1dd62edc1da837d06920cdc300818b0be60c641548ba70a723a5218ccbc3175e2f8c5dc855f0caa1c0c97e42a98dde0edc0c585fd20ba099c8688649237217fc1a4821d02da07fc7968157076a0df419b86010be61c2c9f293eb05522c445da8bbf0caa08248a942a98e1615641be853927f206e423180fb1b6606a41178f0c813f3bac5db91b902da1bbc1db81ff031617fc1a4821d076a18042f984fb06920cdc04f8ab515522a445568aab0e16082432a867510121de4928831d155e06dc1cb92c31575027e1a48337013e2e845c08b9b15fa2e5c2ac870b2252075c1d580c9041219543f387e325861df43b287f11df60c64154835d1731027e1be8349066e047404f839717522e3c5858baf177208246c4877b24a12ea63859129268e1f9c0b4880d01462ea204fc11d066e192404f8b8f16162ebc1048bd19c6e0554784409f8e1644a429d809e976f1bbc1db83492372062c2f98bcb17122c145d58b9d0ab21c2c1d582090caa3c8c868905d17a22edc3c0c6970f013c8e0c58b890dde0edc1a48bab23722c141048337076a2ac427e81d7175619543858b9d1e462f441cb8bb722a74c449284eeb8e7e062c3778b9117ca2f7c5e684f90e160edc628833706922c345d88ba30412195433a881310121fac3bc912924a22adc82e8bba9d2b1c0c5c08b9b17322e5c1d5855f0d2e19548a986b4968305b42fe85ff1682062c7758e94970b286c9f78b84988f0644623910aa4eb4a8c2734e958bfe17f40c5816d16823a5489b524b87920f1490388eaa427073407c4e379c66089c71b51fb839a03da796cf2d1db63c241139352a27b1e2c1b14efb872e2e9a775c8d3058622a274ad2ed11a1395e29f93de943f287c5c44dad8e06484a6d3c1390a0d1cfe6d386ef1d2a1cfc74a8da71b4a1bbc628818b0dde0edc1aa8e571b5a3bec324935f023a13ec73f815520713a563778c510dde0ed489e905d21a2062c1db835506fa0cdc2f98e571b5a3a5477583490e12156429c93e5058a4fe289ec6ef18a21bbc1da818b076e0d548fd839706fa0cdc72b8dad1d2a3bec9af8349023a4f9489e82c502d22c028fdcc5123f5484e0eb8f22a3f70cdc72b8dad1d2a3bec775870909f2075c791935ea32305a41c090dc9613150c584506388fa03da197c1e503d20cba7abc5df0ded3cae89586769e470e3c29e8f01a7ce15ba77dca91058a2aa2775cb11058a2e52399d2550d2e0e243994ec18aba195c34a8eb78fa620a274acb0b1d130b145c74e6d868e0eda72bcb93058a2c3a6f8d0b7032136b65c482c51609369e308818b0dde35ee6288eb0986b18246bd4c21858e2e1260fc48501f1304e23487b697e739b42588e5697af08440334bd387920f14475920711b52f2627184df02820f925e2c3c9078a137a0c5d1b1031523e647c88fb0b5523ce47888f30b552c663dd907e8cf7150c29042d1956e14e48688be6831719ec609818a836b06d427a84ed179d06d65e484fb17ad062e33d80df02da1bbc1db81ff06920cdc30583b52132348c30682a50be61be40da818b05a246645f987678ece13c427a8be08ecf2f4c27b8bc885a30d240ab8155029e141c85990a51b3e36442738429214e10ac6e08db51ba20bd4973418b96162c0c1688b05161e2bfc9eb84f70ece1d6c0c541b58cf605b437783b703fe0cdc30583b52132348c03490b3214a118c0da842916322c2c5828b0f152214ec9fb4b19846a1dc675f83ef1d7119ee0b686ef076e07fc1a483370c160ed484c8d230c0618342f986f914661dc427d8c1f144e2f145868bb108d2031c037867b0f6e2fcc58c850117a9307e6918a3309f60d2419b8da70cf619dc58c881310121e3c3dd8779269e4b5460f8c21059e30d450e4c21983e01bc11792211431307e9d98f5713f9307623480c70f6d304e60984852191304e37783b702ae4862608cbf3181f08d476b4c0383ce079498a4bf38dea1bf43778dcf10322fae76b82271e0d2e1e318864a8cf728cc38584f9170e289c33d8bb0970f28cc5c384f90e160b3c50c80a30caa204c40787eb26464cfc8688539262d2e1e27c870b13fa2bfc33dc1d9267519de33d86d70ced2d0641f883d0b552c669b38bde946746445f24777a4ea484a3b8d36517991dbe98583e107ca490400b92a1033a04aa359cf2b26b5122619e80a2862705dc0d64253826e451c0ac810925c5082e06e81d283731c2c9f9418b8e16195433a881310121fac3dd87790ae606e40db844304160c720b6c16d0c0616442c786ef2372348c1db83b50692062c244839704ce0b8c129876f0d660c4c15e918918491dbe3b782bd2312))))) (q (q (q (ReplayFast.packedGroup 6 0x4c22708c5c50b55378e385856e84f703c430f427784f6378c70882771d953f667db83ed1fb14ee602d92a2890312042bf53b387da0fdc7ec4e6f9f7e12fc2588e6e9e4f0fac7c5472d8e5a2c32746d02f097239fa6f1c27b1e4d251e2e3821c84f709ec13c894684f7378c13d8e8c8e5b1cb458153b1a672057a9d7c5c50896183a78acf151f354e9e99c815aa72f0fbc7f944bd896612f481653958dfa480c889474b8a5a2a7a029c0530e954e3e77b822b1dc53a160f381e3053508c61188d9f045336e41148daa84634e3c11882371d094e3e752938d84563bba9c5c5af1dc14e062d885b31f994d9e2e3821e9b9b13742944dc39ed212e47b94d939b26370c25c8dcca6cb4d7c4d984ed13894d7e27a84fb13494d6e9098ba501f2159c6cc53598a0e37d609c84e696cb37d427a84fd16c94d5e4618471118d4cee6d7933b1e494c766de931d1f0d3786830815e9bbf377c1f78de0a43318f490c4e939d260a04708827f1d25099e1338158a6ab37ec1468eaca6a71be42e28bc91df54d361f78e06a6770fe478f5335881e116a990c0a92641113e13b844ea66302e421951ff8f1e1e2a782c10b0c7d338687a8f05129132b665691ff19c136263ba8d88a64f36ec0718df6a6471c2c99353178e1613cc98d8cd6a623071c0e6809520c142ee37e85df04da42ec04581d2a5bb4b740de8362a60f13e429c9186a27f44fc88552fd9d66481a5d4cba912914bb61c78b84a5ab0e3c64752818c2e410281fc50102b9408681d90210aea40fa928c2fd1cd1456e1638c1497a31bf45e8915b044537be6f783daa48b2fd41638c60a4330454255520da2ba19228e9cd9909cd170e02985c2a1af0e8486b51c983b21c2c2399328a34711949fa517787be019a8b4c6f50df24f728a9c487086542fe08a920697f314f45fc4edd9cf23b7417a8f5aa177023c7845099a3920ffa82dc59d0b46183a7f8cdc70c2e374a7f2c63305c93cce068845a97a301845e84f2da02a373c1f98fe69e47405430b903698e7194c32a8c7297bb2f7476b4f159f0e0fec6de4f098bbe09b2780c0b501e53bee2e283e09d2b079c0f1829c9d233a4474a89dc9d2313f47484eeb817203ea74ac4f113893a4627a89be9c730a7c1bb826c9c63075c9c74dd19fca2b2260fc2a71ded2f4637a86fd0dde2f42400cdd11fda0fbc7e4476b8dfa1bbc8d8876b1002307c30583b5076e0d240a586fb1c46468c02b8e31007a01ea718c6ef013e38c41db4e37810a020c0e94e3198c63772400c76b23621bbc60f860d0c06182c30383b5076e0d24400938b1c6e38c40ad9241039a42fc1598d9d00924d3489c4e31a36205b43778c1f076e07fc1da814f1c4638c271bcff1044138c6623809e900346c44004e238dfa0ab415793349b63002c00680dc940f28342328a069b4304441b482e09b33017c1f24c1fa3621dac400809f26e617f437b816d03fe311a400c09f02da07fc90541c38ca60f540e184ce8ed720043b586ef076e055c8bb4c1182ae440a400c76b243246c40b688012176307c04f80cb1b32311a400c48501f51dbe6d88da08ed705b48d88c110ede01d4100876b10011dbe0b691b11822184404f82cb0dfa1bbc0ff8801019e300c07980b3015238dc711876f1c6138de04f86fd0dde2314718c3b520c238c40e94e23819e1bbc0b691b103fe027c71187c1076a38c68d182ad188d388e06780f31806181c377816d236207fc04f82cb0dfa0edc1da8e2309e6311c12882ad04d6468c1cb862503a6053c83085a50c8e3b5c45782811e65388e04f86fd117e4184623934903a520068d8809f05960b0437785f316462c7c23883b7069213f419b8b15100209d4140920d1eae3a426ccc5df04d130468d891c31b321dac8d8809f1c6e4ec437783b702ae0d2404f816d00ea080403884fd1822388c30293e09c4717cc37c92a3233238e26ccd1c31c46033c07c80f3085202cc0548d990c1646c43779099076936660b691b103fe027c62382ad1806033c37e86ef076e0ed48d181d3029e41846cc88c903da2502711c09f236205b40ff8e230b2e38c271ccb2116ae2d9c0648b3e9c4746c40b681ff1c4538de5ba82bd1845388e04f8e230c0a38c69ed8c469c47183c2ef8c469beb2ddc2788b689b674c2c9ac4da7811e074a623d34b04e20a047984bd1a22e088a5e3c46322b92efe27e8dac976f14f48e98bb70f160a1c3a19168976f0e448e98ba9a0b6493a5c8c5592662420a5c2c6950a6e05ac6234b418e163c0257cce2304ea38c2557c53d275e486a50fc01501ae47020c7c169023a3624983818e901707b475f47c785023a023c0c1d702d24d54782835e8ef7011c83a4773850209c471c476f93ce0b2c465476583ce07940f48af88d0b1a14165938c8e7f4c8c9dc449da7024e9a04fcd23013d0d762e29356863b11cc9f4430180320f92064c0c908ca1eda154c2091b55062e6fa93d91b3d027e154809f0e7e2f940c591b9272a4f0a154c09f05520c042749245031646e427d8a1e863317fc30086ef0df214049a7857b272e1dba180c09f05524e5404f82a92202062c15491b9013e440c1a4831d0caa17fc0b6821d03fe0c645a0833727820c049819189277d0c060c5809f22064f1408e8349063a43541be83370dea1be4409880b0f8e1dcc6c48301170a0b4c1cb8649277e) (ReplayFast.packedGroup 6 0xf141ee88f10a06197c37f84e30d4a14544e5cb5b085d23c63248d8688af1efc0e686f908ae139428186f90f7e073422b84e71b0e18c40e48a510c8a16d4a1b47bf8f7e118ca2588f10f7e272c2688d8708c6316c2288c890a92192262dc50311e1272e23193348f7f118c47887bf1ada41c422d850113952d6e2da9069002216aa4e5c6010c0a361c2ad855908c6272c66c8b5b08ea16d45418433085e4cc405b8bd915de15543648c5b071634ba6b6c7bf08c650ac4788d871ada4e642689436a73323c42809398a85718241ee845ea7331efc6c38463027250cc22f83dd1ada15642ad89cb08c604e4a1983c70c36336423a8a831a7e35ac20983f909721f046778d03020e47a23dfc6270f57361c3188557027250cc9fe46279b0e18c431986270ab615746ab8d211ad6040c24d87bf0f5650aa478cd8711e2510c37c93990c6243da9ccc6f90c0a361c9cc94450b6a41a40088b5aa887361c2ab846320e2117c9fe83dd288a35b61e385b520d20044a2148f188c6512c6e68d8708c635b431886f9178a181430488f10b5537366c385b5288935b637c944709c611446b648f18dea118c47881c7081e373422d48f18022183430086f90ab2118c27284e308a241a46ba89d9122e11d443185670a2e10c405c82c111e135262cc859d07ba5132675c17b004d33a61e88ceb07e20ff46744ceb9a920fcc675544d986a116422f8417039a500c2d54d6d838e07346b68528a897103c83854498392114c294544789c2137c0e686f908bd332e9e28ccaa88b35cc1fb8d3ea88710442d5544188b2116c37c81cd09cd162e22c845b0dea162a644c5210a461bd464451b7830246daa1fc5490a4150f62ad8559196d50ee22c907109a20f740e494390a5145a68b48458a8731a8c35285aaa86f35341f58d3ea86b034422f54338df21144273543187f233baa17c70f0c41176e02380c08813012483440818abe156c04085db08114f0e2af855d0ab232746f98601278550b62298d98a847157c2ad9422a85750946c0542982a6340aa13c089004d50962af855b0ba61012a11c07f080d50862ad855d0202125aa0fc10b004d0b6631582d8a83b01c40af506d8ba6102a027c04f20d9506e33794198c9240e29e8c50327a1505e38683daa82b45942c6919c8c770e849a0876b0c75162602080590b11504e32086431869504633086fea81b0194a065047a08e088a3b8c7711b3d503e0aa93aaa81b17341f254038cce1392544c36d151141e6301907928060ad2a04d40909064322a05c63b05c55026a0386030e3a15d431054078906372231cc2b701ae088231ac6390c6a1bfaa02c6630dfe18e4273540381a609aaa00c7030d2e27844a453ff8906188a9fec62f0c5a1bfa9fdc5b70c991ac634a85330d6146b638385390d2e46b42b553f786fa43529fac34f22214fce95a9081255d4f5638693d4a307197c1aa81392332460c0ae803f27914f560ec84770ae54f4632f84e4a203128c2944e2387c23bec6bdc5c90dfd05ce87993d11c461d440b991010e3e35ea879c71f244d424e12190ea9c4715449e881c9035a2f5e8798d5882e715449e88e23024e04a484993f71c464f540a485010aa2424c0f3812927a215848f381d302ee05cc0cd93f304ba4f848e293f921562f5c20c93f505454fe68fa82b90c1a3bea9fbc1e727c2453a9f7c7170a0a15ea8e2c129024e453c0e98173238d424e711909321e7055488150939c4604a409393d10aa215ec37793e124a64712711d3ef0c1a15449e881ad02e605dc968909321e6329c0ac85051c461dac0e482b3053a08f49fad0eb086d388e9f7855127a2329c0d9839f1c454fbe2a893d1035a05cc0ba81c903660adc9f7839f27e74434135858f20d210da9f7c55127a2329c8498159035a05d40b981c905720adc005871f244e31441a4826b0b2e0882855c47923f9424e2b090ab028a4fbc0b99092a7df154485581530af61bbc094812727a24f849f6d253004e453c02c82b8a1571544855918f0af53bbe11382331ddd42ae9e88551035a07243a8817302ee05d465386ef05720adc02c93ed0af2057423c824100f6010c855910d086d4fb637785010aee4fb48fa825d08be106421a42bb83ca0aea9f6d10d04d6163c1e88436a7d7004400c807a988b311423a846714892f5e0398bd6a1570974855502fa00e40f4285902ea7cb123c1ea8fdea7c30f1c1e18436a7bf04dc0ac41f588f2117208fc037023e07d29e8d16d27a14f762cc864aa7b71f3c3dd81c2a7b30f1c1e1842ea7af18c42524e8d9d1a3f3a9eac5511ab10c062ce8300a7a315449e88d58a7a716646cc53d1a202141428080bf016e02ac2b08eb10ed61c7c82e90d521a2440c0d1819f1d0619241a4814f03a6035c9e8826b0b2e167c2f1866d0dfd4f4675882b5188e08842cc82e327564f3650b8ba3059e2bf260ec5f518394f2e2998fcaa793016c03d474183aa0e4404d8740a78f1bd4375861ca78b141438b857ea7871c5431153c18b6612e40809084a77f0d543254e11846a4a525adc3c51c211d2e3a58b630a5e2d6a9c5cb790a6e2a823a5c53b0e954c267b78f6707d63daa16fc10d05bd207e296881ea5f316cc9c551858bf64612250c66309414a562d892948a9b1a7c2a652018cd648028f9c5cd25f10e761ce91f295a701c45694ecb8b8e)) (q (ReplayFast.packedGroup 6 0x38ae75a8ecf097238aa97cd38125f23ae299ac39f075d4cc623b85e8a6531bbc8be504ba0963e4a992cb3516fa2d2c5bd8ccb167d4bf659182c714214b762298432a59b1b249fd4e198522318a638cc711c314a9e121925ca41b407413a8f249d3f3b841138f0e9c5f38bc1798e9e9dfb3ae41138ef49d8b3b141138efca3f3020c83851e79dde3a928f2c2a3010e0a6a8dfceb32121469e06782b8a32704e432f850309c545fe23883fea2d307649e74f618e1e456219ac66b06691f1e7b082f50f8d3d861408f609913322475d516186fa0e4c1d08a9909fe2a9a899c445257942a62db8200a0fb1114a064f418a2612aa722ce4505ea0bf47a04e459ca20bc47224fc58cc24fd27dec38f0d753d260b483890325153638c854c9cb34bf48484df38e260e8c8fc4dcd83ae14c4a0b91330a1d36a6006803d00821a326d3c2a7257d1df61d083b48acb15948f243638742478218bc49f09cd0b6e16a87e70fc61df43c2836305b606f41288317040e0ad26c4c71b27fd35f629e869707121ad26b6c105025605248b04d49874a0ed2697c03f283d346e27e870d08e24e42317c62f08e611c453b47c38f861f92686c47b0c4533ee1c990d499d711b487a4ce987424452668d0e7214933362c685990c99332e1c184fe995f09940458da6991b486490342d982064a9c16c47b788ce17d43db4bc5978a138c0e9810b246932267a482f51cb1320e8c9800098e312c470945ada0c216b215dc1e7057526ae14689aa98b715442bc4bf3928a06aa5ecd1370c392d6e018818701412bae2d8909f2529272e9928756937b00fc96f819d211926ae4d58e751f8a12e481349ab97e612fc2598fbc83bb13f4385833d0412028c9948809036e36a2029c1dd00a51efe38392cc89ff0cec16a86550d2e1c0c3df84fe91e30d440ae47cb8e3a18723dfc7790f0a4b723c4c2d523ba04746c487888f5747cc06d940c8db30e8432446d78a7a075c8c346b98a661f82320c535234e34343f0462d8dae1b5424784cd0a1e189e3e987ca8c37182c37f455783ae45fa087c463021e361c9e2920c82ff05fc6754417807a509a087c55d0ab2157c0878c9d0c5a186ca2284d909a2105c4cb89950ab6328c6c38c5b261616642ab86270d0229ac3228d290a9246fa2abc10f0c5a186c2ac855f18b64c2c2cc93b90aba3274a2284d7082e156c6518d870aae1904322869f0dfd1906087861b0ab2157ca22855d0a06327230dc41708c641a41e8804901f6043c316841720d2002c1f285992546361c2318a6b0c4e186a316c4170c5a33a4a22462d8ab2043c2af84170aba32746c3862d0a06192a316c5590abe157464e86310c5a37d2302c39f23c1115636c86b4882f361c2da858d021e50dc9858c5a821f18146e68463021e115420b8d870d721b0c326462f997a11d453a46278e2a1c3c322460588aa043c6c384630d021ae42c5c6c30c91115e25a8d6a88ab1154087855b0ab2360422b8cdd0e1e185c66c44579b021154087855b0ab21c7466c84750bda2a0c68c8bd888ab1c7c0874417821e1c7c20b8d870c62043c376855b0aba156466390f70ab2105c2ad810f1b0e164422b8cd908aa11d49318a8320d2012499544578d021c3c32444558ab615646c3863118b634fc6b58153196e12e468144179b0e18c408786ef0dd6118c2078459289241c2087c10f0c4e043c3d5862e821f18bc22a810f0ab2118c3028641082e26ac22b8c35081e50ea22bc55908aa043c2c5860508c641ec65e840f1b0e16d429586e1038206ec2ac84630a9615242198ae51982025c22b838f1899105e6e684630c5e18143208455021e155c2ac89ab082d19061e483c7078a45a220bcc351a925134a1c85ab082e41c447886fe8c0b1154087943c8b171154087855b0ab232dc3178d8708c6103c644858b079218c41ee84d10c0a323435289ca8c0b361c3028b5b288918be22a855d0ab2043c65844559a5e043c2ad855d1aea32ba087c46308aa15f4087854f08a9043e6c3810f0cde192222bc6d921f11156087866f1b0e19242ad85590aba115c6638d8708c615242ad85590aba331c34f840f272618c4644410f88ae361c370855b0aae07040dd86db0aba15643df8cc7137e26f46f9810f15d6315408e845506fa395c668869f2826190432186c91afa4e4a22ac7bf0aba115c2ac810f15d6315408e8df30ab6331c6c385570c5e33ec94584550ab615642ae8cc718e2414c68d82d519060dde0c086a706ed11563309125026e18cc2018181236e42a422a81d28c5f0e3c66886410c864efc1d8410f8f7e115c6f9810f0a9b0d541d9410f88ae1efc2ac855d0aae361c2ad8cc7137e26f46f9854d021e0df4665864d0c5e15642ae87bf08ae156c3c88cc69997361c2ae855908c616d46b693c3199a185c6b784b91a85043e2ad85590aba331c0bb8df31b0e155c31884a922261934892810f0b1e332c353837706f6479c1cc80db27c5153634f94130c8615346bec4170cba1bfa6b6cd870aba156423185b52786333430b8d431a0e34cc94581a71ade12d46be4ccb8aba15646418c5518e20b8c16a8d208f7f35d422b855b0aba118c665445788ae1efc697855b0ab20344541847520fa3362697c4630a0215fa62dd4311a7d23c637984db2891115e3df85571b0e115c9fe81cd0392118c2078a5108b2) (q (ReplayFast.packedGroup 6 0xde402d89e51dde4b3c1f292a30b32172415c81c9019e250c007815721ee27940c7848b0956150c6ac418fa25e29ac9ae85788053016c8f9818f00f6146456993731d62010401e8ded00523a7c151829d0eba0e4c94285970ba23b1498582cf08764fca2f7c4fd189917461378041008600f46f68e9f25f20a746d492850ba2165c76285ef261601fc9e187f68a33348c0c7851925fa2b4c5bd4519831e14643b587cb1d61245e31a84aa8c0f4dec1b790de8b5b0e648ab451980b6063c03d8041007a14642b8c39f054514668f9818f18ea360c02d807b001e00341bc85710b5a2ef41c989170c0e07545bc8b25169e2d0c59c871f07560b1c062816905aa0cec8c78b7d211635649dc92570a322daa5ded1e121aa2a5e9cc8b748c0f063c2b885ad00b601ec007800d06f22a5c5a48b170e3e440c163918f0c0e35649dc9257259e14661f28db10f8217240c185190dfd2a5e0c785710b5a47cc63a805b00f600f402082a306fa2ef427f8b3316260b1c54b8b3498eb04dc1a48bff8e960cca5dec18f0ae216b459e8b1522060b1c3038a97a77236222d6cd831426283450090d522060e4c1a48a051996280a2b8c18f1b0601a41e98a970b5a11c42318a0f277215c254bc05b031e01ec6c18043007a0de403483d315a611cc54b8db115f7113496e4ad3a7721f2a54bc1d909fa105c8b48b7d166a1f9c3e68ad3154648ec2f48b6f03022d2a48bca9522c22a5a2d6ca13140227bc2f485ad140a283c1c991e08ebb010415183931b511d2e2e4866b24f5120677182271e21063e8f9837900b60f148e1874b031e2bec63a8bbd1916034403a84811b06245c6138bf50eba301c6658d1917fd322e2408b8f0596308a63ac18f057a0b1457d874b01a2470c03a91f306f2016c1e28481177a2f7c4ec8d830eba338c6308c8b199631d468cc13706924c4c1994bbd831e2bec8f98bbd09fa436c62cceef178b055c5f54bbd9a321d2a59bc3492269077632a81dc95f7063c3a591c31a462bec61482bd1a322f9257dc74b1a46063c16582c51a322e4a240c71f231e12023aec393076a3cf43ae4ad38f82074c9b68b668f2b42340d6418f8e9611f40c745ad83ae105e386909884032a645538ccb152d063e3a580d1238601d469191f306f2016c1e280f70f2a0f9c2ce85c5082e41c49c980d101ee02e4099859d0b1a034407b809700ea2cdc10081d30b5a05e40888425245637245b2818f0e262b4c0ab83a5075d2b4e7918e8f1619063e6e4918f076e0ed4791833706fa063c5bd47958e96034407b8097238601d469191f300b60f143ca86ed0df219ac33184d70afe4e4c3e0918b166e0edc1da833702a2318c1be819f0ed22bec0c78b2316f60b04587418f95a62a8c5ba8b3f16962cd45af81d7031d2bee0bc8397004e19249d588ac95a73c8c97d84fd163d1e5609c874b01a203dc8e1807523e60de402d83c515a61e542c785950f8238dc0138179251202e4978920d15f52b4e06887c1027203dc71b8bb9012e01d49ab8d29128a009c901817921ee13a40ab918f075e1c04377837d20e24a145698b4795462dd49078b6e95a711c497d8b1e8f2b04e43a580d101ee01d41bc805b078a38dc3ca9203004e4bcc4554795a2ca43dc0a9815707a23b248078e671ede3edc17d93c08e9747cc69191c3259e016c1f2858d0b2e17243a580ef01d6032c1e2830100ea48d45a381c90b3204e41bc916517722b4c3ca8bbd02a6055c2689201075e045c171839306ce37749788afa977b2ee409c807521ee2f1408a864b1eaa446480c479588e21e525dcc50121912b4e5ba8b55163e119c16092f1161609b46c1839316f22ccc56992c9071e3e4a5a3d1651dde055c62c474b80b60f942e492a3259e0c048e18d2323e60de41e2874b277e2d1c2c6813900ea45943e08d291dde058c4a290a302ae43dc5f5848d2406009c71b817d01ee118c5dc8bbd0e261bfc3478ddd09fa2f6c5f28dcd15712ef66ee84fd00d62ef45f485e915712ee609c807502ae43dc90180271c6e360c14c83ad21412d1e2c6813900ea2d1c8b284631dde03dc0ab8e37242243da5a3c58d00ea1f048519165225e3bbc0788ded168e360c6ee8e8917bd2d1e1a4815721ee429c85086eb075a0a6478e837517422f845f18bb919962eba3a5c05b07ca17242cc858d259e04e49518301238601d4691837907a60f143e08d29128a4efc9e784e902a613441e8918f0e021c4c3228555168e1d2c5b68b7927962d723a5c74b27092d1e7468b46a70b15ac3f187b31d1a4e129e7c1391a52166487b920309554efe38f90d50a0215ec85086c10dfd428609c80750dfe1f0469490df277e428262cd0f7093e31629c2cb51230a2c6a9b6c12d26d9426627e909899bf14f40eb8cdea3cf11f496745e38bc60db41364eef9dde4e148f353c38f3a10ec1b04ded9bda089c6f353bf8f821bfc0be90dea77318049dc5399941a0b1c58f5393807a007400f8416841738dc105463b8222009a1d8c713063e18ec1d853918c6219329c0cb2d059e291a992c2f71f3d28ce2aa8438893b127451953138dda0eda193c327262518fe375863e8a27144c2aa4ba98e0e14f45d4531f944e4c7c5ef46078692181a946c58f2519181e6c1932484c7098c303917ca3f32d5c2368b749d9f152483b441780b60f14013841723f1) (ReplayFast.packedGroup 6 0x38946888bbd0b4a006c01085a10b3643443e386030e3a41741db826b0d5241e419182b7044207240e882b08f8f34442c990d11c4a45345de85a5004a0f0c1e3864d19e20e5417387c7034610da678cb4307860f1c86a8cf09c4b34449f085a50b26434490f864515ba2ef4012835124920ebc1ca81a321e20ba43e3c3c30792239c7128fcb0f8e23fc29988ee8f8f0b343e389409a230e7c8e680bf244e1bbc1cf83af0036166c82682b906920882678c48b085d31be2d285931b06191a3d0c7a11686476424593d88f434f8401080130182404c3d091970b4a009400d85a107860f1486a8295052e0e8403d8fd703061aa47fb88cf201a23023d0d16d232e025c3d08ea118de33c46c1898699e343d43f290b72056486c6888faa98df1e8456e81d502d23cf46788381209e14c468891810e7a42dc3c287e518de0f6c4b2870b0c06478c4b3504f878e0f246c189d718a21bac2904cf199e214c44a68fb3126d33c6678902b86fa4732678c16903aa33c485b87e507b61c046284ea195ba07548cb809712fa25846c189df1d423d2439e878523ba0b5449c47a187860f1c3d0502388da11dc4cd50138042004c9f080c12026465c56e8881110a408c69188a0a047360c4528ccb10f9404e5a193e107860f1c21791d92025406644092071121404e43a80210026030400d848b21aa440c14b834900f616a40c5500d8a6e20027fbc01b0b36004c2b091030e3e01ec0c5822106460ac27ebc3c7079227ec29081c90dea0ada5d4c38917513f064548fbb859e23da158c32505613ece1e383c925753eae4bd816313f53cf689890f49e3b1c4c6284ecb8e260e5c1da4ea1a32e3a82762cec50a6e14f44e64ec5912e14bc44a4ea195ba3a8443e88851102332c90f88a09d4314f44be89611272332c90f89dc9d3f3a7c29f853d13593a7e4468539112d3a2624584329c1304e42704e0187860f147048e009cf3120c9ec4e5b823a395a6f6cf971f4212d47c34dcd8b4a00942c983c300260f24095864b1d1936c61c481690d2e1c1429f84548a8f151c5de4da98712493a68cc3c707921a7ca1f4bd98a962ef25a1c60d078a0f1c06d84608783501c5a183c117b2346481e8d898b4a164c3264d5f879240ac25c8e789a7b0f2427b84fb09da27748c989be9a331c3c36786f50c39338e1e183c920463f0425c8e70991702fc9f04bd9977a2f644e6853321a2277a5eccbbd0a7214b486889d68783501c5a183c70792225c1e085390a5a229495d88948783501c44b8b4317b220dc23981d909ee0f141e383c90ada1f8c1e090131abe3fdc8068fd719162224648c60108b10f065a18c91280e225c5ec883703b213dc239856d0fd21cd40128013078a0f241e08fdf097204ac72d43c188f62224063889708e607641e183c707de0f040744c91a80e225c5a18bd9106e076427b84730ada1f8c1e183c5078e0f247e08fbb1f563ecc69e8c8b08f62222645c8970ab20f141e383c907aa10fc44892070a06220445093590e16195437987f10a42143444a4c758de64d625ecc3c3078e121c2174bbd82ee27ea5a1ca6511192b4e1e283c70be617d4230898a94cb4f848f080b710b202fc473c9b1059a239a3a5c3c5078e0314063874a93c3036c36947a3a09e0ed23d0c463085d1d764ac920713491d2e4c586d31221186e66a8eb3022241da28dc58d0b322f621a7c34f23e10ec682f89e486f31c74193c349076d050e0a18b7709f62d720a1c4fd09ee2d82014c02923b2050a16bd1f513ca4b3a0c7c61719c1050e01483b1031e0de402d83d3028627942e892cf07ca4a8c0e481cd019e16642e482b51286003c01e803f00860b5c12c82e7064d105e34f84aa864f16642c680691a46360c32383270e3e29ac9d58416864f16646c182590b2e186c8c786a909c6145428d843685af0de402d80290ba2033c0e48943007e00f400789e525460ad41f285c90b32034c1d88d2318ea0b9416b861b15120ed216bc5990b1a1c7c389848b14d6191c7498f5515f9050e014837900b61eaca06905f03c21d2c0a1807b001a003c3ae82d706920c9c8a342d7a81a103c222874b23ea0b5c3d08349228d1e8618f83af0f820e7c0c1475d80520ec40c7814300b601ec01f800f23ea417c3a5940d0f5601a41e9845d03ea118c6918349075e1f048a3836919aa18ec20bc417166518ee73f8ee305f63dfa20bca01166a01ac0ec8416828747d482f874b005250340f08ecb0f5607941bc805b078a050a317ce450a3338cc1798ea08287050c28c807521121f040ab808f0c76451a2e8c9e525460ae21d8c0412792033c86d91650b1a4c2c0f0829320c50d7e37f851b122d063e014818f281a078412891f520be050c3a587ab03ca0de402d83d3078a17440a9815709a2451c0e9832702c60444047802723d2010c16985010a06055c2748069231e0ebc1d8870106fa18bc3ae87a306be1e849db435f93c20d7c3c587eb244527860ec8c9108e642623d1ca8714c22a3c1af86970a7227823aec2d305960b3c3ae8a250f431b64746475d86fa11c48bf87a10f461e143f4835f267e14e4532462f8c5e0b3c53a8a5d22fe47fc1af462f8c5e32f453b8cc303b242622e8c18f23ea417c0a1874b005250340f08ecb0f560de402d83c509c6146403d803f1991146603a81d32406023c9f6418f8052)))) (q (q (ReplayFast.packedGroup 6 0xb344f588c913b627444d8838d243e076434a930713cd06962a8801b060e166c11282210b26004c10185a5004a0b9416581a503da3eec1cf9335244e1c640c5815121a2191c72241a5860e08942c980130406169401282e5102a06940d485530c9a1464757481596860f0c1e38e8883730b2c8ec889b03720b3c43a472782a24eaa0dcc3510596476444d8b43111211bc43e852b0b2600842d08013037222947658ce904d6419c43b80c11bb906e6881889707920edc90f83af0dda22841be833b037213a427990f711210b260c981d1059614ac2c980210b42004c1648727102a20ec0d48395073e09ac8338ddd104d0c9619282209077164c009883b20ce209c1a485a50b2625ac492838d0a9a0d4432388b303da3aba41dc5a5004a465c1da82e710761c648798605117621241a4896491770d244b04849a19a1f943ff834912d625444b386970706442a41dc77f1249209e1a488da902b4cd42c9801320ce169401280210b420ebc0d4839504d60b9c6ee877f11b51c9e2d2802511020d249248727232e1e2e173877e8e4f226c166887685931c4c86883271101064e0e8883b0326465c1658b430592031c4d0896f1a461c9c4968ccb13390b260c99197059614ac164872783aa16940128d2305ce1c9c3bf896712d624944a887030d2e0e2472d89588eff0d2409b931306611c9e01283c70792058c0b5816912f625442948349026e29ba164cb430e4e465c1e383c907520b240b1816b02d225ec4c3896f0a52348c34786eb1252260c1c787030caa442c40d87f10bea45644c04727878a0f242ac855d0abe265c4c785011c110b26183919703aa2d0c00d859b05921fbc40a8d230e4e04b4098877f0f16212411088c48f17348c45d83890f1613fc4968ceb12711e2e4ee8ceb13391dfe1e283c9130e24a44c189770676195498184e909c11c9e1d48727038a1cf43bf878b104e261c494838f21ba25ca413c827129a27b419d936e904f209c34b838923ba0b54885806a85930ea48cb81d516861d143a3812d02620b2400d83070b3608842c980130406006c03d818b117a22dc8c888ae918b006c2c98013119e080c03d818a9177348c098812d21aa0df4426893512ee13fc4e2484d878a0f2428084e08593212416483c5079245b4628883f137d21261e283c913921e1e41f8c5085930f141e491b918a2408c37684e7126a17a44bb4193859607545a185a50b2616842cd83c50792064c47188ff0abe031c1648add11b60ea48b688f308da43d43f187870e4e04b40988c5111d620fe37684e68f0f0f1c1e4816b02d223bc8db88de85930b2c0c988ff030a008400980c10a560b2416588a9059e039c47b859b0b42164c2d2940911e6006c1e383c906f2088483c91b711ae48ec47742c9915245345a188e3018e23fc0ea85a50b2616842cd82cf11ee5024479846d0e0e37bc11782351bb60de42d4419385962d0c0c994090f0e20fc16488c4907f026c0c28021002603040ea852b107e031c2368849229a026c1e183c51bbe0a0470048499bde0b2438388ce907f0b2445d4787a372064e16581850042004c060852b168620fc166809b030a0f1c1e4899b13d621241c8819313a246dc3c3898113b61a5c66f827519c1064e0ea816b032642dc3f28cf522da276a41fc83f059521261e183c708c610ca41fc2cd0592232241dc18503a200840098d83018220ec78e914d00421684765826b1bb920ee1658f610e2631447e048378e260eda3c4c961240e26fa1edc3a121a90b2e165886528120f6c3c48551106d1e2641f90d50b2600842d08013030a03043c48871072e09ac8338ddc8f13004c0c2883f10d2169401285930d5617b442c88490256193408e8e808f0f1c7c6a443db8596219486a837d22060cdc38f9227232e0e8441b8851109221c442c878906922132165c2cb23b221a2165c2cb1a4621b2165c70d0a561e1c41b81d71686215423583db0fd617d42af83c507922e1442883a7059620fc41d87f50caa194c688c84d240e217241dc6971b0621c2165cb8510a20e9c386852b0f0e20dc0eb8b4310aa11ac1ed87e50ffe1fac2fa855f059620ec56e884d1afa195443887f50a921a644304b858f0e20dc8cb883f07920f1c8db886102d621241c5934710b11e1e5a188550abe14ac1e383c90f0e21341d48b8510da1c2c32a8d1110d217d42358ea10fc61fc434792b110c21a542a988709d431c2c27e856a9a231c74868905d076a3a844384b85a43e164c00982030e3200842d0922720ba0ed441f826b035237723c3c787216221b23c3c849078a0f24903885d0ca613cc3858add10762d0c42a833f06f221a423592c10ad507460e88d1106f221345c28d2310da1954688940910ca1c2c5a188550abe169401283c5078e43447d9883710c214c48f0837d26820e5c424885105aa1e1c7a5843f1ea12e16688871d076a21c4691886d1a225024432871d0b4a00942c98013078e0f241be8ea1236e465c82e88611d8a20dc42482e50c8e419c0eb8b851dbe0bd47ae4ea186fa213442884ff109138961e183c92062409425a8fc29a232d0c42c886910aa119c1e183c5079233c41ea885d245a122c8078fb7096a406a678c3c3078a0f247f68fad096a3f823d0c07b227107460e887a08f8f1f1c4ee870d13cd1f1e384870b13b50ac61d1911483a3) (ReplayFast.packedGroup 6 0x40e2029c5d303b601fc01a83b9078a0f2404e93f30e561cc43ce879b20da4bd48128fe71e0e124424983d700a50d8646281a886af05d41b941db8352164c00982030352236c1218e150cde3e6c0d4859321e106a62578aed0352076c80a842b1c29076e1e281da83533b5c1e3900115da16cc5e283eb006a06a425788db0036004c03f8357044a01ec06f809d0e621e6c3fe92f506c205446928f6d01de26f21b0caed170a1aac972903686af01fc57685b3006a236c2d2801b0b26004c45d87570e5e1e6404e92f501be01ec1b0815106ae192c44b436183523dd21a2d01503b70fac7f341a9866e19bc0ed81a91dae16140ed8aed095e00ec11981f30eae1e641a286ab080a3e74364903a868b161457683cf0bb212ba0edcaed095e0f1c7618f8d0b6600ec11981f30eae1e641e78a6f125106a619b866f068a06a41ec8ed715da00d41dc81db0b6608cc0f9874f0eae1e743a6872f0f320d821eccaed095e110c2d9803b07b1110e1e28ebd1bca0fac2158ec687b31aac57684af07b24b9484b840487b30f147f483eb07b1101657692e5079e1ff42c18759046607ca1ecd0170856385a0d4c3451afa0cdc3378aed095e0ee476b81db0b6600ec11981f30e9e1d5c3ce874d0e5e1e641b08f9b0b4a164c1e281a907d619347f541a988860f5c2df83d90b820f241e784050a12156c2eb81a9085615548058d5d278a11fc28681cf1389175e2d28593079219346384443878a38142158fd486c32bb4257852b078a0f2403f80a1013a102c1b081d508d203840b583d70bf2110c7ee87b5252e37c22c1ca9d1d550d162e98ed915da0cdc33785d30bae160c01d823303e61d5c3a987990ff20d1417d8aed095e0f3c35b85d98b4a164c5c2864d14de3e7a2ebc3c9204d0d16414800715da08cc01d858303e61d543c1874f0f3a175c2ec85d3095e14ac6a78493080e157c1a2482995da00ec2c1823303e61d3c3de84af0a56174c2ec85d70eaa1e0c24d83448d6f154c55743459a9235f419b866f0036166c0c983450682195418383b71052088c38987ff0d6e091c4674d7d866e1c041db449b8aba156c24d4d4987520d02337c37d075d0d0e337834295db0f0c7e1497b82a20eba257c3c3078e0f2481884af1f623ee42858e25192112be81883c9095e12d481244af8026006c46d84af00f6089476b88bd8b662bb2257d03111b60f0c1e283c70792037c45e8eb51d863af425783eb1d8e03c46f2803500fe0274398879b12f64bd2675c72b0f3a4a4a648c3c7079226a47d98bbd0a4226dc375857b1d3d22f645e8e251eea0f0c7e185b300760f3c11991ba978b0f147f348bda06216942c983c3078a0f1c1e488bd1f523f747e984b513523fac68c864c917b0f141e488db029613847128079117a26941ea898b1686452c5e24b858b4a164c326889695e30bf473b4aaf804a004c1e386ab025639849728e74953b00941e18013079212bc715812b034e3b52537c02500264b824bdc5af1db124a61e383c91ffa12e473048ff858e064c46948eb805a16c484f81f291c71c1c55748db87860f1488248d78d921932462c5930026080a45dc5b303e522de2fb85f5133a2d0c48f48a9873e153244bc3c307923f1c43bce77097240a2424c96b240e27223d9c4650ada1f8c3d987e70f9a064c1e283c90e263464424891513a617ec0e189bb240e257c0ee8c5111812126389856900360f0c00983c502d621243e5848b2272314403d484da31e44e2424c71308ca064c6c188751092246c469891f0bea4bfc143828527512126232856d0fc61ecc8c283d51092213243ac713153921361e283c913ce270c903896503ba3144464484985820edc92588fb066e468c46d483b8786154c05b8438904f13a4737481588f61bf2263c4c70a1d1bf61e283c7192111fe09c884c859711f479942c989064f120d2c3c5078e180423f84588327064c0d282c905950a6605c82988b5322144528ccb11010b2e2d280250596465c17380cf0036164c010859b00260f1c1e48d230efe191c2d4820304424c5415c82510dde1bf437a83b5076e0df414a90a5029605440e981830a4214ac9d5806b10fa2534a0089288b53033c62891cd23521bbc14a917c8597164c0099067059614661a88079049d0b2e16d917d019e0ae4165801b0b360884191c3490efe0d9c1d742db9a461daa165c0210b420e94135932907690b260d281931a32433c1cb80210b42360c135917d0dfa033c8e08713076e00942cd818303a6314419141d18a8a3eca0d2c1a5032506e61e183c7016e154c21b41a5819e169401280210b42069490e81b905ca16a43d1921f03a106e60d280210b422b7485881b9072a0746135876b22f906e60678021034a487400d85a10b360ed41d786ef255a45f43d1826a834b166c99a8349019e489c78093350dde1bec15c419383a20b2c0c982c923b206e40d2894105b60b3c45742db859606944a0852b21a2487c4a6806b0caa0b6c16688d685b71c145a1892d0bea157c8cb90f3125224e492a87e321990696165852b078e0f240d285510a32465c1cf933521a2489c19b86eb0dde1c6495882db239a233a16dc2db1996473445b42db93ce27744c18af1219a0e0c16d4519834a1694183802505ca146445490d1243e23fc47d8ccb11be1e8e1ca87a28a33154c2a882cb0a96)) (q (ReplayFast.packedGroup 6 0x10362068bd9114110364d981a513ba34644f683c9078e46dc4c18697074e03a44f388b70f8e15641a783c503ae44a41c487e317f21fc42f6865103a34d6402940e9834a27744d9834f078e0f2407491b71a32260c4f6870703a2152c4509131225107460d289dd01d234644f689b30a7216942c9864507920f1c1a783c50a4231d481a40e983a206944ee89b313a614b440a899d069e0f0c1e3842f086e118c243809710da031c0ec856d0fd21cd4074806f2372232a0e8c9d30b4a164c0e885530c9622840b581a513ba075c4d9852d102a26741a784cb112e01ac08e850f0e7a42dc3e887e5225215b436a840d087a1312287c70f078a0f240c8837d18ea1b32265c025002604aa0e8c1a513ba26cc4e9852d102a26741a785a50b2619144f685550d2a196443681d119ea27143f387e3091e1f343e8850f037a0f54265465987860f1c05b915283a30f141e4920712ce1a540d289dd136614b440a899d069e21b40ec846d19ea1f9c3f187c50fa2074428781630cb2461c808837d085606aa32cc9b3069e046426141d1902a26740d289dd19ea1f8c1d486950e0e07440d391e083a320544ce81a513ba15644d9834f07860f141e383c9112e074425c8fb51f5e10fc3f8865126b107464d9834f112e20544ce81a513ba15641e283c7079213149ac86510fe210fc73141a583a239e42a7854313a611fc0d289c4898b0f1472f41a583a226cc2d285930c8a06944ce83c50792123c1ea8fe283a32e142a784c513da074447d83910cb107460e890c9178a440c05c917a8cb3064c48f83ab170a153c4f6854313a61a542ad88bf098a14ac4f388b713660f1447d85ed0cb2209440d87a50fe2195c328934f13892f165c284c510da07549fb8b85098a150c4e9816b0a9e27b434a88bf1366396c0354b85a7b207464d985a50b26074432289ed170a274c2a388a10a7e150c81e41d183a2274c5c2c479133a26cc1a783c5079211fc4e283d5091e3f742ba8fdf0a6a05cc4504aed867a4722557c0f120ad2a768d8845894df0d3c04d838b057e064c5348914931f1194238899a92ef0cdc1db49558e16420a337c3c50792194c3374357872a0d5a37ec6fd08e227aa494c34911ad244e231890787860f1492f48d78b4a009446b48ff878e0f243f892550d2a142a47cc193123d235e3bf9175075d0dce1e283c90ca619541b948d3878e0f243f892550d2a242c8db89148f6b16942c985a10b3623e43da88f68dfb118c23286fd134112261a782c509122592462c7890b820d3c25781ce8f130f141e486530caa1e2245fc7050e06279a459c55d0ab626ea424c48527b10b2e1e283c7059520a61c491428ff70f141e48955240e263a3e9c3c5079234423dac8d3075617dc3fa86530caa2f4a35bc70b069e0f141e4867519ae19be32a88488bf30f141e48907240e244a2ecc3c5079222fc90388b28baf0f141e486530caa4062221c34f00a606a474743cf9376481c4af434f89d2110c2eb84e9069e4d9491989ad09da0f3a2ebc4f1079d16167b484b11ee513ae0e3815c869f348c1a7449188b229aa1a7c34f0ad213a42218e90880b0fb47c543d98b26004c38f83b306a2080a1a7c5d7069e13ac1ec84f50b090d3e1ec834f0b4a00942c9801325c6153c24882e504060d3420244eb89da0f66274844309d50d3e1a783d90baf34f44d645c1875616fe0c9891887b313c41ec450b939a46dc4be44c785460a741c9826c895f17d42fb8997168624621a7c3d9069e153c169849189da13d429589b3136e15442a19125278a131c2578959090a120c23c816b0d2a0ea409888591362262c0ea8705018e17d424843d987b20f3e1e789bf09d7269427d89c5278a120c4d284fb138a4f144e1848510ba124e1638492879f13dc4d2434f87b20d3c1e78891134a154469e43cf869e0f3c285854d0b7e13ac27789dc8b7f15344d984f31359142e2a884c789da2232262c551114112be27689a8869f0d3c1ec935e8927064c489434f87b20f3c2638493079e12bc1a744b396862442257c1850b4a009400990d9096604ac257834905c912be25782fd0a1512ce2a6806a869f124c1e78185098a12cc01280131366153c6c4893102560d3a259c02500260f2425984b1025639322c2c54d136512ce1e183c9096612fc7c244c587860f141e48f85098a3e0a249c3d9079e124a263c54d1389124e2a68e908923156c0e287490fea1f4c26343d989d2110a1ebc5f713350f3e2748443079e1694012859314de26949af89b307b219341eb8492869f13a42d28025078a0d3c172849107da48a21ecc3cf134a153c1ec458392ee46dc4dd450d86aa191a285c3c507923a742628e98895f0f141e48e41098a38f2249c491078a0fb47a7449187860f141e48f45098a3d0a221c3c507923822202c4e923e10f6627889ac87af0b94274834e879f00941e1801307920f3c9708826879f16942c988d68397072c37f43b9851a3aaa1b9c925240e24d21b0c8db02a20f0c1e4836119c612dc2608fb886c30f0c1e383c91ca639847358e710a1612d464841db8b6641ba0d4c05304de164c0099066813b064c488405387863f0c1e3900100a616bc81b405383b601fc0d488db206e0d84121823f00a619bc04e87f70ff61e743cc906d25ea40e41e383c91f364b6436485d8813b1cdc47f8d2318de) (q (ReplayFast.packedGroup 6 0x26a44d2816f095e262c21e87f5099f17ec04e443d8fd61f3c3d2856f0ad614440db843d099d12be1a78b4305962054488885913624f542fb90fe82cf0f141e49207116603a427f87030d2e16942c9812d0c8a0e9c1e38167137e1e244e686b9091e1e947ff8fe30fea10fc2578997102a276a0b3c4ff01d20f141e49207060e1c0c34b850f137605bc2ab83870d6a206c0c9878502ce17e22abc34f0a0e014a287c8b309fe03a440f850f070624da287c81f0ca61c0c34b93070d6a076440d88610326495416589150bf6264a27fc12d099622945ec812d0996229427f817313bd13fe09689d70ab6132c45284ff01d219bc4db83a70e1614b428787e30fe2064c2ab89228a1f1c2c1a786fd0ad513fe1e383c90d1e1a6495889d68997132c09680e90a1e277c0eb834f0e160e9c4db84ff0ade1f9485b91911299176690385068aaf17ec2fb89a1102a27aa287c0e9074e04b426589b709fe05a42ab850f0e1227ac73c854313ae17641a7862d02620de44b54557878e0f2434786990cf6275a287c0e9074e04b426589b709fe19bc1e283c70792143c4d08b43102a11e46ba892313d6510445989d70bee155c4e4450f81d20e9c09684cb136e13fc337850f13d639e42a189d70cb2502449146598abe0e9c2fd87f50f4a1962287c55f01d20e9c09684cb136e13fc33785f50fea1e9428788711092150c4eb86598fc2176623f89c88a1f157c074812d099619bc1d385f50fea1eec063847f20fe272227fc66f069e0f141e383c90a5614d429d89d713be27ec2908d75109239e40e386f30d1e268443889eb09ce157c2fa846f0e1227249ed87f4899706141d380e9078a0f1c1e486970e06132c2958e9f0a6e14fc4248e791352131442c89b113f614846ba81c703921bcc4c5874b15a6139c2af87f516322692265c38901d20d642d2802509960b9c49884ff0efe2562091d1f70245132e2d28593025a191434b80e90e060e24a0086b5104220341a786d7030a0d6400d83c30b360f242658f89074a064c28788d72206088c60f89188a1f064c1a788970b260f0c00983c9066e055c1a88675240a364c101914b0caa4e3c2ec44cb830a132a096cd19025910364818925041222ba096c12d0a1e3694241840d10b2360c47345579d6e1f82206c12d081a155c2a785350b4a164c325903c8aaf155c096854f0cb205cc446889107aa33c232cc47f0259155e287812d0aae11e40b988888aaf1034096834f07860f141e383c90aae262c29a854f10024b647e481531abd155e28784790259143e1b0812c898b03a41e283c90a1d10360968361135204b42a78479132633c41ea847f13750d861e183c70a9e10ba096c0e9069e04b43878361139a103402983c507921312259c3c3078e02e48a9440d8e160d3c1e183c7081a21842439153037210bc04b88950a5605a41c28556881b064c15f891486c304b41ac8025003600842d08815081a26b42598487032609b406e83610886060c3e08506898b48f49ac44b3878e0f0c217855308660084009836301821dac43a440d902a1034259888d0a62262c1ac848983ae0d3c01085a1078a0f240c987b304da1be49ac8442881b0d642d28593004216841e183c5078e0f24296840d0aa610dc05f826b09124d643258f9889130d3c02981a91e523b5413c903286c3154c1a783c5079237cc15886f326b20d82206c52d01d21c2c40a86990ab60e9c1a7840d0bae22240c9887b0bf61fc43f184650ad510360c9852d03ae0d3c07489550fca42dc8c8881f102a240c074870b074e0d3c20687fb0bf60dcc5c8440d869e1c2c1d38655172217ec496412d81d20d3c1e283c90f8e04b44d889db13a2207c29689c3240e1034262856b0fce20340c9891b0e2617ec4cd82cb10d2122446483510efa0ac447b894114de226a262c3c5078e0f242319441131d10361e283c9103e270c90389650caa1a642ac852d074e0d3c5c887f111361f8c2b5880708c6076441d8868825b1f1c09689a9139a0d3c868889503ae14ec89487e5216e464449b412d8d3204b42ad87c7118a03a21e7c48f277904b63e3812d079e0b2c20685f50bee064c486440d8f8e03a41e283c9081a1314287c6530caa1d72262c3a7069e2e4444684b38aa60e8c532440d8f8e04b41e7840d08d61a642ad83a701d20d3c296856b0fc61f943f890b70ca212cc41d85d703ae46441b944b3869e0f141e493590927236c02981a9155d103616586990ab60e9c074834f1316207c29687fb0caa1fc45c887e3111215ac231883a879f1a642ad83a701d20f141e383c910b2207c296885d0fa619541e787f10fc63a84231846b288221521e7c5f50bee21545a18840825b05bc34c855b074e03a41a781d908ee4f543f1812d0ca634141e7412d869e4f543f1855b01d20f141e4812d134a481c4ac8655079f1fc42fa85f70966262a096c55b0a5a124c1a793d50fde1f8c0ec83c507920f3c26287f10ca2139c0968747018a031c20644c58bea17dc206c7fb168617e21e7c65503b220720e8c5f50bf6246a0d2c3c50792194c32a83ce81d3064c48f81a513ba156426287e301d21f1c4f388b70a1e10343f88651069e0f141e482c103a1103620689d30d32260c34a8ecb13d9143e1d588f8898b06944ee89b3081a274c29680e90f8e279c1a793d50ad621b423582cb1339) (ReplayFast.packedGroup 6 0xd3c1e183c50792009489c901500a74d64376918e804b009407483c50792014c9ac86ed013a1a842d285930c960e5c3664053869e124a010c0e9004216841e283c9090e12cc02986f90c064d64134844280a750bc04e402585960274074812d12e625f4442896f0a76122200dc01303720272009c0e9069e0f141e480130036014c2839207013a04b42a98c8b06b6237a00dc26f030a02741e183c70aa610bc00d83a30781006e074809d004216842458b4303a21332009c0e9069e0084009801b0a0e014c0d4826f0182415a00dc0e9013a16942c980210b420f141e383c9240e04e427386ed0df21bcc0c9801b09162d0c23084cd03920094134839b034900962d280250d15006e0e1801b0786004c1e287a083870f141e481390f0d069632586cc83270f141e48139247e139a074c09d06c202740968da5090605cc6e6897310b246ac473409d825a0f141e383c9013a070c0748987236e275c0c989c9091e0f547f0419381d210f423f89de81d3027409680e9034a14fc1b9819301d2069404e853f02e622520d2c19301d210c42d285930c8a103423f839c83270d3c2d285930c8a10c404e80e90a66064c81040e9832602740748703087a070c2af85a50b26191409683c5078e0f244be85c10f1246dc4e686b11fea206c47f843f2011064e21e809d025a0f1c1e481930a66142c0c9852b013a14cc356853f01d21c0c0e1855f0b4a164c322812d069e39e41b981a513a217d46c281ce86e70f1c1e491b70a8e22120c9c1930b4a164c322843107b2103423f839d0d2a0dca1cec1c3025a0f541e383c90b050dce1ec834f0b4a164c322843101d212bc1ce81c3081a10fc381855f0d6a206c1b987f0895f35dc6bf85751ac90dce04e84310b4a164c32280e9069e00941e18013079205cc1b9812b0bae225c7e5811d0aea39a2206c34f078a3fac7f785751fb50f660748703087a070c2af812d078e0f244be85c10f1246dc4e686950d6a206c47f85fb0b7d064e2d285930c8a13141ec837d087a0f2407487890b821c0c0e1855f069e0f140c989190bf623fc4049303066e0ecc376935887b316942c98645013a1314257837d004a006c1e1859b0792064c11190d907b20d440aa82e51dee18bc20644af895e0df463544af878a0f242ec443d895e0d3c0748431013a10f429c83d70fce2034385867106e603a2257c34f01d210c404e843d0a720f5c3f3880d025a169401283c7079212bc17284cb12a246dc4af923b0f462202265c65506764c0a257c5a5004a0f1c1e484af236e1e2a257c34f01d210c404e843d0a720f5c0c987e50ffe1f9c40687eb0fc61c2c0e1855f095e1b7436f86e30d2a234c2659303067e2302265c3492372235c4e882c111dd12be1a486b506fa0e341d9871d12521ed221ec569013a10c42d285930c8a04b4074834f078a0f1c1e48987236e275c29683d70fce203435b894d06760cfc4b588cf240e47344e48395091e155481641c3838610f45a184af12320b2c40a8865058e276a257c43d0386027421885a50b261914074834f0e16133c29c84cb07ae1f9c3f2880d0ffe1aec1be84af2071133e5a189230596205443882c713d5132e074870b087a2d0c04e8431069e0f1c1e4853907ae1f9c40684cb0596205426691b7034a19c2266c12d1302242c163885089970d3c0748431013a14e41eb87e50ffe1f9c406870b038616942c986450d2a1ad41be84af098b0d3c02981a905163b6a257c0e9069e0f141e493590ca21bb49818337076510f60e1809d086204b4074834f078e0f244d0896f132e46dc29c83d713261f9c3f187cd101a1f4421e87fb0ca6123c0dec4cd037a45ca21ec703069e195433841c3838616942c98645120d070e2d285930c8a04b41a783c7079211e44b791b72072264c2ba902e813b02744c58b43059620544888859058e26c204ec431136e10f4267809d07920f1c0968973236e26a434a855b01d21c0c262834f0fea1f3c3dd81c308fe269221ec09d136e0f241e3812d12e646dc4d486950ab603a438184c508620d3c4d6852f07ae1f8c26787f0813b0eac04e44318b4a164c322891287af1c2c2b5439d869e0f1c7fd90050aea400a1adc5a5004a0b941ce41d184d2443a0b3c5a50b2616842cd8d8311e60b042df412d825a05cc0b3412d81d2132c2d2812d06b200940e84167899604b41ac80e90b4a00940b381d185ce21f43bf85a882cf13fc0e88bbd02ce26b44e68533095d059e0e88bbd09fe03a41ad89a90a5e059c4ac8ccb12610d6e5de80e909fe1c0c34b85a50b2604b43228359069e009401085a107860f1c1e485391f96059c0c982e904da3d74797835b1f461ad40d1882508621fac9f841d18a56152c21e80e909fe0f141e484af03a219446fa41d183a215643818697074e0d3c0e741d1832614ac3818697069e0f141e383c90be6143c0e8944108c2118c0e6856b09ce1f9c3f286ed101a1ffc98186b5066e0df41d941d183a20f5c486450f8a561a5c287837d23c1143e38e8703069e1ad4410880d12ee4c0a257c4ff01d2059c4b08ccb127110f60b384ff01d20d3c21e84af137e1e244e68961079f0f3c31386b8895f13fc0748167087a143c4ad8ccb126910f645980e909fe1c0c34b83a7069e10f20b3c0e909fe1c0c34b83a7069e0f141e492071166059c21ec4c5135a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c822d5c013262116a60098c348b4b004c69445a380264b4a2d0c01323d1166e00992308b27004c3274583802648d22bfc013238d15be00991068aaf004c63345478026469229ac013102d14b600991368a4b004c884451180261972287c0130d3904ee009813a8a1b004c830413f802604fa013c013004d142e00985aa89ff4e8c9c144cf9a46191a266c1d711c503a60eb80e88997195457642d586fa18ba114c2d50451032627880c886e705e41b944c9807622ea262c5b31dc512ce1a493de895f04d4a0e4493847e5052244c17b2201064e0438192890f043c680447f821e34e2235c10f1ac1110e0878d5a887f043c6a3443d80260a940b7914e88631c0c9f3440d83ae44ea1e7c707176d0e1e137868486eb0a546ce42d5846e4e3214cc5c717a10826068907083db433c0f481e7079e0a648e68431114e08241ba86eb03d908261e78299086205bc20691cd114e08240f481e511ba0e1c46a82d51dd110361e791e105320f0c2064431885e47341e791e1053205bc46382bd11e910be160816e881b05bc4b182c111b10f3e8e683ce87b305a472d43cf9d0a0f168a0816e878707a40f28b3683db05bc2d381e903c616540f2854d0766191c46a834911b208247768ef305e23a1a0b7c1ed03ca079c98a816e871b44d44584387871a2354493838712950e361e18383071a23721e1c8fd06fe26121abc13927a10aee0f181e5031505be0f682bb02de0d5c1e7848a86af07b420683c318060d5c217846d079e219a1e1c3c303da0f146019253236220e21e2c40d078607b40f481e503ce494c85782b30dde1bd40e4837b07b2231c45a83b5115a0f1491383a110e617a446643d987b207b2217c2bb03ca079c8578998881b05bc0f683c311860f668d89252879f07940f390ae878707b40f281e7215e07b415d8c0307860f3c1ab886708da26621e7c1e303ca44ba1e1c1ed180605bc4ec82cf10c50d5e0b781ed05760f0c1ab8862878705bc0f682bb08ee11bc4ca43a99d363a8c1778e2686af11ac42942bb81b6183415d416f82e607b492981e703ca0acc0e486f50dde27942d38023003e168c0b784190a8614942bd8501222505be0f68c0324a607944f281e7215e0acc06186f90eca07340e486f50dde169c011801902de15ec29384e909560f0c1ab885310ce212c3db885a86af07b492986ef03ce0794159816f0afa00644f286f503924c142bd84e90a4e030c37c876503d20dec2f983570aba0f3c0ea83d912a626244b689910752196c09881690a6a1a6431690ee87b3169c01184ab182625744ab853527c90f3e4438c1310fd0f16166809e86af07b492981e513ca079c1598595002205bc37a81c920d200640e685a70046149c25583c3134610dc44781d503da07940f390af138207a415981c924a61bd41bd89751806007c0088097018236c486b89c682df07b4601925303ca27940f390af0566030c37c876503d2072437a837b039a1bbc2f985a7004600640f1801f002214ac1ab84e90aea45742a184ab07860f3c21783c5012e030414d837d02de268c4e38975111e10f44e0416f83da494c0f281e7215e0acc37c876503d2072437a837b0be605bc4bc840d110505be2af81ed24a607940f390af0566030c37c87650be60e9c0b788a313d225a44ea81d502d20f6432d81310d321854877416f874e157c0f692530df21d940f381e50566030c2f990af0d2e10c44d389af1116255c0b7870503aa45c2218c1ed24a61be43b281e503ce42bc2188893139e10f60ea8db088631f841e4816f0fb221fc3a2924c885f21bc425884f10be215c1e4885a879f267c4a98989131a25b41e48990878b0f141e7887f1106224c44583c911450f3e1e78979081b253c4b8897f130a0ea432d87051d810f660ea83d9136a2754320894a87b305a41d381d50abe1a5c3828da9104a206c3dd81c50fe213246b143cf83c6079c6ee8e9511da23f446c88e50793196c1e743c59346271c4ba888f138226e434a83890e0a05a40ea8e5b12650f0e37c927486af15fc21585a70046078c2ce81e70a86377474a84ab179220f446c88e511c223a42768c1285ff0e8474241ed83d207940f68b37120907b669183c306ae24240f481e303ce24740f6890105aa332c19d8f351e263a5c49083a11e7609e446841ed866e0d44480835712122474665892105aa22ac1e181e905fe3cfc0f683a111a10f0e1ab890912020e041c183c312410a660f181e705310f0e868887886af07a40f3835710f2169c2ca8901078638a41ba89210dd60e3c1d983c50a1a07a40f183c79c8a3aba1e2c92110f224041c785a703c616540f281510a9a0d4432388ab1de63abc1158dbe87870e4c4688397120207a40f3835710f2169c01181e30b2a0044487864d0256047471d41c38302070a1e0c5950b4e19321cec013073a01c48f491a523dd0e7600980fb01f203348d2437385ba0dea1b0c70b01450d6e5088a0b09e628321a7c4d123e90b2e33e86810dfd07467df882710ed073e021807a838707a40f386a706f506e67c383ef1b7906a60ab9308834b0fac91440c98bf603220c9c2951511059e1f78f6a825b153c9f740e98a764642009cd23002502762428eea804b150c35440218e0e15ba00dc3490e260e5c1d940138026006c0748025013a00840b389da804b0b2c010898f01d2) (ReplayFast.packedGroup 6 0x11ec1f248a38a1a20d2202c4051f0d22867c38f271f25226e09f92bc91333c7c79083ef1b5d225e7d282871bf522560a481d2837306e47c54893a0e2503489c43cf96962c845518b75079e2df2448d30f0355223e8b59066911b163411043258b960c9209dc1d302761d72445c17903a5222630f8a6a910f005c2fc48859d923ae41fc8d9e8ba3016ca0685d091070bec8424881846a36f243fc77d0a1509f613e887f050a3b8243fc27d1d5921f613786f70b3e165c043826526e609241a382230016005c83a92ab0f450906120919c90f7052c0e9427d850209f47d24879863e49fa43bc14d03a521d62f981d290e70424013445582d61a5422a487180aa4e92437c5b52721143e28786ca90d314340ae45fb8b3e0b8a18ec5fb088108ce18e886883df0bec11981ee90db060c0e9486b85f63b3218ec31d08d22f0a434d3e91449119615e8bef08ca2fd2433c0332569219632f8bc88c5b0074316408d812202343a048638e3a463a430cb2b08ca2cca28fc5e10831072e28f81ca90bf1a7c0c1441585160a261448e16812b05fc20a809490bb217417d82ed1c7d217672382f51e6d216e07b92ef10b3045c2c1485782fa21560bc802690a7281c234847316a92146015926c909f3f6480a484b89f214e481a484980e2166c0e980cb01d615fc0d64845826e074a420c347049920f606a80cb091520ee38581d900de426241cc1390bae1f040ac80770be520d606781d2904f209c2388467141a50d45aa482796ea283c232943516ad2086130817d23aa0ada40fc2351ba91c461b38eb28a8b1c442a2857a9033136c28a8517102f1b8c0319304902b1c442a7857a8ff714fc88547f5827240fa3f8c06100ba074a31ec1150c7a4aaa3f7c04121511fa63a2819903a51f8604781d28fb31a5c1c486d68fa705d41ca81aa8f9b0ab478441f1826e1dfc067917d03a6023c08885a081cb16c40f8406381ca018a28dc0e50a350b2e07282ca8f8f0394a05420b81ca082a3cac0e50f290d7e072835e8f77039448b47b781ca35b23dac0e525651ece0728cae8f4303944de478981ca50122ebc0e50bad1e1e0728e368c6b039431a477d81ca4ff23b2c0e51c451d7607290468e9703944a1474781ca50423a2c0e525bd1d06072908c8e6b0394865472781ca480a2abc0e50aad015e07280568dff039488b46fd81ca2062378c0e5211d18960728624820b039408246e381ca1bfa0e9c0e503a51b360b4869708a91aee072806307c91ae623b8b5489e313c465a46b789f213bc62a46b1989a13cc62446ad8526439a090c79d0f7a0482353c281046a23aa0c6c18d08311a662978a9e8d1f02e4079464189ea32c22b0c01500f5133e1438618885f13e489443c58a7e1ad20e1c641027a138200cc1c302de006416188448387070c0b783c5058e00648dc893c878b0064422438d9a4601aa0e1c8ad003300640e186011a1a1c740e142ff87ce44e2164c69f14d90aee0f481e50719070e0e182bb05fe0f141648838878b0bfc0e181e903c60794393824885ff0aec96281e303ca3bbc41c42c983d2078c0f2872703150aee15d816f058e0f0c4b142bb9a4607b40b782c7057e278c47a83a1072627a4665897e838707b40b785a70b2a070c16482c7057e0aec47a42c983da05bc2d3859510ce0b0441e82bb8742133a0e1cd23003218040f685a70b2a191c362861c834b0cec68d401982de0a9400c801f01ba070c15d82c905fe1a3c1e2856108c607b42d381e90032078c2ca859d00220f9486491891ada41a432681a519110f1623483c485ff0b2417f81c2878b11cc4ca42ff88d224aa164c8450576219c8dc82c910de07b417f884f07260f1217fc2ff0786212a17fcccb1a4621aa164c1c310a60b24232886285932f1c0e142bb838611d423388528387070c15d82c9109e10bc17f886f02de21141e1884b199621ac90f82c510710bfe17f883c859305bc16381c28577070c0b786b1058e05bc160883c83870b2435681c30d3205bc0f6839323720b0c45a41c38d5a1a9c15d81ed106a218c42781c310be0e5c437923b10891ac61c981ec8d5b1a9c16482bb02de1ab416186b70d6246e446146b7a37221ca358c16f0d5a0b0c34c82c905fe1ac42f491b911991ac68d7894a8d5b1a6435382bb106a218c17f88450bd221ba34cc69905911a9e16481ed073e1a6638e8c5107890b260f6816f10ce0b2444c82bf073e23d2164c2bb13b2219c0f6816f057e23d41d0839313d224f42f4897e857705bc15d88670d3227a416191030592231c1a9834712fe278c4b18ccb12790b260f6816f07260b2234cc2bb10ce05bc17f82c9857e23d215dd18902e60b248dc93eb057622b2164c5950b4e1a6416486468d3b0fb4703469983d2078c34c84831ea91a66011801102551a3e23489988d1714340ad46858a9605dc88e406380c64a6a33ec5370e8109a62f981ac8127024c2f282688cf70364013466f83b24c1a1ecc69707b1197605280af0a1919668f9845d2819193e23793788c8b09fc071802d13963842320c4df23d6198c172462f8de21bbc0e99049026e143496d82228b8b0a44027451b8b8a35ea009c0130a3518b60098af48c4f004c6974615802650e20bfc01302fd18360098bf28bf3004c9f645f3802625122ebc0132389171e0098de08b83004c68a45bf8026)) (q (ReplayFast.packedGroup 6 0x9f41be86c116ea2a8c5bd8b7d09fa075c29e8b40830303cc987826f0492073c6ee413b830209f409d81a3096504ee137818104fa02bc09d93730532011c9b08347049a41d42ed8217106e0e9210bc3b70dd61e1c16f837a82770604057827d04de02a405b80b3065e078c87385bf068e39b4420821705ba1c4c10a813b10aa0e92197c0b704de0604858876b012e02bc13e8299065e03b423e842b083e1214464940d0602062c2df83cf03a61c4c1cb90c10efd0cbe0c080b3016e09f4137921301f20d2416ec3b70dda1c4c1978331074a0b742c14299868e093a0c0c26f04fa0dbc057937303024ba4124824f00924d8414c887d24fe10a421684231b921244359436f815e09f40c092e9115609bc691876b012e02a405b8429085a108c5d28dc9041207c40c583cf0e260e5c1db8265066e1acc1b78cad167e2dd45ab91a315450f3e333827d06fa09bc1d2918d079e2dd45518b7b11822dba1e7c2c10d8211c458f436f8d66366c30b82711e610dae03183e683030604057827d04de439c878858f0dee0d44126927f11250a1e1a8824c830302bc0c088ab26e509fe3be864b0b1a19b20c0c18104fa0e5c45580af04de02a4059828704ca062c33388ad0bf203b423e827f0602182c44d8e8f1a461c4c1db827d072e09bc3b587c702aa4eac35f862d0ec907c63f8821a830322ac04b80af04fa0df413780a9016e02cc143818b115a17e423180ed090a11f4180889b03e2058c0c08265079e09fc160860b15262c7c2668b2483030c0444d80af04fa0dbc0c0836b04fe182c7478d230cce09f41be826f0ed618b43b28701168e1b061608a93163e46cc592466796260b0459a462d89ae1b8c3db83ad02b1182e1fd93368bf322b4057826f110a4d6c13885970dee4cea143c8ab015e47cc45642859cfa0a1c466427f8ede0a046ca42778d821b1a0f8c0ed03a5073e9f185970eb902be14280af03e2073c30190af22f2064c2c4807b007a37720e7c28503e200a4057826f0bf2348c3b58193056a01ec0e78589007a09fc60882768bf345f498a862d0ed6182c85886fa84e7226413988cc83e302bc142826f0bf20ad43b590b103e2311a2fcc0af03c20a14137940d188e4384449438784fa09bc6ee87a70ee50dd628c86e283e307fc0fe858d02da002c11082b4815f0a14152816f04de02bc0148d230ed61f2c1ba832306921dfc0f8910d22060edc376911105562114369808f022217e401e804111650dd6057826f1a461dac0c9828506ea01ec01e804124150dd61378d230ed602bc142827d019e01d445d82b921b6446c2cb8d412415064e00a8666815f0a940b7827d04de348c3b580af06460d24259813720860edc2eb88c2815f02bc13782852416438446581fd03fe417c005858d13ca0f92057c26f1a461dac3e58285054a05bc13e8087015e3a0c3d38387032641d41ba850d0d160e54868859f251a0564171940e832702bc142826f1a461dac13e80870f4e3a0c0c9800b009222b482f89e5057219941d691b4815f09f40c9808704de348c3b58285019e02bc15c88af0e260e5c39a88b51a82005c2c7859f0306192c16448af850a09bc691876b019e0ae482f8cd104fa021c05783a5115e22ea465c8cb119b37fc9a68d8a9147018c1f140af854a05bc0cf80af1145232e13782871cfa4384905488d83fa07fc005888c919310a407888ac918b134477d48c189fa29a245ac6ff0441221e0eb81d51419070e85381c2850b46e414246678016221a2b2c5650cce142a41cc6550d3b0cec991427fa0ae19fc13f869d1bfd19fe75c83ed1d7d0d4e0ec866f0dba4b0a16bca7b148e29e452a8ccb14b90a1613782d7050a20e433f8353243e09343b58211056e46d4137876b116a0ada13acf1904ea3e0245ac0d3054a05bc2bf4893913209d473e4839808208fc15a816d20cd19fe14282d704de2b741a9824d243e440c13781e104fa1dac15b81c9039a0edc37686eb0e260e941bd90a7281a4d640af462da66645f2142c2d704fa09bc14283950cfe010411f862c8cff09bc16b8285243e09f41ca804f0cfe44343b582a502de42944609103049a08441558839112647d445a48c184de09f416b8285072a19fc027921f21a208f44f2862d143e00341358597251a0f9473e828711810a1616b826f009e0d4488188c513ca0934020828520ce033c06b858d0b6e0f94245925e918b0b5c1a8823f220623146918266918b09bc16b82ab04fa012c62888bb11871c4c1d248c19c16380c1f78d8c8477185411d462d854a05bc833858f02da18b4135467f8cfe43c2142c041047e0a1483348bf8972384a458c72722251b1e36386e28a27144c2194353847a0d4c3b582b48ccb146c1f2462f9caa36441f78e5c8a3319a4332850a85af0a940b7827d04de14641a88247049e440c1098211116218bc88188b31bba0a940b7827d04de314403b871311760e94886883905ae1b4a45dc2a502de09841b588b78a1a074a317c03d26c218bc62848b58da6122a459c48b14d63a4a3b9c77315f122c606d82ab091629ac35945e18bc21b8a457c049115b1dc41408e7c91570d4412748978c92192c1cb867f8b1e3502141c67f0d061b8a13bc1e114d6122c13b4117822e10f213ec28304fa09bc8e690e7112d0a160b682b8850709f413791cd21ce0a141418e1c914b) (q (ReplayFast.packedGroup 6 0x8dc6e748e3a3ea137e844905f09be13842e5936291c34c9476d48df821a0b9a1dcd3551f490d1e7cd83f71f0d0a2614483b9068d1ee62c6911a87730a3c1dc43c78bea1ee216ac2d5078d07de42a8eac806f00dc0fb41a18342074a46ec17f0a51236600988d891b7067c0e948d982de229c16288f48cff19fc76b48d797e20b1462748d587da089e1138ef891a7392475282f51e71234600993cc919f0e8415141cb90b64c52088c1cb0c450436088810d03a521b61c9886c91970a441d748c9853a0a8c1cd92849137226c7e745e1a2ca16dc34445dd8bba1782461ca01166a11dc59948c18b1e4592049c26f012522ee28f92d10e8d22de9c08c4e87d70fac72e46878d7e1a1a459c8b3116b2cd450082c7162522ce45982c3059e2fda459ca4f058a28b2457c67905cd22b633c8cd480773d9c1f68f6a806f00ec01b489b9cfe130481e43b1876247f21b8d11303a10ba61b8928f05d1224e0f0910d13c119a6334919c904f118c4134037806600dc6eb46878de61bac343488f9cca38340c38f908127024c6ee47818f022d3a35cc8610d71222e1638b1490fb21f416282cf147d21f654782c3185521ae5528b7716fe33845a6486190c20b141678a3c90c330a41618a8c8d734bf45bd464fa6fa47e49be864f0d71216e02c9259019e20b242ac85505fa0bc472148559e7e0bd4727472983be1ca493c469b8a7e2e321ecc38307b10f161c783c4882f1a6c20b460d83da183213ec29504f920ee239883a909f1c24923452590821492354c04b0d511dee149877a9043075c86346a381a62082217c70b085d122635184889083300c00c480b871e396a3dbc7031f791ece1468aea8f4f0e0c8d64773871250023b7c50323051d9617e8e4a8e2b2fc41618a468def003c3a542bf857e3dc22b0c00d0ac11b4e4408eac8d8f07b42bf81aa8d83303c6e746b3853a19e413646a994be100a33cc29d06ce0a8a320c641197d19ce0f685828cdb2cf45bc8b3316ee332c5a444a185c2128417146678e0619ca278c4f709fa13c2011c5a703d2008c0f183c1222607449d5892e8c5b42ec14e46238e4e1eea30ec0ef03a515962b286e28c1701645d287f0813f1c7404f46038ee218bc17e81b88bf3180c4a345ef8fe2087a04fc013013e188a2edc70b1e5610ba248c49109ee13ec5f045bf8e4e12aa0bcc1790b4113fe42287692269136e42280910b4113368f98bfe89271bfc10e4491979e13f45e5446583da06c40d9803f0be5105690b8a9a879f47ec42d43878a7614e45534345909e0e1c1a28fc2870f4ecc1f88fac86f7128c83b436f808a1d121b4d30102b10d1e6f284151bf10cbe2c6915e85bf02440bf8418827704ec2e342dd8a1a009c082815c85133e741448ed881932cbc5938b131666032459542c18bde01aa15fc86b1cd10af63c387a6850b14648a34281811e4d2213ec36705c6167c6a0427b8e1644b4911423f89b61b8a10bc08f04d506065a4869716f104ee0228160815f1c2433c401384fa09bc0098181047e00f405793610e9502be11f801301e20a14009823f01e2060401480eb04de02bc13d8d230ed6117c09d80df042e0af40ab814b0f0e074c2d0817924d21acc747882705020fc440542bd802608fc0c0827b02760294075826f007a09f441b83a501521684286888a814b03ac01e859b014a22da142d35122050a060c080af08ca218213ac71d04cb348c3b5861c847f482c10bc013030209bc86d4181a372348c00980af04de085c03c84ff06a23144376920b047e48bc0c082bf04ae0cec2db937e842f004c057827d04de00f403c84ff042e0d4462886ed057e099419d8181245e04dc2498787070e0bec9a542719d924e8475f426584fa09bc10b8275040a099478b82711d4d09961408e8a842f41d4043839504c905b660c8c051836332c5fe413b82de0b0415e88c6802704ec10b801904fa09bc16f82dd0e2a004c30e816d0c02013c878906700160f9414242df82760b7438a861d188e02bc1378f5724150b76137813b0ed61f2a14cd09123e909ce2099070842f470c09d4181a73e085a09dc0af04fa09bc0c0937302760e54139829909661dfc8ef8591080504ee057818126e63c7409d42bfa7764dda129d1bf211104ee057818126e6006409d827d04de0e941398347053209340278215068e440c2598c510efe012c08486ed06d2009c1298845107a10e2139c0af03024dcc09d826f04e6093c126804f24fe0a12139c181015e0d449b9421794b20afc60041cf8efa43a20c0c13b015e09f413780fb26724c3c23e81cf072a1ecc0c082df1bb90606057813b267209bc13e81cf072a1ecc07d847d03020a64420804f281a09ca0c0c26f243e1dac057813b267209f40e783950f66434407d847d01e60604027827324fe3664126858d0b2e16642e483ad23be1b8c34286a8839f04ec07d847d261e073c10b82dd05bf04ec13782de85bb04ec9054217827603cc99c827d04de0d1c14c82dd009612ca0e7c13b01f6121423e930f04de085c0e782dfa1c207fc2c686bb0509073e78e813b01f6121410b80f3019a4c3c057827d04de0e941a883b7049a1bac11181cf0b1a1664447837a842f04ec07980cd01f6118c99c80af04fa09bc0c0821b0316085c1cb87b31bb9085e3338217066e48543608b3f06762dea10bc6671a46) (ReplayFast.packedGroup 6 0x36641a4801310b606344b1811d0c5d258e5828963179525b6009896912d70cdc07980cf01f6118c1a48955031a062c5858b050bb62c3a4b4c0fb090a03cc06780cd01964ce4987850706a20564455804b23be093443989678b1a42443ae4381870214ec29c8aba870b42547e6438197c614fc55a437f870a0dfc1c08a9084ff09fc3714965a7be448c3ae496397122eac0ee8bce92c348047e2850692bf16349ee48db8c5e0be40dc485b80d6216c57e40a581d6236c0f680a48c6f0d2489a91110dda18dc27f83b292bb01e40ab885c8717374c1178f0e81670e2c57e40a9815202cc286495b86a2439a42ec0290689173e2e7850a87870cb419885cb210d0ea642e83a886e7032c1e191110b064adc1b983a4889f1dc4466844f11312566035866d268a2a520fbc8551c5e07da0c6caa915222ad455c81dd1559024608980910a3a06324abd0570d4b0ce47ba426ba46e443413586a50a41255698790a503e1216e5c08b9703ba2e822fdc6790bf61aca147c28f1bcd0ba60098afc842f074c08682e882fb01e492c911b10b620d42cb821682f305f40bc495396962c5c1638a049273011c10141c3a3d6070a44fc89f1451242e48590591271227e009889f17c914be5118a250a5e28aa1c5cb0116222bfc6658b0e86ff0e2c1bf8a98920715642ae855f193923561c3890316f1173e37685ce86f736f41178ef085d3023c174417b82f60dea2d6c05d11a902d605a85ac90e707a443948f58032470c47a48c78032470c46349518e0619c213fc6ed04fd225e14a889688ab14dc22a47e9808a1fa24a7c6ab2835176e27c85da84f713f413d446fa63e4ed4512846f178525360098b9514560b1c5f3425580fa49bc87e825487030e0458041b18be606c24a5c01315520b1c55b494780264cbc5d14385952a2bf41c28b288ecb1d944a38eaf05f238ca3b2cf650eca3aa232dc65b169e0e04553494785f60bdc72849458e1218624a1c5ab02bd25060258744927b043417049399f3e2bc476d467ba0be278433d445b88ba47cc22d491394ee119c53348d58556086a156c21105591bde33f8beb11aa3bf226acda10dee0b82202c4051f35134e00792ab0b324ab2262c913098a3aea088c4d509a6044249bc0d508bd24d649a8a4f08e6318249ac47508e2293230ac17f0c2924ce12d89229263009c06a827285eb0bd47a348a38ace228a497c52524fd21f643e8b2516fa0b1c509492d940628146658a1287f3407c7e783f91ba914960f0852492574fe406b80db07c524a6a0681b88a4b1494a06858d270d249e97b82b484030804552492595322a6c55387a715410e1e1c38414924710f415942ad855a164a486c90d07024b52490c2cf1241222e4458b3e92432b0c1618aa2923f0b3c1618c22847f18d411f48bf9b26038c45f491da3ea422493f491b84920d3493f445b88b6116406c93669233038c6f5491789a212a2292c1e1281a14949e982b2841f083c1244117856607240e68116835707240d546f5856a149415986f90dea10f40848f049223207c77148eb8b0603ca1fbc8eb07ee3edc1fd8dc68cb70e3c32d46ff9baa08ac788467ba3e6086c4a3805d08c1196e1c18a988c1f11cc2388a0e8a2b145437140d581aa19ea2e7c6ef0b9d13c66398c770cb6334a276c64109e213ec2768cce87ef0ff41fb8dc0833b06740e945158dfe183a11fd11f0a2a08fc488491595ce11d44fb4913898a3f42178c2f11ebd244631a8ed0882b10545ae45658272138c3768564921f2d845ae8dad16c5243657b838315b5242e7cf8f5905e23b6a484cc65159e0e2461d45658de61be42b2464189e2190242fcf9524a23b32350c21d0dfe1a8410e821b03e21bfc00a801710bd241e6ea93971f9d2416572809b14e9185630a8528917f376445f8e02920714fc55049018106225247fc0e327e523ee385931b11df1c2c338478982721e22045c06303a6022c01347e181161f82358c00f26590cf621c86b108650ce6477833900d60cf45cb46918f0e1a420b3cf6702ce36e247cc6bf059523b659c8b2916661f6454a4141828223b2479c01313f923b606c917691c300d494e431d80d62cac5898b3314021c2c18e46998a7a1a622c2c5851eed212e6db82ed1b451ade5998b39152a338459446b1881e155228cc06b0d6e14622a6d1030a991a7686484271ab1197637f85ee87c350341f0454d8d3a057c0b091450a9a1974079454d8d3a0ac40b09301228a43b43e090510d6200642a681a3034e0e54691864916ca19b4476884b161d153634e82b102c24c048a290ed0f821ac42a6864916ca23cc57e88e11eed23ce74788f905111a766918161075e4c041be9249228a1ac408c90ad216a0edc389869d01e623cc07c809708c623ec5858a9111fb38c458848fb96ca3a3a34ec01316162c3c5868a9115fe2c1c4fe84f308ee19540eb869d15f90b361668a1091db23b482048f9810e04ea47bc13923d6500c110465d834607b432e48f383ce45140b080f302be0114043850c91df2c3c57f833b15f9212e588884b16091ac60b093010eed0ce619f833917651466358806a822304440e943338a320cca1f0d20107c24af42e4833291db3b5c1468e1491d740546e783f91f8522968e18c9f114923967ba88e51dad23a6932843291cf00540c187f08cfb17b4382867c91cb)))) (q (q (ReplayFast.packedGroup 6 0x1bdc0da8bdd15f9043658784fb160903e61fd8d9e8163004c24886c1089d029e05380ed06de014c1a88023014e056c8e188d90151029e0118351090a014c99c815b26020d540ff4023804603c474a80ef0296074c0a88053014e0a7404785a1021a1c9c1aa81dd03a24eac81c84850581029e01180f11d2a03bc0a5815106a2014c8b2925d0b2208c40e88355090a02760148e090c8240e2011c053013a03b405380b106de1a2c9208d830045027624280f301be20cc04e90a506a2014c06580d1053a0a8c2f1834906aa0eb44aa86650316050c882409d86a2037c86289410b1a03446cc848500a6012c095810b1c120d5404e40df80a64e9a04ec4ed2209014e08880f90172434c691805301f202e408891fb25de159c04e9103031a03e405c811101ee032c07d815300ea47ec04e850706d2480477781e324e60e741c0849f079e0ebc1c984a080a703e405c811123f64bbc2b38d23031a014c06f88c708ce22e206fc1e500a603e405c811101ee032c04e818d073a0aec88180b923f603ec8e180df0a0e209c1c086f9062d0aee07c80b9022203ec0c6802883cb03e405c811101ee032c16f80fa80a7063407c80b9022203dc06580fb013a00a416f805303ca07a415d8f5326120c261848efe80a703e408880b901f603dc04e80cb05be440c08880f9073a063405c80fb01ee00a406585070702127c0294381946610cc46488c108310b7e939838107a1044669180f9031a027405c847d090a141c1e38139070e0b7c4b083e12122481c0f28111022a1fb42d0877704ce012c47542df81f2063404e80b908fa121428383c7070e04e4217807100ea03bc92c8eef03c649cc6c191650c3a16942c7855505be10da217c18d013a141c09c877701e6099c0259065218a16341db8d99107d0f1e09c90a5019e21042d285d10222072c12d85a10e4e139c37686f30df21bf48d34387890a141c09c809d031a10bc0778387060e133415d85a502210e1e21780ef02a61214283813901f202e404e818d070e3a546c185a50aa90e1e92c84851b060ebc30e8649072636843368387078e3dfc73d82ef1eb910be242850701f202e40c6809d261e03cc13380cb019a10bc4b090910bde21cc2cb804b0d6510be07c80b9090a02749878507085e109c20e8d83076e19242aa86eb0a521344483442f831a03e405c80f3019a086c242809d04ce0464283847d08c613a46c183b7075e1c04324837d072612843368387078e24942068f7b1e1a3d740b4830916750f1e5938f791e160c247ad43c3a4ca0e062c784c6813b0d5404e41dd9b064cf204ec09d01f2053e6c18648813b053c1c08835031a055c07c80b9265603cc06583c324e602741a483b50dd6077435d890683bb16342cb8599040645ac71c409d878e0f0c939815701f202e407d8463013a053c1c08835238606340aa8337069225541c989070a0e13a42688e8d03ba235c59641dd83ba4c6448741dd924a2b9456b8abf03ba2ba21e3cd8301f10f0e0ab80f9017203ec23180f301960274283932b029e0e0441a818d02aa0cdc151829d0bc6360c1d6865d03160d2426383930942177c9d586e30ca225621c0c1c902ae1a3c07c418da43e063406880cf019a032c0e680f900f20d440ac809d0a0e093c025887320ca42441268223281a172c9ac418d975a03e669180f902ae440c0c643739c6a3c0c25c8ef4831b470c07c8079031a054c0a681570a0e0da44b08013106e0edc37791a706e60f1c1e180eb07023bbc3f790e11136144c746438187022c3c5488b0b15fe075c32a881c878703e40ab83b70dda06340a680f710ee1e1c1e143c783c63bbc45343c380f21684089802909cd0dce4b18bcb08e22f321b4c07900ea07941b480cf0b061eac92c90bf07850da603c81e500e216941b4822120be16642e5823109cd0da603c81e52122044408684db0cb109ae8348ddd0b1e4f8a0c6c0f900f2436c0c642318b4a16fa0c6cd2301f203bc078875108fa03e403c80130a0e05340ab818d1dde25845878b0515222c2c57f8655101d063630e80ef03ca50340bc85a502fa0446646909081f3348c1e3811101f209ac909836881f304441e3818d012e470c8818837076e0ebc37686eb06fa09ac07c90b3174a033406891b5023201141b981f10462004c5488b0b0e5a23f2135c111031a03b4881836f04cd04461e3818d21ce04445d290b3078e0d240f88013029e0cdc0c684e92386062c5878b0515222c3457f87090caa19d440987eb085e2c2c2808dc9114610b489c4111878e06348738485002606340a7878706920f1c0768155066e10a4215847d0a0e113c0c582db0b3e226c4af8649044208743898ecb002e239c15b811104d5167e5e58bc115622f3c8d18baa889f2c3c5828a910bb62c2a1e3c351049a093c93983c70a0247d489c8485078f0d44126818d049e011c283826702721e1c1e390b3174a182c439896721c90f1e0c68351049e011c13380ed0e89063669180fb090a063499c80f302b2034406783c727c6165c2c7859f1b3249943258906878f063407d8969267203cc1b4877702b20344061896d01f6118c8e180df1bba4be42278b0b16062c145488b0d07a614ec0eb870d078d25b693584271bba2c2c5828a910a7640f20ffc01312d506360aa896912da013c0ff858d01e6034406780fb08c6) (ReplayFast.packedGroup 6 0x54c0b7c3010576439c00c8241015605ba120c30101560aec0cc8241009e00642bf806322090c0615d80450601090615d804504820c06358812a848302ac0cc84e90576439c022824106a209f215dc2bb05d30a5c8e642dfa2b632f2165c88b14050aee15d90eb02aa05448b781fe85770a5c1d742b18dda1bcc37c81ca85072e6c50b8b97174630745cf427f855e0a7213ec0230032155c2e3426b82ae44e2050c24b0a9900ce84d87570e5e1d3c3ce80330ba601fc2059195014214242534269868a4c2c1fb4263839a0572012c5990b2e2054012857a84c316d42044245807a01ea120c023024e1ac2118c1470d2107fe6ea8fcf07f640e2036c907044a244498c91f30a4a089435689072632503421d83f920fa004c8208dd5200e387c037806d27e50796759833483bb1a5c1c48cde83971b8c16591ed0a2106f690091f31cb106d64af85b710fd06362cb858f23da143a0bec3511d6105e627284e10dda1bcc29387ba82df01cc2bf415f828a175a0a1c5910b1a1c92088d0a7246e2a1207bc01d016d02c655880b1156a03dc55b871b05b64ffa086c8130f9e1e940de40f7956202c455a8611004645b439f40b18ad202c427b810d01ee2ab2086c10d06f22ada086c0230c2203dc556810d15ba1cfa086c02313e218444a540f79a462ae401189f103b220e455540b181622ad2079c6490d7e09fa058c0b108e6470c4f840ef81de1c349d640ef96ea1c245bb40ed91aa1052075d1c301d6037450940eb8d561f2c8e191e11a460de45008a11125a0e4c3b540dd8f96360c16d40d1802a003403dc02300f5033e0d18045010e0a5401180c0819b12d495440cb9e564e6a05cc00f002e01ea05bc05501b902d61fd83ed1b8901c60388d9e81671bb431f40b188e22ada053c42d0da1029636e930280f33fcc1f98dd480eb09f4497407187ea3afa029c2c90a3e1b2a011c023016e014c03a8071004602d403c8153028a049c05884651092066c2ce85950ace1aec1e8834480f3014c03c80a721b6008c05a92ef014a47ec0ae80f700ea0ac43e98d23220602e4283801306d2396477780b28173034406792cf099a0c0426884a110b102d60298071004603bc05a87410f42066c23240b580a601c401180750c1a03bc05280792386029c46c859b04d221dc42287c10222348c87140a780464cd4052c0530046052c052802300a6055c0538c5b02a201e403a80f725de032c06781ad01720f44939858d0b1e154c12080b504d60d241aa87d3028602ca05ac0b50d1902e6029895d014f014c0a580790046470c078861d0b363a5446c4053804602dc07d80a70046014c0948127017249942ca88ea817302e40118053024e04a407580f30046470c0e480cb019a033c06891450b061b1c2ca85a720b60f043258687050503ae05c802300a6049c09481490162008c8e180f311d6033c068904d0b2a169c82d864d11f2192a06fc4fb00d502e60118053024e04a486180f30b060c0448340b1834e19cc0ce40539a464e9c01180532246099c2ba81ac80a7008c448802301e64c3c02980d1035a15d41d686850aa6109c28387d3120e1aec26b90df102d02a61b3893c814f02dc0114053a61e224495281ac8047008c05380710152033c03a805301be0a940b782dd003a02c403c874502ba04dc06781cb01ee098c1308d4081630a940b7854721a502a605880df014e01e403a802300a6436c05481450e8a1ce407580b910ba4964931826b1dde1a2408689568153029c058807901be014c0ae8139026e02a4931811081730cb433491468163029c03c802300a6217493983d10172163c05840df814e03b4152816f029620d40bc80cf01be057c9a1834902f9057e076802321a503b61aa80a701be01e486d81510046014c07680eb10f621741e8842d0b1a16442ca85b50af246740bc88df27560ba4009814389222faa076c0a701be008c07b807921b60cdc03a802300a621741e8826b0b1a4674864849117d6113a06fc023014e02a493980b907a2163c86980b181ee032c26340a98046029c03c805310b9029e053802300a602a2053c0a706a2008c07d90e7066e014c1aa90c9016102a6909815e814f008c775409d80261242011c0a701de01d4011805301be029c8f3802300a602749899198813b029c07780750046014c04e81370151027601180a7013a014c03c8d2301d9044634480ed802606d435240df827202a63a2815c813b008c05380ef013a01d43a280530152360c65d40a982ba04dc099807900ea12bc3449103076e1bbc2c992591dde050c81c409d814e03bc02981e3013a04e48cc8e090cc608c204ec0a701de01e48b285911162029c03c925d00a603bc03a874524e6074401185e122060272053c02300a6037c2a6815f014e091405440df8172029e01180532761008e011927300a6029c077815102960f440e9847d090a16442ca85b5213a08c40bc88df1c120d5481c93ab0a31029e01180a70852037c02680ed01e610a493980cf04d503b6011835124e6029c214848506aa25aa053c02324e6014c34780cb019e059407683c28047029c0a5861d02a203bc011835108c6014c1a4835521b604440f690d5076a433c0bc86ef267a24f40be80132756469c42d411186aa0d240a58151075a368400991c321b600a416d88d90b4a05e4311817d1c12)) (q (ReplayFast.packedGroup 6 0x342f84373807e1ce2183c40f13c108be006822e84731f8416e422f803a24ca116cb531efd0496011874a8003083400081251f9d062e011818a800701b462b40018002000c84981250901089e25f8e7e841b0494000800302ae40e40008125044a00a41f68ff2831701b44594125844a00040148003254e049462c818b07da3bf20c5d263000104961138ebe80070004777822524ba3dfc1168f10800308bc11c83a90756062c1b98dd306f636ac01a8097002608941dd87930f361d6c39d8731263245bc92d8d91224e003c5ad80010006001c16182cf024a238417985871b6a08341838fe486e7062c1178dab04720ea41d5822507160eec3c9875f1b4e36bc14891db1ba908be11c83ab075200d4009818b044a038c117931923b60dcc1488f0f1dce16f41dd4373845e038c1e08e3500260dec0c38f0f19060eea11cc3ab031608941e18239045e37a41b983bf1c690dce1e58119097e0dcc98c839d1e0d0f0e1d5818b1b5608b46f483c11b2212fc25c93191b9e0e746e543c1844a0efe8b793188757062c11283ab045e43ac77a43ab831608948758dc087530eac0c582250752362a1d5c18b044a43ec1d4c04724b64c621cec63114ad050e11e814304050c9e7f283a884f309e494f41f5a2ce289a0b5c07302b103168cf8463018a0a940b58bb908ea11a41ce416b8046118c0b58a7322ba29ec9e28a790e0605cc4fb80c5122607d4200919b0faa20345dc924714e105ae0118d751225031601180c514ee119c1df40c588c645740b9802308ea11a448a8c1719320eac0628d7508c64f146618bb9198a32e429b8695021e05ac4128c4f071e442a0b5ccb30e3e32e40b581d5038a04c41938c6c877f118c8ae802314ce29ec6ba8a730d2a0efc5dc8a70877f118c0118a77146a17dc1d5915d14f64f1453c8703021e194c3f9880d004629dc23193c5109e29e21cecc17193224ac85543879546026c5864381804629aa1bcc42b053d0dc6011848a86d318c4933436389a24a4218ec02302dd0c660118a00860b13cc6f1430386d212f425b902885af4f24202405380a610da164c30506060cdc3b042a98daa2822132c463004601ac9e289348477116c53541e787a2163493e41d18046162204ac017001e01ea00fc01f012903762d380dc8363008c3b7416d873e21b207bc91b049d022e0f3808a812b005404a40eb844a248206ec599047502de01189fc812707b40d8406da49247848dc8093029601b487587cb0c3e1c748ac842901ba0992036c71d04ca0de48f08d2323721c748ac861f0f9618042fc806d0126218c9248151029602dc8e183630726037432483bf0b2203ac0b681d106e203dc9ca416d85ae1c54161816c81d7024c69191b90c3e01b4431836309061924064cb65207102de8e18e830f0e00f405b842b03a635646d0936106c6192427693ab17d60322049c61f0906024c0368d230a0d03761c9862c8127024c30f842923720de43e585f9012643ac0c580eb0c0201b430f84630e3a456492483371a46478416d83630726181414e825109060324336886b040207645df931716d5024e3e58d2305b60d8c32481fe80db1c74036922704c901b68f0806d072609d2036c7cb02721c748ac90bb06320de430085ff247e49242508db3078213a40aa806d01ba024c8dc8d230c924eac875890681bb187c231837923721f2c2fc86010e3a456492483371a46470c03580dd070e23b41c0839d18620aa45fa40939b060992036d24902aa13a430f846306f246e43e585f90c0217fc38e9159066e348c95186bb118a005400b818300da024c6c182c923b622946ee885a812701ac8e18649070e23b40c5839d21d63a34626406d8c3e1f2c30092a3002a005c2ff86bb0306024c92483372372348c8f08379063a19240368e8326d501b61d286490f9617f438e915906fa131c875806d0c92187c23180eb0cda03b40ec88bf0ada2d842188b62863b187c3e586010bfe1aec0b18379237217e48f0837d1a461c746c182c923b622940c58ddd0785024e3e586010bfe1aec0b192a300160de48dc85f90c3e4f1c38e915923c20df46919249238600642d18203267a438c0c58d830a4222942008093063a0f0e5488b0f16164d1c58243c1a332490441992a2873b132c27e9169186e30bc8988ac8870f27d45208a45234629321c0c06f11d90dbe026906480f301e480f43339dbe38cc25b8ed2850f138c27085c907c9095e76485b31f6d082601e88f100f5027e30484590b9a082422e8333013e095c1a8824684af163412b8287013d0cce3049071039a11641ee820908ba0e041b7861f0b1a165c2ce85cd0052062c19983d31a461ae41c383b507420e4c43e89531166332c1a482ca870f0d2435c82cb0caa1c7c5b28a970e2621f41d683370b321634459864712164c0c0aa881310be1f3c2388c3f16cd0cce199861f05960edc1d78ce90e320e4c43e86b912a6332c459438186a21824838820908b217341c081cd0b1a091c0ae816f11d10e068b6860908b20f7490f850686df163449c90eb0865027e04f8eb086d312f481a4335a59e1404535432d851a22f218bc02314290c06152891c857710744f0424185da3d7a11dc663047505e60d980b0827f009c031813f254205e20b7c16f02aa09040b7830103320aec8738019049a1fc4480857e8483) (q (ReplayFast.packedGroup 6 0x33b211fc1911a05043e2ad8559196e00de2358cf30dc2157c0e086db0ab20d7c295841d0a9200dc8db810f047e325c660828d18fa11f423d818714ea1ad440d878506ca094416f423f8322340c087803706be15246c3855d0ab20474324919318a9043e01b835f0a9211ac20e817119e6119401a855f0ab22b8c5728af71b0211ec57985ed047e113c25c8d52806f0d7c2a4846b083a05c42af8559006e2b8c57b8d8108f60c4c57940379b0e18c41af854908d61074295817119e6119401a810f0dce1b8436d8559006e1054660847d08f629d44828cbd059e22f414681870d6a208c401837901ea18621bccd871a564b34685428d832233cc232803519fe03d4683403786be361c318854908d610740c88cf3006e33fc683828d27f633da01bc465023a0f341af8d870c621524235841d06f2004c01b8d0e86f34fec6c34037832211941e58cf3006e1d3c3ce94231aad0dde2328cf3031212e46b4435f86be157c235847b0ab205c45718191082a310c08e8d0286bf008c2358215081e122a10ac465079610da0b8c21508d611ec0c2855b0ab205c420e854b0aa6336466e8d81062733cc23280350bda113c6ab423f832233cc232803519fe341c2f6844e82e311ac10a847d08f6064423283cb0ab615646538437089211142078cd915060b3c5b6817107a202d20b8c55b08d6085423e8559081e2a0c23d8cd9093611142248447032206cc1be8ca7030a33cc23280351b0e043c37386e50dc2070436d84e90f8205c40ba8c87047e336c338880910221e144018365128a0b1c26785d504a908fe32f868106be139a10ac2150ab615642af8ca3032211ac20e8312842b156c2ac855f194611941e5854b086d064622b846b08ca0f2c6c383790c623b4410a84370322438c1ab844b0e3208fa0c8c45708ca0f2c21b8d87097a0de43188ed1042a11ac23e801908b613349fd84db09ba0ddc0c88013054602c226ed05323d6140c32444db897a0de422b8465079610dc28b8d870c623b4410a846b089a13740e9445b821605dc22d4215899a085422b84650796157c2ac8cab086e156410a855f192e12f437081c103761b6c2a58ae31016310a234c5590abe325c6c386310dc207040dd86db02ee4bac571846918f5133625e845708ca0f2c2a4843688b71f0409480d486f3115c23283cb086e12f422b91b719e6119401a819108b6115c6ab4191897a1524295821508ae04642358cf31b0e1b842af81c103761b6c2ac84cd03221cf43a18785104a1ad46558c8f08fa0d94545825101362f8c2a4829d06f24fec24492e2899b12f42a58549042a15644868c3b042a12f42a585590a9224341c48c64897b08542ad8559196e33cc0118a83097a054c0718cee897b08542ac855b0aba331c6c392612326336c22b8cf32112414c27d8d551ace347ca118481a0d6040a10acd870abe156c2ae84bd042a498464d91930a02205432442159b0e12043188ed10a0208542a286488903115c25e81190a8646dc0b992bb0a421204379850121ed12f623c846a842b197c10a44818dc2157c0e081bb0db615746498adf194211a463c445788ae12046c393ef095f014c32444a782e620ca22bc46b08ae008c24584a70ab615642af8ca30936361c2578649199a140c4328d990a3a1f02257c70f0d3e146c3328d99106649240bb8624894f156422b855f192e126c23584a702aa008c924848a894f157c2ac8357195213ec6b944579b0e115c207926088af11ac222849b1c12103c23584450902115c232449f8096093a22bc55b0ab232dc1e5815308ae200224dc55b0aba1564481840f198d120620e846a88d30e2472b446599e634fc235841b1aae360414692731a1d116e009844e88b312dca10428d8abe4abc3ce87f70f621d6439885b1051a4a5443382cf0e6d113ea11908124ed10c69358d86820718ac081849a810f509469b40818112021c04040f581ea5092217c10b25c510562af8559192d102e23c8c9485bf078416f43f58abe15742e1409189a211141f1809100c5020668b80811a6d08de687823719dd0fce015801311fd085e0099154842b140487b91990e2e4fbc40c93c480c3018410a821687bb008c00c8129028a21d21e8c023003201dc0398874816b441405a8fad07ea37021e7d1b10c410f1e19b933487870f1c0368023078628d21e3d16d163601b40118a35059e305a1e1cc17078630541a88023146a11cc1d780131712360c1c9933517e2306c60285e9157d0f0e1678b1a8783452475443bf81c62012181c3031cfd0c9638d84830a8615f2141c05b0489072e29e81d721ea42e47a4405380a6440a0bec4c11cfd05ee17682fb1c8504b600e91ed0c9605ec20c4053a1aa0e8416d81cb025a43541d0915d08f2153c38f817d0b760d44741805303f905f62a7812d0e3e072c86a83a1102a457423c91891b4a0a0c0aa817c8507419c8728053801a014a0e5c12d21aa0e8440a915d08f236942a79189009e0554698817d87420e5c274871f0a020d243e3801327560a0a096d0d5074220546d280190e3e1afc09685b505b6072a096c12d21aa0e848c48da502f904b638f90d50d7e0efc371812d056e0ad406b8351064904b686a871f077e1df41d08397025a153c8868897086d0efe86a83a105b50eae0e691d287531f84136438b8c1e283423a8b7486f7) (ReplayFast.packedGroup 6 0x5720e2c023233a1634430833f045907069d591650f7200020c6cd232206063413341ad8782004c19c418d876e1c4c6918649220601b4011818d266a436c15f848b0052224c758418d89d20edc3898d230c921c0488183af004606640d689251cfe221c08e8b63031a2d120d6c4d5000216249d54199876e1bb48a38eb3076e348c376910300524d620c6c5e907b22d720c3c2bb091505f60be83b70e260ebc1be8d2322064cd41ca801316162c445878b010d2e19bc582417d876e1c4c88183af004628345098a0102fa28142f489ef266a23ca0bec393072a27f48d989ee82e3008c00c8139216a43dc0ae805b0ac2189a07cc0f91d71037e06f82c08293026c5a9413f82fa22f2090c1210e5649da096c4e7089a0eaa088c2fb1cfd018602e806081e74224388909081cb285c9118ba081430bb416c80e48137348c09686c90d8a18cc0f4809b05ca044400e864b031a16d40118171086e454441881c301e5026e09686c90d8a052409f809b06420cac19491bd0b6a16dc0c38023014243440b88bff06e606642bd84ec833312a47ba867f1c2a40c473982fb03122b344d580b0830f04fc04d832b064204b41cd8186827f0524011819902e218cc3b486c9095241dc0e0863305ce007409f8436829319ac04d812d211207047594051912a21dc028412d804606b40a48643033205c43648439086e18cc3b4812d14a211e422292190bb104b60cc81710d9210dc1cb86c90d8a18cc173861b025907061cd82da829306640b886c9086e1b1435f863303d206b40a491bd0cc21d1c2ee856f0a5a14547e241ad872e49c20ccc633072e0b9c0c8c00f2395061e24a815c82e30e5c31990d105ce0e84358412d803a106445d858f025905262d4841106e904fe31981e910624b442da85a8823f09c408f8e66822b051c0a281490a99044e0a385d6800b0014877410f800a1cca081c00524a903d6002889c81e300143a440d5800a0712066c0050dd1026e36286bf0dc502460aa8153049d02260468436810f06b465381c907a2448a040c1f508e611d45ef40638046289201ac28707c500be0a387e8800f004c4284005806a35342358007042a021c00280690102157c0c38d791a4e35ac11b84b5005e355c222907d04962d42017c005096a00bc03140078102343c0038081000a01a4043808911ca0d3c1144089810e349c0038d8701120d8c6b94089842a001c08581150122076c3aa87831ae634841a780890686344a048c2fb05da33e2043c087042902260c38d870c6213441b18091094a005c0899163065e0f9a043c46b000e35cc6c3855f0aba061c0aa8d791a0613040438d6b09a20d8c6498113089a1ed2043c0811a1e043c3cf8797019900160438081000e00d40028d731a9a11ac6778d0f030e016c078803d0b664f246bc8153003206ec1128d0302ae009c2608d2701fa220a043cd87010e498c69f4087800a361c1308ce68103020410a4085849a020e14c892e810300142358191083e340c6ab8039085636046bc84c101e9001e2358005000e085425f8039083e355c031c0f51b01001e002800702e2001c04d84e9000a008c00c808101060664031857e8107001c0118019000a011427480810a1a05bc04d8d870d2209bc041843108fe3424042841f010e18c476892610216035469b879d1a8604fc01387f70b6241cc1ef8468810b0014022847f1a76021c3d6879f02061ce468e4083800a10b4215847e810300146c380830112021442287c120a64a2c0e0842d010234ec2408d1c8383157c2ad855d0ab2148c64d8cc708f215e204dc035000a34d4214843e800f00146c380070c62340c768809b01aa04e43c340d5800a011401180190216129c013409b8136001401180190216011401a808301aa009c20a805f097610fc2158d4a8137001404d81c70fd1026e6c386310f823b42003cd0303820fec04d846b000a35ac67780f10032001402286f1006a00142af855b0aba107c95487930f3a1ef424b800701fa101c013805b1a8907066878191863a001204dc005096212ec221842b1ad100d601a8d7307da085201bc02d045607ca01acd81032234fc2358005006e03c40e085af1aae50943d887a90eb21c8c04d83f51a2601640ab8589048a349c01a8d0e806f00dc10ac1911a7d0706002841f08d5021e002841f010e350a0ddc083010a21da0c8cd870b6a10240024187885600120b8ccfd0852121a04dd429006f0fbc6774035844a2a02002c09b08d6107401b8d5902e233cc232855b0ab235e4002823f031215043ed87dd0f7a1e5c22c83bb013611ac6a880911add00160c88d0319e6119401a855f0ab615742ac81890a821f6c3ef87dd0e421cec3cb92f50b0200141de417188ca08fc2608d788137026c10a410f8972508204dc0370a86026c01b846b0abe156c205409b813600dc235855f0ab611e42a88ae0813700dc2358d870dc2157c2ad81c103761b6c04d86c908f232944058c40813711ac01b85750322340c2328cf3030e12fc6964037832211ac2328cf31b0e157c2ad855902e200dc6518aef021e0f3423e8a8301360a3416f8ce50aaa1aac189818719fe1ebc68343138abe34cc3d78d2a85bf0854146c0370ab61564232810f02e22bbc2af8ca308d633cc6c38449088a107411f818906ee12fc6a58631095635c41f7811310ee))))) (q (q (q (ReplayFast.packedGroup 6 0x92c008804d008a003c0058051240244d445788ad0b320f9c4834051802204dc00780450096092c0088267007e1ddc231829d001a0a8c1c987cd21620edc376910319d24cd412887cb01de1adc1be804d001604641988403115a1664483821f07c21134222892b214a074c21b80f302c614ac2748925110e10345ae8b790302395a008c05106a20042012c241004901461338010804b2464425401180a2011401f804b0022492412582a307260a74128837d19d21ddc8819335023203b40118d2303e603bc32489e50c9e1adc4358025040224b40b4932706762cea028c00b008a013401f804b00224924125829d04a20a8c1c9837d19d21ddc88193350232417c10d85ad214a0edc3808719016a01440768163004a118c1d8864e804b19b435b840d040100461aa800d00960114125800b001e0044026803f00460a8c0a38155119e4cf406e8597098e01b41d68393016a417c4f280b50a360fdc012848a81bb16ec151806d07260b84467829d044200040f9825d13ca142c06e83e9016903761d6856501ba18d413f816c83e707cc0c54281a0be241a133c03f093d092e010804b007e22aa122c013113d03663a083dd020e04aa04fc0d908a6027c1f3423f8e064da435a4179823214ac0c481788477118c44442378eca24d2119c023010106660118198845b498c7d3422ba4120ee2114c28b051d087601182dd040f122c209846083e3074400041c78b6a2e1a0dfc10b0c62071a0dbc137261906be4fa8a530fb2290a0d2c00104764dc20ccc0130101064e01f812a82fb161445e415f860e122a098c2a3004100d6226803482430bf473f4075863e01d2089d2631efd03d60188189024102de0118018806f16c401b40219a46064c3088013016e008c24e8021161613f4010801301ea2c0409880210026008c4fe80b7161607640c98611093a234423b883915fe044c1a483af02fa0df436b80b082271b7408941319d962c4207ac0f50227064c0118013004227f405b8b0b0c2211dc0ec88fb093903d608981930046004c01089fd016e2c2c9ea87e30f0a184446884771d620b6c36e81bf01ea05a405890d116221e9c582411386b2064c308802311a20084009837f070604c207ac0210026064c3088023093a195457f86dd0ca227f405b8b0b27aa1f9c40687e311a2076408990d116220e0c07a83370ced044e1ac87e303b20dfc1a480f48043008c05b801303260b3c5128611093a3ac446c82db142e0cfc0cc8a2b034a02c40f88677102620243f58779004228641a49043026e057c2eb93de8043004c32a8ccb143641741ca87a302ea0ebc16992250636044c0db81af0a5600820f8c01303260b3c01180b7144a184427e849c834b004c0c982cf004606645158a170c22127419f80b7177e28920ccc01303260b3c0118a170c22127405b8a250e263b2c1db8a1b0692069450c4131a1a22c4205bc193016e0b3c86a91030e3e184416d80130002008c24e83491432223482f81f1143a119c0988a210a02137c47b8789245a20ac88f85170fe104c632a84f502621f241ea8198816f004c0298b11161e2bf40b980b1016e07545828649023a39fc9768b0917ad064e009819300da2c320c9c229069208746918013032601b45f28ba3067e0e5c5f38bb10caa008c11593b70002199c103905f10121de49108bd50a0220ac25388f68457004c0c9806d1a4608745f28ba3067e0e540588397177e2f9a114cd230026064c0368be5043a2e8c19f839501620e5c5f39103177e2f7a10ec01300da43545ef8d2317ca08745d884cb0046289a10ec349075d064e0368013043a02c48688d2317ca2eec5f381931746332c1a48bb08327008c0098bbb043a02c48688be71a462f945d18ccb17620cfc47a82db1d62289c821822902be4c9c8ed877682bf057c0c94229875e068c873818d0eed087603680231a46004c758849d1776289c10e8bdf045611bc11684fd045108b60098a27066e0edc8d7871317cd08ae44983d3107508760c2821c8453004c51381d51a4612745ef846f0e1615cc3f3880d04520edc38987d917cd08a6691849d00260d241b08bb0843b435402983a4819713e406541f183e2417c10e889283e307c486886a0843b19ec1cb822903c207c610e81f10c0e124a114c5e505020db439a4215842a04446dd42159b2e4b5c6c741f58d7a1b0c37141db826e33220e3c04b27f6434409541c580260efa0ccc2351d7d064e112806d004623440c6c3b70e26348c1d7806d0046440c0c6819324ba0cbc88d8001033206b20e0c023071506b6758839303e5066601189e50c9e02e424583268327063469183af00da008c88181db03260e4c0d68367038d064e0ed818d1a460ebc0cc81ad0382064c0f08291275506b686d81ac833307140c6c3b70e26348c0368023220619240ed8199071606320edc3b70dda0ebc036802303b60e4c0fa9111228e46742cc80b905cd07d61d7806d03b60e4c1db87131a46008c0f481c103e70b2c35c887d1996254a0edc0231d61064e03680232206193c0c683b70dde064c1d781db072607a403d8041275507a601184d483b7008c86d848b057d071601184d5075d063609b81db031a05720ccc3b70dda451c88887131a4601b40e2819903b70ebc036802322060e4c19181c7a1b60784245801304660afa0ccc1370332) (ReplayFast.packedGroup 6 0x4e408f80512326123427b88210f861a6a08fcb5f023a0e3c29d8023141e07541a98807260e13e419d87e70fca1a4c3df8b3f0eea42dc33582c90f66065208ac02101162a8a07ec0fd02ea04541c8805316f904565af811f00a206140118a0f01fa0e1c0ea805316fa1c0c29f845516de2cd4324811d1cfe150c08a8fa3057a386a08fc05327de03f45be8b3516be14fc0ba8391030a008c5078387023a065439e87d10a862dbc32b81b116cd03f686a8023141e07541d0839316fa2cd45a58d2300a21c0c1ec8b5e81cb3fc40718e0e80670204707400f868a44e40d380e502a606341108271068a44e401180e502a603f40d393090332407405c80811f6e383c7498d4f24be4b9c25c901b201e18c40078f4100663fe2072cd2304521c4c38081a72206087c0118345227207bc99a80e50352047a072c01309d201ac4a38ba701ca2b743f38b97101a19544a841ef8026069c881822526120664011834509d244e40a980fd035201ac110827103de1d543c1821d068202c450b8ba10caa075447d41a9834e4c240cc82fb03520bbc138925f11423d4c2db8148845321341a2421f8e3a0f3a0ccc61f066e440c10e8198823f054c07e4081843a020207ec2291ccd020607e861f004644e41a281bb007a03040098173010103f60108225034e4c2489c83450046054c0dd803d0182061400c8073004e03f410f811e84530fac72a4221843a087e89c82a124bd06a61a2913905f206a210ec3452272055c6748d230c92497a0d5cce90c91047e13882571cce0bec08f41a784d60d12064d263049d00160b48697000900360d380c904860ebc93981a70192008c14b824319d2440c99a800d08c60cf4535400d834e07440648243052e0a4499a910319d2348c628804100e6078c00680270a1a07ec80f86ef0dda008c24581ab086e1114224821d0e4e4d620d5c6ef0dd610742aa85e70ac6122422685ce801b069c14880c918a21bbc0118297048633a488193350356087c110848b088a00342aa84368443087c80f827314d506ae0d5821f907a48e20d5c20708be0e0480f40c983a200040208d2300f6008c6c1801700aa18dc06483af052206aa064c1d1008201ec02a863700b6005c6c180231a4600040ab80c91c3206ae1c9892303e5032686a83b50dda466406441a798c606ac344910303a240e400987672402008c0d341b3802605d20d5cc6303a2008c691918f0dda44440d3d103002605d4040901f1efe3c4424589e5048a4e740d382c701ba251a0d3ca1517060c3c13d41a3852216aa0cec111066505de084814380ce04aa005c1430016134a0b8c35706aa05c20bac17517be45b401041759a4600841a88bcd17ca05d40108023075e3144513837d0e2607645f393070dba20720bac53b05a1058e29d853f18c9051e37f8ee282530d248814127804608c207dd0d10c91024e279920522560c12045d335073e0d244548067017e455c0d5893d21a2022c1cf83b50dde0d4405f8067036622a48688649035647841a481730046058c459841d091619ec15c408b8c92022673f8f5f05e63e9a033c1a301f6068c99a81290112080c2c6802321d6049c00c815502a2051c033853510ea019405a40678252049c0d1808b004605bc04482030b1e051c0ba815102aa0e7c033809282eb069c0ce829f087a0ea2033c08921d6019c02f80b480cf00540a381290112080c2c7802302de43ac312819d00ce05dc8e7408b834602240938129004605d41cc821f02aa05440a3822121d605bc14f808b016908860d18399054602fc0d1421fa66a068e04480208337296c888408986a2049c0949335011210f48e683b7034e068c0cd83950dde1e5415b824f221a171421b40898112068c8e64089875e022410f91b9024e04a40b981a7033609f41278741011a20f421a4089843e4cd4093812923be013c2c683af034e066c13e8089216a0dac05a4089804605bc044421fa39a087c0939335072a02448ef85910f15087e99a819b02a602448ef858d0eba093210dc445086d085e0118244840309047bb417984524d520b5c09702f104d62d88278803f04d40b5400d801a007a0f7c01303dd00b60168216836b078c0da41d384823da20c0c023066903e607c8ed682c724d480f41378a0a1922079cdf7048237aa06eca2906762862007c7f500464f5c94884a30a2e22c4007874b236901460798b7700a205cc552405181e62ddc0c2805101ba2dea028c0f316ee04dc5878051090a0b32028c0f316ee014c5bf8137161e37242a18b710cfa014209bc13716fe03cc5bb802302e601b45088aa516f60754382806b16c20f6467d8b4c826f03cc1ed8b7681e704dc079818116fe2a940e98b4d02c62dec028933100d5058e0798aa503a62d340c08b7f0e3a058c79e41d3a32e2c8c0118a11058e01b45bd41819b0604de587806d026e2dea0b6c67b13c9058e8e18a1108c611b483d8b58826f008c16640f381e6008207dc0bf0ae103ce30280230d7201ac3028b7b21a22dfc8cb8b4d0d2e0e0c0118a1116fe298c5b040dd96c22a94241832522ba490c5b88b7f09d214045b48657091e1f543e2869b00d501460118a10808b0bec17b8e4e802301141a48010808b0044125804b007e0134022826722061ddc02880fb01ba0a8c21c90b121c6407a06ec38b18be214a028c04b007e)) (q (ReplayFast.packedGroup 6 0x8c52641a3804627fa0c8c02313dd06060118a2a82f3008c50b416f804629820b5c023143505760118a048287008c4f9413d804628ba099c023145904560118a3881eb008c53f40e980462a1a060c023149d02e60118a0c8157008c51b409f804627d2046c0231425020601189f880ab008c52c4041804628ea015c0231495009e1258b730d322db200cce731caa0fb472e400d80323144389921f0c92003200cc01902ae009c02081d1004602e40fe806d03e20ebc148818d124622d200cc019075e4a9c006c06d00190066691802700820744011801918c6090c70c80b90002248c03681db07260e840f940198056009c13184eb0082008c00c806d220605743e083b702661434377805520ce068c0208023004e098c036910309d61f040ae8133003214341db86ef00ae02349398080811b44cc1034081804600640078931259d015600c858d0b720454103893704d1009e02081d102a605444bd800100da009c03d9301040617840d880550522164415984ff0351009e939807312f605440a9802302de010400c8081013e10e4219842f011a009c16e8453027a0f8a04fc08102a605140338041023902060a8897b001e01cc0368067004605bc02080192206314424586eb0e2607bc21b842f043901f613a8174808f187c00d404581d23d1a01cd1ed0c9238b41364037852e256c015c297005609d4102800c80570a5c872858d21ce008c023816f03c6093401580ab0b8100ae16d80c1193e4b6c2598222800f3e94016802b1f0e00e47d0807d030201f46de802d012e3e9400381791d5a00e47d0802b1f0e011477880370eb23c542ba841d03763e3a03ec07d00ff393c01680971f4a001c0bc8ead00723e840158f87008a0a8c010841d044a3e3c1969295097e1d647cd85750375001e0408f63028600e47d08fa5005a00ac7c380451b7a3c542ba841d1f1e01fc00981bb0e62001a01ccfa70072393c04f80811ec600ac0aa92a71e29027e01c8e4f0a5600ac7c3802d012e3e94756817901ea36f411a809e81eb00e4727807d810209f201ccfa5005a025c01c8179054605aa01ccfa701023d8c7d2802d00563e1c26083bb0f361cc495381c51b7900ae7d380811ec600b402284271f42106c7c7802b1c9e00e47cb81c710de1a0c3678191082d00e604b84b701ea09bc027822a8057011420d8f8f084e3e84016822d1b7a00ac7d2801301c619140dc8eac805b01146fd841f008a00b42148f86805b01f4022842b0072393c0168fa680733e8478d80811ec63e9401c84c10fae1e4c3af8f8f00264b2c0ef8fa7054e0b1477888bd14fa3ab20ddc5af0f621ff412b41b9804605bc6fd82451f2e06fc7d341819b7a01141e5841d1f1e0fcc21d8928813f0f2c75688bd1f4e37b478a8369037101f603e804481030cdc1d74045841a0114115861f054609fa022c231045a008c022822501010116118803d045a3e1c1068ead1f26008c0f68347001e02040dd805b02a6009c72781571ec646e4022818127823e5c268809f0e4d08c67d2820d0462092413d42318c3e08c498e861f1b7a08347568013049e412c0ba86a7208a174c2118f8e84ff412c0ba427b8c3e08c611886d3041b0ebc7d392a724e64c720a1c04102ae090c116802305ad012e084804b028501f67d3801308563e84011802d1c9e130413d8ead25ce22f402281f7044a08344408f630c66008403e82590d5d09f60a88f62805b008c0b78ead1f4a16bc21583cb005a06e40a98404805b3e841e5802d0eae1e649548ded09760da47cd402d802600b42648dbd044a0a0a13dc77b017e2e2a11cc03f0471020601e93c9010109e603386f11bf9099e1338f2c84ef16d40a442738b1606d68f681b4801708f40054271809a05da135c6970ff5099e0cb8dc684bf44841108e66834b118c12781a5071509762fd829d04be4a620c7c18f1751095e0118498834309dc0d08554844f40e41138fce849714249c586990a622a9a122c5d319d64ad209ec017027a0a1a038c0711dad08c6825801a8453093c02842219f6e49ac80f407d863e4962004c07d00124afa10fc01110e508762aa841d11b9029605287fa810f019c04341ef807e05440a980230032023422482dc8363054441b41a9804606b40c54199a6660ad20cac90d121104ee36e88fa8203008c00c813a81eb040407a41299a4606cc6618c4f03322b9c6c18cc50352465c0ca8c7f0bd2332c65e812918d906a60d4801b004629dc16183c2835306cc0d48d83198906a60ca819915ce45b48e68cbd07263cf463f41a78fc20a720ccc08b036506560628cbd004611cc53b415980ce05620c9c06706dd05c601181a4823f1964000411d90661d14095810b0069045693d90ed06d503f6011893481d336d41f78f4c8147019c0c9409396722ca45938b2f16620f24596401b822a2d7c0118a0f03aa348c028801b169603f45ba853b100e1f9485b80e91669006e07e8d2300a22d7c59a811d01462d9c2778023141e07545ba80ef0a76201c04987e70fca0cec3e287ff167e130c00d848d091e2df45b783c5236e1b7c200840f08822d5a051c0fd0046283c0ea8b5f16ea14ec08f8b7d166a06540b8805101de201c3f387e5101a42dc389919116960e5c00d83b3167e0cdc05141718a06197c0b8411f823e2cd20cacb7509ee2d7a08fcb7516be) (q (ReplayFast.packedGroup 6 0x1541498297127216342c8892701a60ed43bf86ef0c71011e18e80471b360392023c26f063a0464075937104be407480f815506d2093c0238f7d201e0154292892b04b212547a990910142417c18440eb863a03b4075838481db098418e904101d7185c07240e997f606e41638c68811b0aac04640e582aa011a06ec1111dc903660dc81a9013e33840dd40d780320bd433f40c983ca4222061c52500a902ee151801e816f02dc7b340b980f621c41c040b7822636e2023c24f0eee011a057c31d0eed02ae008811c812f14042bd408f871209aa043c3fd032d00d60e6803480ef019c0934073a3620152031c22502e101861c486cc80bf00fc06c403580be00d201bc1cd025900ce108806080470a74145825c803f00841a88021243e01b441b8013003e05e45d3806b22060ebc5d0837d03b2008c1ca8b990d2e4c1c5ce4023803e01ac009802100462b745cb865502ea05e48818ba108ee2e9c05890f50fce203427e8950803f0ebc00991030922004c0118021003e2f8456e8baf067619247bf401f802605d401180210066007c01b8f23206201fc1b881870422036c0f091f5027242d405b88f0806f00cc00f801302ea1c341be82330ad61f943ff8037002608cc1be80230d6a1a545ed937b0c92141c80f87c101b60dc201bc70d0ad61f9c40680d70dba23ba019c01302ea008c010818117d24f5456e87e7176a203432a833b015d007e295802305b60084009853d0162019c043801f012e00dc96d819f0176093c123820510ee084c06d823307ca0dc415f80c90065008e0108013017213a48dc9103075e314441b8d2302ea085c1be86eb04d209fc047824f00d201cc0a680770466018c058839507a207bc05580c30d2e035c2958087012e07cc71087910045035e89f83d680c7004c0ba910304fe0df4031408fa206004c01091b902ea09fc41b83af06fa348c05c84e9001a023c058806380c609b413488210fca1ffc29e82170f6e442c30b813a811f00841268d232372085c0098175106e019c2598965065e09b40478f7e8173004c0368175220620dc691827f042e13f4a0c40ab802630840b5408f8026037419d82c7170502360088067112a023c083817f04fa060a031c1d703aa018a040c2011db501fe123800d049900b68f2821e804f015401080d704a209640138097052a03a4116865b0059009e013861f0036070406b808d004e008402a825904a2020435b865b0042015412c80e5209603ac07a818c804f008402a80d704b2094423186b70cb60b4c691805101d2006c03f8029004e2de407684e909e6070c5b540278042015406b825904a2118c35b865b0102348c028802716922a6429e90f50fd602ac07583370319009e69180d704a2008402a825908c61adc01480ef0cb60b4c34b90550f0a206c35a815f004d0236010805504b2094405c8191011a063c0ae407f81ae118c010805504b2094435b865b010201fc0758125096646d405441258042015406b825901eb0eb41a4828a81db2a9c3c08b7881d701540088873021232040ef82190692066a03fc02105461aa403f40e9a3b2015206bc08100aa00840748315215e035c10f80eb053a002c00691b481d703a430f805501d20c5421481c9004202f42158525024a03b440040e980aa078410380e9004214941b8800f1e4a0a7402a82a50026108c2168ff92036092c39440e9a1d60342069d197124e1abc1d740d180aa0784292828c81030154069802104b60054117882d062a0784292837101a2003c13884b280ab01b402a80e90042022c6c182450456020400d82c701ea0642040c0210456360c12280eb0692022c0748055058a0b0c000808124b21d8c1c786d281d701541d740e980da03a402a90d501d6247c08a40eb80aa00840458d83048a08ac075814301eb0e3c00340eb80aa00841158d83048a0ebc19b808b1a4608740748bbf01d503a602a8d23004201440d180e9163e01b400d847704560ebc0458d83066e2a4c12290f5071e14f43f580aa81d3435402ac055031502ae40988250552442a02ac06d035a00841cf83a1072609140fe805502860b1404040559a46087405582c502de332c02a834902de440c0de80e9048603d2055c1c7199604f41a49103037a0454055824389e61f620fecd23043a1c0c16782c301d6075460483d9025106b601081ad00da006c1cf828e835b01b4691802107420e4c0d682450692348c13a801b220606f4121933103fa1f62147ca93058e0642146c371001d005e17082e3002e4ae2145c93d055e1f1a116c22d0d6d0a1e26b83f6850b4a0480f4023804614ba11cc023188902de05b8238834b008c0d24283816e250a13fc023273908ee011823a81bb008c06e4237804608da0d7c023035d061e011818682bf008c0af4279804609e20d6c023035909f605b885684f702dc15842758046254a136c023128d09a6011894c84c7008c4964257816e1852122c02310f9090e0118a968463008c45b422d8046230a115c0231165087601186b8841b02dc16e420b816e0a12103c0230c9d081605b8868840702dc34541fd80460d6a0f9c023041507c605b862682ff02dc0bf41ef816e17ca0f6c0b70b8d078e05b851083bf02dc28641db8046211a0e8c0231085071e0118a30838b008c52341bb8046290a0dcc02314a506c60118a488353) (ReplayFast.packedGroup 6 0xa9408d80f1208204bc0044003800a00ac6ac8551000a01d402d82cf00de01ac384802b1ab214ac88190d5000601e400f916d06920e4c5938b290caa11e408785f5165501be002910300a601f2015c0052206014c02d802b059e01bc03ec351167101be02d802b059e0014037853f02e601e6002916d152901be0028075000615d40298649207900ae00180050aea13a4881833721aa0df403a806b0e3e014c08c8175073e0e4c09681270a7e025c1a48697029a08fa001c0051b92150c001910321aa4324274871f00b6014c5dc801f22da463c1a483931b8e01bc0494003800a372403a806b00a600ac08c87030252150c0558bb9013a000a02dc00500ea01f403c809f073e016a03cc00500f2014c0dc853f038901f686a800480f3001403580c10056014c0dc81c50c9213ec80f903d0aea253a02dc01302f1001600f8d830162007c03e80790372016c0158005013e43d43f187850a7a02940ed81d10e1a004c0dd80d902d20e240ee85d5081a17ac309810300624774314928701fe1cac3b691a10e99029603c801f014a360c0dc40a5800a01e4058809f003e016c01581cb0376465c1c98133058a473418c407980b60b1c00f80a500f2360c5fd4079814a01e402a40b18116007a03cc01f011647341c980a5000a01e402d802b058e2af45f6853d0161029600f80a5011614ac00f8079000a2b34298853d1896314c34f90d68173022c05c40a5803e02940628d8300b60b3c59c40c5803e0294045805b018a0b3c54a40c5814a007c8cb800500b60a9403c802b01620b3c59440b1a19a1f943ff90b70fc61e140ec870d1e9236a44148ce123ba026407f8123257d029600f9197000a016c86687e50ffe360c8e6837d00f2016c6298c390d2e43e203fc35100fd01e60528021002602940bc80790162016c00291cd06fa0e8c1ca8ba723a22e62052c0a500f2016c002808b013e2af40ec91971596348c6c1806b15aa1a5c531837d075e0cdc1a48dd0814b01e400980a502f2022c04f40a5858e016a03cc38d018e03140528337030a01e400284f919d203340d74079818e0314052833700f200140eb805b005614eca0b87e50ffe0b1c67480cb01ca023c5f680cd87264732065cadd232e30dc0478c2e818f03140528337000a13e40eb805b005614eca0b87e50ffe061402a8ce9232e06bc1678b39011e2ca2062c07900260312052c07900260294062cb9700422b740ae40a5800a075c6c180a5019606e2052c079000a13e40eb805b005614eca0b87e50ffe1f9c4068185059e029459380b9804e1dfa052c351239a31441be80a5186e2b64072407d8726465c8e6805480f300140eb805b0056195427c88fa80b703f4009807d000a016c08c807907260e7c0938f3d025901e6002801300fa016c08c91cd00aa465c0938f3d011604b202dc0131b0601f2002c079024a016c19b8ce918ca031456780b9000a310c0d48d23075e01ac1c98c3b058e2fd40f0825112921e1440d808f189903161e3805a817306a40ea808b159d00160d480c7024a17d402d8337018a30ec05c9335159e33a463281950e0a00146188add01a5001634b8169074e0014188830d01aa44f2002c697074e0334002878d06164772062d19701a5016e02d80b9824a2ccc16781a880b70d4402d921f00262e8499a80b9159d016e02d8db9035201bc59940b9824a01ac38481a903aa016c6dc8c4d002620dc1d78ba118ca058c1c98c3b01c6018202dc0b9189900ee7ba8069016e0f2c02d803a8173348c06f8f7500d202dc2748125005606a403581531c92130433b88130f1e0ffc16383d317ea3dbc0b78f7880f3004c5d0400583aa0012015c15f0e1211d407e8053037201e40d881811aea00ac062809d89ea194c299848f021a491a03cc0fd0a0203f423190c880eb1c7c963406d81d60a7a031c8cb0331013e0178246808f10a402380492396407a023c04f013a011c21184290092472c11d845d00c6054c0ab817080c7015407b8078808f0124214842d0846013c00f8261013a01b4031823b02fe011c09e8a9d049201d49d580fc80db0f2c0348153047601b49408157016e2a740f38129033a03f204ec429085a372202fc04904050096071802520b2085200acd2323da257c2a98425084215242a7841d0d861b240c1942d030e07d40da801507ce135c05c805f0546027414480b102d6223a00ac6c30d7a152469191ed03060054210854f083a016c03281410a0e0fda00ac419002a19920c3c451163a4a8a0c1c421083a003a05cc28705fd01b603680b881a301b4068418180da08e20bfc06d034904a60368128803701b400d417580da06ca0b8c06d046d018e036806282df01b40c3416b80da08ca0afc06d04c90576036826c81fb01b407e414d80da13c209ec06d038104ee0368230827301b49d7412d80da2b42095c06d1865049e0368c3c818301b4060412580da3182020c06d008104760368c08823301b4634411380da2b0a085c06d127503d6036893e815701b462e402fa4d603d4033802f039a05440aa80aa81eb03d41a8916e81eb49ac0a88155016a019c1bd8011003e348c3a2812b0546438c32491ed0392042c21b8ecf22a102ae05a80ab07ed013e050804e81df1ddc11440ed863e005a075c0a1053503a6036837081cb01b407440d380da49140d440a185d2)))) (q (q (ReplayFast.packedGroup 6 0x4c002806e8027009c01080130012005c017881e802f004c0018235002d004e00c8013000500661d0803300324cf401c8002803300bc01280188067009c01980ad017a011c01d8429008e10b42bc83cb027a088201dc009040500ce0f5829d0796009c00d8005000600ec0128d2300a200cc12c88cf0efe1a74336826308ee088420d804a8077000c0f58039119e32ea01cc005229100ce0138054805b3cb404382671e5a0fc46e24027801207ac4554013800a07ac0fb8007005e004a00ec29d055604141564017800a0024559401385e2001600b800903d600143bb9103106e008499a8026800b005c002800900260124023802100aa465c076822f069232041014013802e00740098020803b005c00e8021075a00240f583930966008a00ec1eb0261004e00481eb0cf2004c6404017807200140f58009049e0924001803b008e00b400b8c85003a017a016c07700da00cc016403b83d602ec01cc00503d6002412782490c7a00e401d803d008e10a4216828500f500e600281eb0012093c124831f1b420134084803900ad00f600f81eb0012093c124831f04ba0a7415580a8800b0174010804f00b600bc319803d000a00248eb84b305c50176002803d00b607ac004820f24e2475c00f405b801207ac488805b00420014001805b002e019c012803d001201b412c8d830cb63c5202dc03d000a00240f5820f0492084402d8c810d46087a027c005075d00f602a803d009e009400481eb049221e405a404f83d60024001803d000a092443c8602807310f43124005800a00e46408367009e0784012810900120044491940d0169013e0028039007a015c027805480af41642cc8da104460174312404f801207ac124403d801207ac12780548073001401280092159004e01290ac800b00240098633000a06dc0ad40058026001401e834924e100160098633013600240f5824f0eee00140db8159004d004e0098019801207fa009c0131f9e006401c804f10f2503418f80db1b421ed2027c039001207ac02781471179013e48b8e8c807b0e4c00f40398012241a00cc00302223dfa004c06900ae01d401e8019001207ac13c86f100da02fc0518745012a041c69180390556013a034c0090006006442a40578032002400181eb05aa05441754019807e0064931806880330024001807900fa006417e80068033015c00c407d82ae01e600483ae80d300fc0344075801207ac05d40698012016e00180178242001a004c009002e00fc1e5800300d249ac0a88241016d005e0049263000607ac9d5805b0012005c03a8079085210b4142801b069a429c03dc303025101e602d81eb003e19e41a8834903d101d60ab805b80ea00240018069079602dc088803b9a4609da004c0130006005c0f5800902a2055c01d8d232756016c45e8bdd21c612ec76e405b801207ac0a8800302ae00ec06b805786a200a201dc0090296055c0a881eb003e00ec319876900ae082433c88ad24e20d3404a403b8012055c0a88013002e3f3c11388bc801307ac0048079028a007c02c8d230db200940018241007607c40098003002e07ac120817d00b501e6004807580de000a004c009007f00fc0bb40098012026c65d40098026000c00b806903d6131408880091c9202dc00f813f06963dec3ab87530f321fe403a829508563c6415f8617026901d633c8df71d66370c1dd406f83d605ec46940598de2069a00bcd23000608940f5800100b201ec01f818d0692496401081510692360c8cb8003002e1bec19793aa80c3236c0b3404180aa45b4691806100de0102030c07500aa033403c4041984a018402040799a4601840208079003d0106037804080f3015403c8c510e02000c8b6808b00c2309c08a8ac103aa0f641e140799a46302c0378c0722da0152020c041185901be020806100de022c5638055019a30341a883af06fa000c9c483c280df01840208013172901863898c5100a90106030804100260c5a020c061008201540458143019a000c0e384710bd10186030806f0116004c5c9406f80c201bc045817480df01e43f3880d00dd01e627e93d480df13f40308677066e4cd400f406183b21c1c0308ac5022611dc27e922300de1b7403c8539078501e63f287ff0e0e015481586b480c314f40ec870700aa000c03c8175239a0e4c08e85e901ce018203cc0030a7a076423b90cd26621f943ff838f0a7a1c1c35a86dd002601540378b93019a302a03ac013171d018e57d8d98804b009400f404b82da03a2012c0250096360c6918649008e05541d780cf2206054c0088091015e16ec02a80b905021bd2012cd831a4619240aa83af07260edc881801100ce41940a98003009602443bb80ef004e02e413180f301660094993404b801a012c0aa807500c6093402a4075801a0934980404b82aa012c03a800d24e6241c041806523ea17349ba84d7011a20ba03ac00d02aa16dc8b781bf009609340028d2304f6055400880fb23da082c9ac892f24fe0aac3a2406f89fa23ea035c1211dc5016e0e98eba808b086c074402b8c5e059c1778044801303747c0400580a604da001c00322da0012001c13b000a01d4029864900d6016c86a910306fa00ac6ac852b000603d4085811902ea1c0c1cf8393025a049c0ea916d06920e9c34b8169011e01843b980550256395c3ff80e10132) (q (ReplayFast.packedGroup 4 0x8340418301002d002602e9273239a005401b805d03f602840068d230522052405a804d005e021401584af001100ae36483ad039d00568e6803700ba00541ce823d24e607e40fd80a11a460a440a490e3009e10e40308d2321c649cc02280530aee4a3401981ce802b00dc02e9273000602840068d23049a00ac0208069087210cc00a864880d349cc691835d20fa09cc21b402b806e0174006824d24e6000c0fd8d2305220524041802a80c3348c32491ed0c96078c029863126b100de1a8805d001a00dc0b0405f8522003412680b523ea24bc1c98252806f0d4402e927300ba00341fc805d001a0934483834f014241f40fd806503f2173412b91cd001a241c83e84370aea47d426c834f0b9a135c01b835d0341006601d9353003101761a880031a4606ac31d405ba75612b417240498092003405a404180c2009405a401d803a010202bd1d700810016002807080ab0a9402a4051800a3b8a027c1170081013629280408097001407c4049800a19fa01ec92b008100ee4f28040807300143b84033854a04e2017c2a500e5009e0028884804300146cd40198572010200bc2ab0081004e0c48254801302d402283f6800b009c0098005004a00840048017015a040200bc02700260014012801100aa008400481eb053a096c0f640058006) (ReplayFast.packedGroup 3 0x54008800900aa007400b800502ca42f402687110031005e00a801d002e00440238679075a0d24011401da756000a00bc003002200240258039004e4eac85e8055007600f428080e8802b000c0088009001a055c04a815100520124021834900b50046028800d001243ac483805511960132004d1cd0012009400a807f002e00340fd80b5005a106c1489283014200441414017802a00240128005009205440a28003032600fc270926b1a46020488184ec802b0024012807f002a07ec941829100be01340c98300802b01fc0048015004a004402581930602013414a801c802b0194012801102a2051402c887303e2))) (q (ReplayFast.packedGroup 2 0x19c0258005000e015405384290846015c08f865a801f0004001806b000d00060048015000243ac148800f004a030c05a400f80020a4400490eb01420054137805501a20134024800f113223343178e7d0aea175401880131001000600a8009002e009402580050326238c000801b00aa008401a8018802f) (q (ReplayFast.packedGroup 1 0x18c033894080030024008800521d6003400080030112241c1fc800b00aa00ec02b803d01d2140406484a0800b0004001801100120a8c007802502a2) (ReplayFast.packedGroup 0 0x3e348c0a78009000a0004862858d014243ac0068025016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34412 : (runProg 6 (evenMask 217) (s34412,get4 s34412 0) p34412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h52 h58 h76 h88 h90 h96 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34412 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R (R Z7809 u52 52) u116 116),(R u1 Z4 1)⟩,⟨Z913,(R Z4770 u90 90),Z913,Z913⟩,⟨Z1871,Z5440,Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R Z6999 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4140,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1089 24),Z4892,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2065,(R Z5691 u106 106),Z2065,Z2065⟩,⟨Z3109,(R (R Z7172 u58 58) u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z415 1),(R Z4314 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1311 u58 58),Z5196,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u76 Z2275 76),Z6143,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3264,(R Z7382 u58 58),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z660 79),Z4504,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,(R Z5313 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2509 49),(R (R (R Z6703 u52 52) u116 116) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3579,(R (R Z7687 u58 58) u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R (R Z7832 u58 58) u118 118),(R u65 Z30 65)⟩,⟨Z967,Z4793,Z967,Z967⟩,⟨(R u102 Z1955 102),Z5499,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7036 u58 58) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R Z272 u38 38),Z4184,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1127 u118 118),Z5069,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2125,Z5827,Z2125,Z2125⟩,⟨(R u127 Z3154 127),(R Z7226 u58 58),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4366,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1371,Z5219,Z1371,Z1371⟩,⟨Z2342,(R (R Z6439 u52 52) u116 116),Z2342,Z2342⟩,⟨Z3318,(R (R Z7458 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z707,Z4648,Z707,Z707⟩,⟨(R u96 Z1541 96),(R Z5336 u90 90),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u113 Z2535 113),(R Z6762 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3652,(R (R Z7727 u52 52) u116 116),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R (R (R (R Z7852 u52 52) u58 58) u116 116) u118 118),(R u65 Z64 65)⟩,⟨Z1004,(R Z4813 u90 90),Z1004,Z1004⟩,⟨Z2001,(R Z5561 u90 90),Z2001,Z2001⟩,⟨Z2992,Z7101,Z2992,Z2992⟩⟩,⟨⟨Z294,Z4236,Z294,Z294⟩,⟨(R u24 Z1186 24),Z5098,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2154,(R Z5849 u106 106),Z2154,Z2154⟩,⟨Z3213,(R Z7264 u58 58),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z556 79),(R Z4412 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1415 u12 12) u32 32),Z5245,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R Z2370 u38 38),(R (R Z6560 u52 52) u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3454,(R Z7587 u58 58),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z734 15),Z4682,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5390 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2608 49),(R (R Z6845 u52 52) u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3703,Z7759,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,Z4846,Z1063,Z1063⟩,⟨Z2029,(R Z5581 u90 90),Z2029,Z2029⟩,⟨(R u127 Z3051 127),Z7147,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u24 Z356 24),Z4282,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1282 u90 90),Z5167,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2237,Z5869,Z2237,Z2237⟩,⟨(R u63 Z3239 63),(R (R (R Z7290 u52 52) u116 116) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4456,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1469,(R Z5296 u106 106),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6643 u52 52) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3521,(R (R Z7632 u58 58) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4721,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1812 u100 100),Z5413,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2743 113),Z6908,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3756,(R (R Z7784 u52 52) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R (R Z7817 u58 58) u118 118),(R u1 Z18 1)⟩,⟨Z922,(R Z4777 u106 106),Z922,Z922⟩,⟨(R Z1894 u38 38),Z5451,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),(R Z7007 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1093,Z4899,Z1093,Z1093⟩,⟨Z2076,Z5700,Z2076,Z2076⟩,⟨(R Z3121 u116 116),Z7189,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4322,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5203,Z1343,Z1343⟩,⟨Z2295,Z6195,Z2295,Z2295⟩,⟨(R u63 Z3269 63),(R Z7391 u58 58),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,(R Z4622 u106 106),Z689,Z689⟩,⟨Z1510,(R Z5320 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R (R (R Z6708 u52 52) u58 58) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3593,(R Z7696 u58 58),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3880,(R Z7836 u58 58),Z35⟩,⟨Z972,Z4797,Z972,Z972⟩,⟨(R u102 Z1963 102),Z5506,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2927 49),Z7047,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4192,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1155,Z5073,Z1155,Z1155⟩,⟨(R Z2133 u106 106),Z5833,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3175,(R Z7237 u58 58),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z496 76),(R Z4376 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1382,(R Z5223 u90 90),Z1382,Z1382⟩,⟨Z2347,(R (R Z6484 u52 52) u116 116),Z2347,Z2347⟩,⟨Z3326,Z7479,Z3326,Z3326⟩⟩,⟨⟨Z717,(R Z4656 u106 106),Z717,Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5340,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),Z6775,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3663,Z7736,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3996 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4820 u90 90),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2007,(R (R Z5566 u90 90) u106 106),Z2007,Z2007⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7115 u52 52) u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4244,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1194 24),(R Z5102 u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2209,Z5854,Z2209,Z2209⟩,⟨Z3222,(R (R Z7275 u52 52) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u76 Z595 76),(R Z4416 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5254,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u102 Z2382 102),Z6583,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3462,(R Z7596 u58 58),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5397 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6868 u58 58),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3716,(R (R Z7763 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,⟨Z1072,Z4877,Z1072,Z1072⟩,⟨(R u36 Z2037 36),(R Z5585 u90 90),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3062 127),(R Z7157 u58 58),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z375,Z4290,Z375,Z375⟩,⟨Z1287,(R Z5176 u106 106),Z1287,Z1287⟩,⟨Z2242,Z5995,Z2242,Z2242⟩,⟨(R u63 Z3247 63),Z7321,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4466,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,Z5301,Z1479,Z1479⟩,⟨Z2454,Z6659,Z2454,Z2454⟩,⟨Z3546,(R Z7651 u58 58),Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4726,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,Z5417,Z1817,Z1817⟩,⟨Z2755,(R Z6915 u118 118),Z2755,Z2755⟩,⟨Z3761,(R Z7789 u118 118),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R Z7822 u58 58),(R u65 Z22 65)⟩,⟨Z949,Z4782,Z949,Z949⟩,⟨(R u102 Z1900 102),Z5486,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2859,(R Z7020 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),Z4168,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1107,Z5057,Z1107,Z1107⟩,⟨Z2089,Z5705,Z2089,Z2089⟩,⟨(R u63 Z3125 63),(R (R Z7199 u52 52) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4344 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1351,Z5207,Z1351,Z1351⟩,⟨Z2319,(R (R Z6224 u52 52) u116 116),Z2319,Z2319⟩,⟨(R u127 Z3293 127),(R (R (R Z7396 u52 52) u58 58) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z694,Z4630,Z694,Z694⟩,⟨Z1520,Z5324,Z1520,Z1520⟩,⟨(R u113 Z2527 113),(R (R Z6745 u52 52) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3620,Z7713,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R (R Z7843 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z978,Z4801,Z978,Z978⟩,⟨(R u102 Z1972 102),(R Z5517 u90 90),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2946 113),(R Z7051 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z285,Z4202,Z285,Z285⟩,⟨Z1174,(R Z5081 u106 106),Z1174,Z1174⟩,⟨Z2138,(R Z5839 u106 106),Z2138,Z2138⟩,⟨(R Z3198 u58 58),Z7248,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4396 u90 90) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1390 u95 95),(R Z5230 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2352,(R (R Z6524 u52 52) u116 116),Z2352,Z2352⟩,⟨Z3380,(R (R (R Z7486 u52 52) u116 116) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R Z721 u80 80),(R Z4664 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5349,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2548 49),(R Z6791 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3670,Z7743,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z87,Z4004,Z87,Z87⟩,⟨Z1023,(R Z4824 u90 90),Z1023,Z1023⟩,⟨Z2015,(R (R Z5570 u90 90) u106 106),Z2015,Z2015⟩,⟨Z3018,(R Z7127 u58 58),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),Z4254,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u24 Z1203 24) u32 32),(R Z5112 u90 90),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2217,Z5859,Z2217,Z2217⟩,⟨(R Z3228 u118 118),Z7279,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u76 Z605 76),Z4424,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u96 (R u76 Z1437 76) 96),(R Z5285 u106 106),(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨(R u102 Z2389 102),(R Z6595 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3489,Z7608,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z755 79),Z4700,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5402 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2700,(R (R Z6878 u52 52) u116 116),Z2700,Z2700⟩,⟨Z3733,(R (R Z7768 u58 58) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4048,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u24 Z1077 24),(R Z4883 u106 106),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u36 Z2047 36),Z5639,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z3092 u52 52) u58 58),Z7163,(R (R Z3092 u52 52) u58 58),(R (R Z3092 u52 52) u58 58)⟩⟩,⟨⟨Z392,Z4298,Z392,Z392⟩,⟨Z1293,Z5185,Z1293,Z1293⟩,⟨(R u36 Z2247 36),(R (R Z6020 u52 52) u116 116),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3251 127),(R (R Z7350 u52 52) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4486 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,Z5305,Z1490,Z1490⟩,⟨Z2478,Z6675,Z2478,Z2478⟩,⟨Z3563,(R Z7672 u58 58),Z3563,Z3563⟩⟩,⟨⟨Z886,Z4752,Z886,Z886⟩,⟨(R u36 Z1823 36),(R (R Z5424 u90 90) u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2778 u38 38),Z6933,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3765,(R (R (R Z7794 u52 52) u116 116) u118 118),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7826 u58 58),(R u65 Z26 65)⟩,⟨Z960,Z4786,Z960,Z960⟩,⟨Z1923,(R Z5492 u106 106),Z1923,Z1923⟩,⟨(R Z2880 u52 52),(R Z7030 u58 58),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z258,Z4178,Z258,Z258⟩,⟨(R Z1123 u88 88),Z5061,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2108,(R Z5820 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3140 63),Z7218,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,Z4356,Z459,Z459⟩,⟨Z1363,Z5214,Z1363,Z1363⟩,⟨Z2331,(R (R Z6340 u52 52) u116 116),Z2331,Z2331⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7433 u58 58),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z702,Z4638,Z702,Z702⟩,⟨Z1534,(R Z5328 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2531 113),Z6754,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3639,(R Z7722 u58 58),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R (R (R Z7847 u52 52) u58 58) u116 116),(R u1 Z44 1)⟩,⟨(R u24 Z987 24),Z4809,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R u102 Z1976 102) u118 118),(R (R Z5525 u90 90) u106 106),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u113 Z2955 113),(R Z7080 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4222,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5086,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2145,(R Z5844 u106 106),Z2145,Z2145⟩,⟨(R Z3202 u58 58),(R (R Z7254 u52 52) u116 116),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4408 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1396,(R Z5234 u90 90),Z1396,Z1396⟩,⟨Z2360,Z6543,Z2360,Z2360⟩,⟨Z3418,(R (R Z7575 u52 52) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z728 15),Z4674,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1659,Z5359,Z1659,Z1659⟩,⟨(R u113 Z2577 113),(R (R Z6826 u52 52) u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3684,Z7754,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4024 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1051,Z4835,Z1051,Z1051⟩,⟨Z2024,(R Z5575 u90 90),Z2024,Z2024⟩,⟨(R u63 Z3036 63),(R Z7136 u58 58),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4262,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1259,Z5125,Z1259,Z1259⟩,⟨Z2224,Z5863,Z2224,Z2224⟩,⟨(R u63 Z3234 63),(R Z7285 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4444 u106 106),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1447,Z5290,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6620 u52 52) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3496,(R Z7626 u58 58),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z767 15),Z4710,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1773 36),Z5408,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2717 49),(R Z6900 u58 58),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3741,(R (R Z7779 u52 52) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4130,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1083,(R Z4887 u106 106),Z1083,Z1083⟩,⟨(R u102 Z2058 102),Z5681,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z3096 u52 52),(R (R Z7167 u52 52) u116 116),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4306,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1300,Z5190,Z1300,Z1300⟩,⟨Z2254,Z6119,Z2254,Z2254⟩,⟨(R u127 Z3257 127),(R (R Z7367 u52 52) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4494,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1497 u95 95),Z5309,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2502 u80 80),(R (R Z6691 u52 52) u116 116),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3572,(R (R Z7682 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z902,Z4765,Z902,Z902⟩,⟨(R u36 Z1831 36),(R Z5429 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2823 63),Z6987,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3813,(R (R Z7800 u52 52) u116 116),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R Z7811 u58 58),(R u1 Z8 1)⟩,⟨(R Z914 u90 90),Z4771,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1886,Z5442,Z1886,Z1886⟩,⟨(R u127 Z2841 127),(R Z7000 u58 58),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4142,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1090 24),Z4894,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u102 Z2070 102),Z5694,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3110,Z7179,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z426 1),(R Z4316 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1313 u58 58),Z5200,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u76 Z2278 76),(R (R Z6159 u52 52) u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3265 63),(R (R Z7385 u52 52) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z669,Z4508,Z669,Z669⟩,⟨Z1507,Z5314,Z1507,Z1507⟩,⟨(R u49 Z2510 49),(R (R (R Z6704 u52 52) u116 116) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3585,Z7688,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,Z7833,(R u65 Z31 65)⟩,⟨Z969,Z4794,Z969,Z969⟩,⟨(R u102 Z1957 102),Z5503,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2910 u88 88) u116 116),Z7038,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R Z273 u38 38),Z4186,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5070,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2128,Z5828,Z2128,Z2128⟩,⟨(R u127 Z3162 127),Z7231,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4368,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1375,Z5220,Z1375,Z1375⟩,⟨Z2343,(R (R Z6440 u52 52) u116 116),Z2343,Z2343⟩,⟨Z3320,(R Z7460 u58 58),Z3320,Z3320⟩⟩,⟨⟨Z714,(R Z4650 u106 106),Z714,Z714⟩,⟨(R u96 Z1542 96),(R Z5337 u90 90),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2536 113),(R Z6763 u58 58),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3656,(R Z7729 u58 58),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3993 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1010,(R Z4814 u90 90),Z1010,Z1010⟩,⟨Z2002,(R Z5562 u90 90),Z2002,Z2002⟩,⟨Z3002,(R (R Z7104 u52 52) u116 116),Z3002,Z3002⟩⟩,⟨⟨Z300,Z4238,Z300,Z300⟩,⟨(R u24 Z1188 24),Z5099,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2159 u58 58),(R Z5850 u106 106),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3215,Z7267,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),(R Z4413 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1418 u12 12),Z5246,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u102 Z2376 102),(R Z6563 u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3456,Z7588,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z735 15),Z4684,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5393,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6847 u58 58),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3708,(R (R Z7760 u52 52) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4034,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1065,Z4847,Z1065,Z1065⟩,⟨Z2030,(R Z5582 u90 90),Z2030,Z2030⟩,⟨(R u127 Z3056 127),(R Z7151 u58 58),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4284,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1283 u90 90),Z5168,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2238,Z5870,Z2238,Z2238⟩,⟨(R u63 Z3240 63),(R (R (R Z7291 u52 52) u58 58) u116 116),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z618,Z4458,Z618,Z618⟩,⟨Z1470,(R Z5297 u106 106),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6644 u52 52) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3524,(R (R Z7640 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4722,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1813 u100 100),Z5414,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2744 113),Z6910,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3758,(R Z7786 u58 58),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,Z7818,(R u65 Z19 65)⟩,⟨Z940,Z4778,Z940,Z940⟩,⟨(R Z1896 u38 38),Z5452,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2850 127),(R Z7008 u58 58),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4162 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1094,Z4900,Z1094,Z1094⟩,⟨(R Z2081 u100 100),Z5702,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3122 u116 116),Z7190,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4324,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1344,Z5204,Z1344,Z1344⟩,⟨Z2300,Z6203,Z2300,Z2300⟩,⟨(R u63 Z3270 63),(R (R Z7392 u52 52) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z690,(R Z4624 u106 106),Z690,Z690⟩,⟨Z1517,Z5321,Z1517,Z1517⟩,⟨(R u49 Z2524 49),(R (R Z6728 u52 52) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3595,(R (R Z7702 u52 52) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R (R Z7837 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z973,Z4798,Z973,Z973⟩,⟨(R u102 Z1965 102),Z5507,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2932 49),Z7048,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4194,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1167,(R Z5074 u90 90),Z1167,Z1167⟩,⟨(R Z2134 u106 106),Z5834,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3177,Z7243,Z3177,Z3177⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4390 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1383,(R Z5227 u90 90),Z1383,Z1383⟩,⟨Z2348,Z6503,Z2348,Z2348⟩,⟨Z3372,(R Z7481 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R Z718 u80 80),(R Z4658 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5345 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z6776 u52 52) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3665,Z7737,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1020 u116 116),(R Z4821 u90 90),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2009,(R (R Z5567 u90 90) u106 106),Z2009,Z2009⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7117 u58 58),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4248,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1195 24),(R Z5103 u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2211,Z5855,Z2211,Z2211⟩,⟨(R Z3224 u118 118),(R Z7276 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4418 u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u96 Z1427 96),Z5255,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u102 Z2383 102),Z6587,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3465,Z7601,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),Z4694,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,(R Z5399 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R (R Z6871 u52 52) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3718,(R Z7765 u58 58),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4042,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨Z1074,Z4879,Z1074,Z1074⟩,⟨Z2038,(R Z5586 u90 90),Z2038,Z2038⟩,⟨(R u127 Z3063 127),Z7158,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z380,Z4292,Z380,Z380⟩,⟨Z1289,Z5179,Z1289,Z1289⟩,⟨Z2243,Z6011,Z2243,Z2243⟩,⟨(R u127 Z3248 127),(R (R Z7329 u52 52) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4468,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,Z5302,Z1481,Z1481⟩,⟨Z2475,(R (R Z6663 u52 52) u116 116),Z2475,Z2475⟩,⟨Z3547,(R (R Z7657 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z864,Z4728,Z864,Z864⟩,⟨(R u36 Z1819 36),(R Z5418 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2764,(R Z6916 u58 58),Z2764,Z2764⟩,⟨Z3762,(R Z7790 u58 58),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,Z7823,(R u65 Z23 65)⟩,⟨Z950,Z4783,Z950,Z950⟩,⟨(R u102 Z1901 102),Z5487,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u24 Z2863 24),(R Z7026 u58 58),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z239 65),Z4170,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1108,Z5058,Z1108,Z1108⟩,⟨Z2090,(R Z5817 u106 106),Z2090,Z2090⟩,⟨(R u63 Z3126 63),(R Z7200 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4348,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,(R Z5208 u90 90),Z1355,Z1355⟩,⟨Z2326,(R (R Z6283 u52 52) u116 116),Z2326,Z2326⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7411,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z695,Z4632,Z695,Z695⟩,⟨(R u96 Z1528 96),Z5325,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u113 Z2528 113),(R Z6747 u58 58),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3632,(R (R Z7715 u52 52) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R Z7844 u118 118),(R u1 Z41 1)⟩,⟨(R u24 Z981 24),Z4805,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5518 u90 90),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u113 Z2947 113),(R Z7052 u58 58),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4204,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5083,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2140,(R Z5840 u106 106),Z2140,Z2140⟩,⟨(R Z3199 u58 58),Z7251,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4398 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1392 u95 95),(R Z5231 u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2354,(R Z6527 u118 118),Z2354,Z2354⟩,⟨Z3393,(R (R Z7488 u58 58) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R Z723 u80 80),(R Z4668 u106 106),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5350,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u49 Z2551 49),(R Z6792 u58 58),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3680,Z7744,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1025,(R Z4825 u90 90),Z1025,Z1025⟩,⟨Z2016,(R (R Z5571 u90 90) u106 106),Z2016,Z2016⟩,⟨(R u63 Z3024 63),Z7132,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4256,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,(R Z5113 u90 90),Z1235,Z1235⟩,⟨Z2218,Z5860,Z2218,Z2218⟩,⟨(R Z3229 u118 118),(R Z7282 u58 58),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u76 Z606 76),Z4438,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u96 Z1438 96),Z5286,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u102 Z2394 102),Z6607,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3491,(R (R Z7615 u52 52) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4704,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1765,Z5404,Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R (R (R Z6881 u52 52) u116 116) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3735,Z7771,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4122,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1079 24),(R Z4884 u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u36 Z2048 36),Z5640,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z3093 u52 52) u58 58),(R (R Z7164 u52 52) u116 116),(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4300,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1294,Z5187,Z1294,Z1294⟩,⟨Z2248,(R (R Z6091 u52 52) u116 116),Z2248,Z2248⟩,⟨(R u127 Z3253 127),(R Z7352 u58 58),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4488 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1494 u95 95),Z5306,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2479,(R (R Z6679 u52 52) u116 116),Z2479,Z2479⟩,⟨Z3564,(R Z7677 u58 58),Z3564,Z3564⟩⟩,⟨⟨Z887,Z4753,Z887,Z887⟩,⟨(R u36 Z1825 36),(R Z5425 u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2806,Z6939,Z2806,Z2806⟩,⟨Z3769,(R (R (R Z7795 u52 52) u58 58) u116 116),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R (R Z7827 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z964,Z4787,Z964,Z964⟩,⟨(R u102 Z1951 102),(R Z5493 u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z7033 u58 58),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨Z261,Z4180,Z261,Z261⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5066 u106 106),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2109,Z5823,Z2109,Z2109⟩,⟨(R u127 Z3151 127),Z7220,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z466,Z4360,Z466,Z466⟩,⟨Z1364,(R Z5215 u106 106),Z1364,Z1364⟩,⟨Z2338,Z6407,Z2338,Z2338⟩,⟨(R u127 Z3298 127),(R (R Z7441 u52 52) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z703,Z4640,Z703,Z703⟩,⟨Z1535,(R Z5332 u90 90),Z1535,Z1535⟩,⟨(R u113 Z2532 113),Z6755,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3641,(R (R Z7724 u52 52) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3984,(R (R Z7848 u58 58) u118 118),(R u1 Z45 1)⟩,⟨(R Z994 u52 52),Z4810,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1977,(R Z5528 u90 90),Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R Z7081 u58 58),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4224,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1181 u95 95),Z5087,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2147,(R Z5845 u106 106),Z2147,Z2147⟩,⟨(R Z3203 u58 58),(R Z7256 u58 58),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4409 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1398,Z5235,Z1398,Z1398⟩,⟨Z2361,Z6547,Z2361,Z2361⟩,⟨Z3420,(R Z7576 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z730 15),Z4676,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5360,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z6828 u58 58),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3686,Z7755,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1052,Z4836,Z1052,Z1052⟩,⟨Z2025,(R Z5577 u90 90),Z2025,Z2025⟩,⟨(R u63 Z3037 63),Z7141,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4264,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1260,Z5134,Z1260,Z1260⟩,⟨Z2229,Z5864,Z2229,Z2229⟩,⟨(R u63 Z3235 63),(R Z7286 u58 58),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4448,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1452,(R Z5293 u106 106),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6631,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3498,(R (R Z7627 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4712,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,Z5410,Z1791,Z1791⟩,⟨(R u49 Z2719 49),Z6901,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3742,(R Z7781 u58 58),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4132,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1086,(R Z4888 u106 106),Z1086,Z1086⟩,⟨(R u102 Z2059 102),Z5683,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z3097 u52 52) u58 58),(R Z7169 u58 58),(R (R Z3097 u52 52) u58 58),(R (R Z3097 u52 52) u58 58)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4308,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1302,Z5193,Z1302,Z1302⟩,⟨(R u36 Z2256 36),Z6127,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3258 127),(R Z7369 u58 58),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4496,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1499 u95 95),Z5310,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2503 u80 80),(R (R Z6692 u52 52) u116 116),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3574,(R Z7684 u58 58),Z3574,Z3574⟩⟩,⟨⟨Z903,Z4766,Z903,Z903⟩,⟨(R u36 Z1833 36),(R Z5430 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2826 63),(R (R Z6989 u52 52) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3816,(R Z7802 u58 58),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R Z7814 u58 58),(R u1 Z9 1)⟩,⟨(R Z915 u90 90),Z4772,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1892 u38 38),(R Z5447 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),Z7004,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4144,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1091 24),Z4896,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u102 Z2071 102),Z5695,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3113,(R (R Z7185 u52 52) u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z434 65),Z4318,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1314 u58 58),(R Z5201 u106 106),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u76 Z2287 76),(R (R Z6160 u52 52) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3266 63),(R Z7387 u58 58),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,Z4510,Z671,Z671⟩,⟨Z1508,Z5315,Z1508,Z1508⟩,⟨(R u49 Z2511 49),(R (R (R Z6705 u52 52) u58 58) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3589,Z7691,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R (R Z7834 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z970,Z4795,Z970,Z970⟩,⟨(R u102 Z1959 102),Z5504,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7043,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z275,Z4188,Z275,Z275⟩,⟨Z1129,Z5071,Z1129,Z1129⟩,⟨(R Z2130 u106 106),Z5831,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3164 127),(R (R Z7235 u52 52) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z484,(R Z4372 u90 90),Z484,Z484⟩,⟨Z1376,Z5221,Z1376,Z1376⟩,⟨Z2344,Z6476,Z2344,Z2344⟩,⟨Z3324,(R (R Z7471 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z715,(R Z4652 u106 106),Z715,Z715⟩,⟨(R Z1551 u90 90),(R Z5338 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2537 113),Z6769,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3658,(R (R (R Z7730 u52 52) u116 116) u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3994 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1017 u88 88),(R Z4818 u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2004,(R Z5563 u90 90),Z2004,Z2004⟩,⟨(R Z3012 u106 106),(R Z7106 u58 58),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4240,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1189 24),Z5100,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2191,(R Z5851 u106 106),Z2191,Z2191⟩,⟨Z3216,(R (R Z7269 u52 52) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u76 Z593 76),(R Z4414 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1420 u12 12) u32 32),(R Z5251 u106 106),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2377,Z6571,Z2377,Z2377⟩,⟨Z3458,Z7591,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z741 15),Z4688,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5394,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z6853 u52 52) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3710,(R Z7761 u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1070,Z4848,Z1070,Z1070⟩,⟨(R u36 Z2035 36),(R Z5583 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z3057 127),Z7153,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z366,(R Z4286 u106 106),Z366,Z366⟩,⟨(R Z1285 u90 90),(R Z5174 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2240,(R (R Z5942 u52 52) u116 116),Z2240,Z2240⟩,⟨(R u63 Z3242 63),(R (R Z7292 u58 58) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4460,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1471,Z5299,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6649 u58 58),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3536,(R Z7642 u58 58),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4723,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1814 u100 100),Z5415,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2745 113),Z6912,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3759,Z7787,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,Z7819,(R u65 Z20 65)⟩,⟨Z943,Z4780,Z943,Z943⟩,⟨Z1897,Z5453,Z1897,Z1897⟩,⟨(R u127 Z2852 127),Z7017,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4164 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z4901,Z1095,Z1095⟩,⟨Z2083,Z5703,Z2083,Z2083⟩,⟨(R Z3123 u116 116),Z7195,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4340,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,Z5205,Z1345,Z1345⟩,⟨Z2312,Z6220,Z2312,Z2312⟩,⟨(R u63 Z3272 63),(R Z7394 u58 58),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z691,Z4626,Z691,Z691⟩,⟨Z1518,Z5322,Z1518,Z1518⟩,⟨(R u113 Z2525 113),(R Z6730 u58 58),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3596,Z7707,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R Z7839 u58 58),(R u1 Z38 1)⟩,⟨(R u24 Z975 24),(R Z4799 u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1968 102),Z5508,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2940 113),Z7049,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4198 u90 90),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1168,Z5075,Z1168,Z1168⟩,⟨Z2135,Z5835,Z2135,Z2135⟩,⟨Z3185,(R (R Z7245 u52 52) u116 116),Z3185,Z3185⟩⟩,⟨⟨Z512,(R Z4392 u90 90),Z512,Z512⟩,⟨(R Z1388 u95 95),(R (R Z5228 u90 90) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2349,Z6515,Z2349,Z2349⟩,⟨Z3375,(R Z7482 u58 58),Z3375,Z3375⟩⟩,⟨⟨(R Z719 u80 80),(R Z4660 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u96 Z1645 96),Z5346,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2541,(R Z6778 u58 58),Z2541,Z2541⟩,⟨Z3666,(R (R Z7738 u52 52) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4822 u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2010,(R (R Z5568 u90 90) u106 106),Z2010,Z2010⟩,⟨(R (R Z3016 u90 90) u106 106),Z7122,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4250,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1198 24),(R (R Z5108 u90 90) u106 106),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2212,Z5857,Z2212,Z2212⟩,⟨(R Z3225 u118 118),(R Z7277 u58 58),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4420 u90 90),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u76 Z1428 76),Z5256,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2384,(R (R Z6591 u52 52) u116 116),Z2384,Z2384⟩,⟨Z3467,(R (R Z7602 u52 52) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z751 79),Z4696,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1726 36),(R Z5400 u106 106),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2636 113),(R Z6873 u58 58),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3719,(R (R (R Z7766 u52 52) u116 116) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4044,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1075,Z4880,Z1075,Z1075⟩,⟨Z2039,(R Z5635 u106 106),Z2039,Z2039⟩,⟨Z3068,(R Z7161 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z383,Z4294,Z383,Z383⟩,⟨Z1290,Z5180,Z1290,Z1290⟩,⟨(R u36 Z2244 36),Z6015,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3249 127),(R Z7331 u58 58),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4482,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1482,Z5303,Z1482,Z1482⟩,⟨Z2476,(R (R Z6664 u52 52) u116 116),Z2476,Z2476⟩,⟨Z3553,Z7668,Z3553,Z3553⟩⟩,⟨⟨Z875,Z4732,Z875,Z875⟩,⟨(R u36 Z1820 36),(R Z5419 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2768,(R (R Z6929 u52 52) u116 116),Z2768,Z2768⟩,⟨Z3763,(R (R Z7791 u52 52) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R (R Z7824 u52 52) u116 116),(R u65 Z24 65)⟩,⟨Z951,Z4784,Z951,Z951⟩,⟨(R u102 Z1906 102),(R Z5490 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u24 Z2874 24),(R (R Z7028 u52 52) u116 116),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z244,Z4172,Z244,Z244⟩,⟨Z1110,(R Z5059 u90 90),Z1110,Z1110⟩,⟨Z2095,(R Z5818 u106 106),Z2095,Z2095⟩,⟨(R u63 Z3127 63),(R Z7201 u58 58),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4352,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,Z5209,Z1357,Z1357⟩,⟨Z2327,(R (R Z6284 u52 52) u116 116),Z2327,Z2327⟩,⟨(R u127 Z3295 127),(R Z7421 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z696,Z4634,Z696,Z696⟩,⟨(R u96 Z1529 96),Z5326,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2529 113),Z6749,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3635,(R Z7717 u58 58),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3978,(R Z7845 u58 58),(R u1 Z42 1)⟩,⟨(R u24 Z982 24),(R Z4806 u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5519 u90 90),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u113 Z2952 113),(R (R Z7065 u52 52) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z287,Z4206,Z287,Z287⟩,⟨(R (R Z1177 u88 88) u95 95),Z5084,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2141,(R Z5841 u106 106),Z2141,Z2141⟩,⟨(R Z3200 u58 58),Z7252,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4400 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1393 u95 95),(R Z5232 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2355,Z6535,Z2355,Z2355⟩,⟨Z3395,Z7567,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z726 15),(R Z4670 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z5351,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2575 113),(R (R Z6815 u52 52) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3682,(R Z7747 u58 58),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1046,(R Z4831 u106 106),Z1046,Z1046⟩,⟨Z2019,(R Z5573 u90 90),Z2019,Z2019⟩,⟨(R u63 Z3025 63),(R (R Z7134 u52 52) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4258 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1236,(R Z5114 u90 90),Z1236,Z1236⟩,⟨Z2219,Z5861,Z2219,Z2219⟩,⟨(R u63 Z3232 63),Z7283,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z607 76),Z4440,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5288,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R Z2397 u106 106),Z6611,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3493,(R Z7617 u58 58),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z760 15),Z4706,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1770 36),Z5405,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2707 49),(R (R (R Z6882 u52 52) u58 58) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3737,Z7777,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4124,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1080 24),(R Z4885 u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u36 Z2049 36),Z5647,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z3094 u58 58),(R Z7165 u118 118),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R Z401 u80 80),Z4302,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1296,Z5188,Z1296,Z1296⟩,⟨(R u36 Z2250 36),(R (R Z6092 u52 52) u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3254 127),(R (R Z7359 u52 52) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4490,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1495 u95 95),Z5307,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2491,(R (R Z6680 u52 52) u116 116),Z2491,Z2491⟩,⟨Z3566,(R (R Z7679 u52 52) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z888,(R Z4754 u90 90),Z888,Z888⟩,⟨(R u36 Z1827 36),(R Z5427 u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u63 Z2814 63),(R Z6944 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3773,(R (R Z7796 u58 58) u118 118),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R (R (R Z7830 u52 52) u116 116) u118 118),(R u65 Z28 65)⟩,⟨Z965,Z4791,Z965,Z965⟩,⟨(R u102 Z1952 102),Z5497,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z7034 u52 52) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z270 u38 38),Z4181,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5067,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2121,Z5824,Z2121,Z2121⟩,⟨(R u127 Z3152 127),Z7221,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z478,Z4362,Z478,Z478⟩,⟨Z1366,Z5216,Z1366,Z1366⟩,⟨Z2339,Z6411,Z2339,Z2339⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7442 u118 118),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z704,Z4644,Z704,Z704⟩,⟨Z1536,(R (R Z5333 u90 90) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2533 113),Z6759,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3642,(R Z7725 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3986,(R (R (R Z7850 u52 52) u58 58) u116 116),(R u65 Z62 65)⟩,⟨Z998,Z4811,Z998,Z998⟩,⟨Z1978,(R Z5529 u90 90),Z1978,Z1978⟩,⟨(R u113 Z2958 113),Z7098,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4228 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1183 24),(R Z5088 u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2149,(R Z5847 u106 106),Z2149,Z2149⟩,⟨Z3209,Z7260,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),(R Z4410 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1403,Z5243,Z1403,Z1403⟩,⟨Z2364,Z6553,Z2364,Z2364⟩,⟨Z3451,(R Z7577 u58 58),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z731 15),Z4678,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5361,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R (R Z6836 u52 52) u116 116),Z2594,Z2594⟩,⟨Z3697,(R Z7757 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1053,(R Z4842 u106 106),Z1053,Z1053⟩,⟨Z2027,(R Z5578 u90 90),Z2027,Z2027⟩,⟨(R u127 Z3049 127),(R (R Z7142 u52 52) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z349,Z4266,Z349,Z349⟩,⟨Z1273,Z5136,Z1273,Z1273⟩,⟨Z2230,Z5865,Z2230,Z2230⟩,⟨(R u63 Z3237 63),(R (R Z7287 u52 52) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4450,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1465,(R Z5294 u106 106),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6633,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3510,(R Z7629 u58 58),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4716,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,Z5411,Z1808,Z1808⟩,⟨(R u113 Z2738 113),Z6902,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3746,Z7782,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4136 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1087 24),Z4889,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u102 Z2060 102),(R Z5689 u106 106),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3100,(R (R (R Z7170 u52 52) u116 116) u118 118),Z3100,Z3100⟩⟩,⟨⟨Z406,Z4310,Z406,Z406⟩,⟨Z1305,(R Z5194 u90 90),Z1305,Z1305⟩,⟨(R u36 Z2259 36),Z6131,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3260 127),(R (R Z7374 u52 52) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4500,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,Z5311,Z1500,Z1500⟩,⟨(R Z2504 u80 80),(R Z6695 u118 118),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3575,(R (R (R Z7685 u52 52) u116 116) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R Z911 u90 90),Z4768,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u36 Z1836 36),(R Z5436 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u127 Z2834 127),(R Z6991 u58 58),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3817,Z7803,Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R (R (R Z7816 u52 52) u58 58) u116 116),(R u1 Z12 1)⟩,⟨Z917,Z4776,Z917,Z917⟩,⟨(R Z1893 u38 38),Z5450,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2847 127),(R (R Z7006 u52 52) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4158,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1092 24),Z4898,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u102 Z2072 102),Z5698,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z3118 u116 116),(R Z7187 u58 58),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4320,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z5202,Z1341,Z1341⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6163 u118 118),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u63 Z3267 63),(R (R Z7389 u52 52) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z688,Z4512,Z688,Z688⟩,⟨Z1509,Z5319,Z1509,Z1509⟩,⟨(R u49 Z2514 49),(R (R (R Z6707 u52 52) u58 58) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3591,(R (R Z7694 u52 52) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R Z7835 u118 118),(R u65 Z34 65)⟩,⟨(R u24 Z971 24),Z4796,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1961 102),Z5505,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2912,Z7046,Z2912,Z2912⟩⟩,⟨⟨Z276,Z4190,Z276,Z276⟩,⟨(R u24 Z1130 24),Z5072,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2131 u106 106),Z5832,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3166 127),(R Z7236 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4374 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1381,(R Z5222 u90 90),Z1381,Z1381⟩,⟨Z2345,(R (R Z6483 u52 52) u116 116),Z2345,Z2345⟩,⟨Z3325,(R Z7472 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z716,(R Z4654 u106 106),Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5339 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6774,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3661,(R (R (R Z7731 u52 52) u58 58) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3995 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z4819 u90 90) u106 106),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2006,(R Z5564 u90 90),Z2006,Z2006⟩,⟨(R Z3013 u90 90),Z7111,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),Z4242,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1192 24),Z5101,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2192,Z5853,Z2192,Z2192⟩,⟨Z3219,Z7273,Z3219,Z3219⟩⟩,⟨⟨(R u76 Z594 76),(R Z4415 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u96 Z1425 96),Z5252,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2378,Z6575,Z2378,Z2378⟩,⟨Z3460,(R (R Z7594 u52 52) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),Z4690,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5395,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z6866 u52 52) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3713,(R Z7762 u58 58),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z139,Z4038,Z139,Z139⟩,⟨Z1071,(R Z4876 u106 106),Z1071,Z1071⟩,⟨(R u36 Z2036 36),(R Z5584 u90 90),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3061 127),(R (R Z7155 u52 52) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4288 u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1286 u90 90),(R Z5175 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2241,Z5991,Z2241,Z2241⟩,⟨(R u63 Z3244 63),(R (R Z7304 u52 52) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4464,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1478,Z5300,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6655,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3545,(R (R Z7649 u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4724,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u100 100),Z5416,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2750 u118 118),(R (R Z6914 u52 52) u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3760,(R (R Z7788 u52 52) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R (R Z7820 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z948,Z4781,Z948,Z948⟩,⟨(R u102 Z1899 102),Z5484,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,(R (R Z7019 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z4166,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,Z4902,Z1096,Z1096⟩,⟨Z2084,Z5704,Z2084,Z2084⟩,⟨Z3124,Z7197,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R Z4342 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,Z5206,Z1350,Z1350⟩,⟨Z2318,(R (R Z6223 u52 52) u116 116),Z2318,Z2318⟩,⟨(R u127 Z3292 127),(R (R (R Z7395 u52 52) u116 116) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z692,Z4628,Z692,Z692⟩,⟨Z1519,Z5323,Z1519,Z1519⟩,⟨(R u113 Z2526 113),Z6731,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3613,(R (R Z7709 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R (R (R Z7841 u52 52) u58 58) u116 116),(R u1 Z39 1)⟩,⟨(R u24 Z976 24),Z4800,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5509 u90 90),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u113 Z2943 113),(R (R Z7050 u52 52) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z284,(R Z4200 u90 90),Z284,Z284⟩,⟨Z1171,Z5076,Z1171,Z1171⟩,⟨Z2137,(R Z5838 u106 106),Z2137,Z2137⟩,⟨Z3197,(R Z7247 u58 58),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4394 u90 90) u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1389 u95 95),(R Z5229 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2351,(R (R Z6523 u52 52) u116 116),Z2351,Z2351⟩,⟨Z3378,(R Z7485 u58 58),Z3378,Z3378⟩⟩,⟨⟨(R Z720 u80 80),(R Z4662 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z5348,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2547 49),(R (R Z6790 u52 52) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3668,(R Z7740 u58 58),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z4823 u90 90),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2013,(R (R Z5569 u90 90) u106 106),Z2013,Z2013⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7125 u52 52) u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4252,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1201 24),(R Z5111 u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2214,Z5858,Z2214,Z2214⟩,⟨(R Z3227 u118 118),Z7278,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u76 Z601 76),Z4422,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u76 Z1430 76),Z5257,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u102 Z2388 102),(R (R Z6592 u52 52) u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3488,(R Z7604 u58 58),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z753 79),Z4698,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1737 u38 38),(R Z5401 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2645 u116 116),(R (R Z6875 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3722,(R (R (R Z7767 u52 52) u58 58) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4046,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1076,Z4881,Z1076,Z1076⟩,⟨Z2040,(R Z5636 u106 106),Z2040,Z2040⟩,⟨Z3071,(R Z7162 u58 58),Z3071,Z3071⟩⟩,⟨⟨Z386,Z4296,Z386,Z386⟩,⟨Z1291,Z5183,Z1291,Z1291⟩,⟨Z2245,(R (R Z6019 u52 52) u116 116),Z2245,Z2245⟩,⟨(R u127 Z3250 127),(R (R Z7340 u52 52) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4484,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1483,Z5304,Z1483,Z1483⟩,⟨Z2477,(R Z6667 u118 118),Z2477,Z2477⟩,⟨Z3560,(R (R Z7670 u52 52) u116 116),Z3560,Z3560⟩⟩,⟨⟨Z885,Z4751,Z885,Z885⟩,⟨(R u36 Z1822 36),(R Z5423 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2776 u38 38),(R Z6930 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3764,(R Z7793 u58 58),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R Z7825 u118 118),(R u65 Z25 65)⟩,⟨Z952,(R Z4785 u90 90),Z952,Z952⟩,⟨Z1911,(R Z5491 u106 106),Z1911,Z1911⟩,⟨(R u24 Z2875 24),(R Z7029 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z247,Z4176,Z247,Z247⟩,⟨Z1119,Z5060,Z1119,Z1119⟩,⟨Z2105,(R Z5819 u106 106),Z2105,Z2105⟩,⟨(R u63 Z3128 63),Z7215,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,Z4354,Z455,Z455⟩,⟨Z1362,Z5210,Z1362,Z1362⟩,⟨Z2328,Z6311,Z2328,Z2328⟩,⟨(R u127 Z3296 127),(R Z7432 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z697,Z4636,Z697,Z697⟩,⟨(R u96 Z1530 96),(R Z5327 u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2530 113),Z6752,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3637,(R (R Z7720 u52 52) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3980,(R (R (R Z7846 u52 52) u116 116) u118 118),(R u1 Z43 1)⟩,⟨Z984,Z4807,Z984,Z984⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5520 u90 90),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u113 Z2953 113),(R Z7067 u58 58),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4208,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5085,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2143,(R Z5843 u106 106),Z2143,Z2143⟩,⟨Z3201,Z7253,Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4404 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1394,(R Z5233 u90 90),Z1394,Z1394⟩,⟨Z2358,Z6539,Z2358,Z2358⟩,⟨Z3417,Z7571,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z727 15),(R Z4672 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R Z5356 u106 106),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2576 113),(R Z6817 u58 58),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3683,(R (R Z7751 u52 52) u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4022 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1048,Z4832,Z1048,Z1048⟩,⟨Z2022,(R Z5574 u90 90),Z2022,Z2022⟩,⟨(R u63 Z3031 63),(R Z7135 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4260 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1242,(R Z5120 u106 106),Z1242,Z1242⟩,⟨Z2223,Z5862,Z2223,Z2223⟩,⟨(R u63 Z3233 63),(R (R Z7284 u52 52) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4442 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u76 Z1440 76),Z5289,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2401,(R (R Z6619 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3495,(R (R Z7624 u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z762 15),Z4708,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1771 36),Z5406,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2712 49),Z6891,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3739,Z7778,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4128,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1082,(R Z4886 u106 106),Z1082,Z1082⟩,⟨Z2050,Z5650,Z2050,Z2050⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7166 u58 58),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4304,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1299,Z5189,Z1299,Z1299⟩,⟨(R u36 Z2253 36),Z6103,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3255 127),(R Z7361 u58 58),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4492,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1496 u95 95),Z5308,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2497,(R Z6685 u58 58),Z2497,Z2497⟩,⟨Z3570,(R Z7681 u58 58),Z3570,Z3570⟩⟩,⟨⟨Z889,(R Z4761 u106 106),Z889,Z889⟩,⟨(R u36 Z1829 36),(R Z5428 u90 90),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u63 Z2815 63),(R Z6981 u58 58),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3810,Z7799,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R (R (R Z7831 u52 52) u58 58) u116 116),(R u65 Z29 65)⟩,⟨Z966,(R Z4792 u106 106),Z966,Z966⟩,⟨(R u102 Z1954 102),Z5498,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z7035 u52 52) u58 58) u116 116),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z271 u38 38),Z4183,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5068,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2122,Z5825,Z2122,Z2122⟩,⟨(R u127 Z3153 127),(R (R Z7224 u52 52) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4364,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1369,Z5218,Z1369,Z1369⟩,⟨Z2340,Z6431,Z2340,Z2340⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7450 u52 52) u116 116),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z705,Z4646,Z705,Z705⟩,⟨(R u96 Z1540 96),(R Z5334 u90 90),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u113 Z2534 113),(R (R Z6761 u52 52) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3644,(R Z7726 u58 58),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3988,(R (R Z7851 u58 58) u118 118),(R u65 Z63 65)⟩,⟨Z999,Z4812,Z999,Z999⟩,⟨Z1989,(R Z5530 u90 90),Z1989,Z1989⟩,⟨Z2961,Z7100,Z2961,Z2961⟩⟩,⟨⟨(R u102 Z293 102),Z4232,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1185 24),(R Z5095 u106 106),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2151,(R Z5848 u106 106),Z2151,Z2151⟩,⟨Z3210,(R (R Z7262 u52 52) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),(R Z4411 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1409,Z5244,Z1409,Z1409⟩,⟨Z2367,(R (R Z6559 u52 52) u116 116),Z2367,Z2367⟩,⟨Z3452,(R (R Z7585 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z732 15),Z4680,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5362,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2606 49),(R Z6838 u58 58),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3701,(R Z7758 u58 58),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4030,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1057,Z4843,Z1057,Z1057⟩,⟨Z2028,(R Z5579 u90 90),Z2028,Z2028⟩,⟨(R u127 Z3050 127),(R Z7144 u58 58),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,Z4268,Z353,Z353⟩,⟨Z1274,Z5166,Z1274,Z1274⟩,⟨Z2236,Z5866,Z2236,Z2236⟩,⟨(R u63 Z3238 63),(R Z7289 u58 58),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4452,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1468,(R Z5295 u106 106),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6637,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3517,(R (R (R Z7631 u52 52) u58 58) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4720,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,Z5412,Z1809,Z1809⟩,⟨(R u113 Z2739 113),Z6907,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3749,Z7783,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4138,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1088 24),Z4891,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2064,(R Z5690 u106 106),Z2064,Z2064⟩,⟨Z3101,(R (R (R Z7171 u52 52) u58 58) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z414 1),Z4312,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1310 u58 58),Z5195,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2274,Z6139,Z2274,Z2274⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7380 u52 52) u116 116),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4502,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1505,Z5312,Z1505,Z1505⟩,⟨(R Z2505 u80 80),(R Z6697 u58 58),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3578,(R (R (R Z7686 u52 52) u58 58) u116 116),Z3578,Z3578⟩⟩,⟨⟨(R Z912 u90 90),Z4769,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5439,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u127 Z2837 127),(R (R Z6998 u52 52) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3823,(R Z7807 u58 58),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34412 ok34412)
