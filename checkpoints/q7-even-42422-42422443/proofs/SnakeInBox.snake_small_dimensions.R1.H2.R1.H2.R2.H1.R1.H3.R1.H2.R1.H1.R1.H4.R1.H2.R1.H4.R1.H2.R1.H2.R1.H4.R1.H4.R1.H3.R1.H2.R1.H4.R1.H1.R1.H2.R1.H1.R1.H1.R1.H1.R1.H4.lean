import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342709) (lf 57349) (lf 57349)) (node (lf 778273) (lf 109962840096808) (lf 778273) (lf 778273)) (node (lf 113812943986823) (lf 1004406082405629994) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911023) (lf 7748434233061047418900) (lf 16040911023) (lf 16040911023))) (node (node (lf 900799099506311300) (lf 119859854393388) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57728185999369) (lf 1117004865827602476) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 115455096930372) (lf 131405532684431) (lf 131405532684431)) (node (lf 113643749955258445950812216) (lf 1098969576328986662) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731940489) (lf 1008889889078575120) (lf 9731940489) (lf 9731940489)) (node (lf 4094074901) (lf 123158994157644) (lf 4094074901) (lf 4094074901)) (node (lf 138003542139091) (lf 630578719186059272) (lf 138003542139091) (lf 138003542139091)) (node (lf 3178761) (lf 9003001997752602951730) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346069) (lf 9150422813661565763608) (lf 48929945346069) (lf 48929945346069)) (node (lf 67624059232299) (lf 1004396184787566604) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990819) (lf 7305712370893166362636) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 5906235460) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 1826967) (lf 123157785034792) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 97862910771250) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 846758099175309332) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 963877534721294388) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898317) (lf 1008923975952810030) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618214931) (lf 108858631249990) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255135803) (lf 846770194340085802) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 109960827469840) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 8855419053356566134862) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1567320846287716428) (lf 7453250292487068925960) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3326229) (lf 891813888269008952) (lf 3326229) (lf 3326229))) (node (node (lf 6789122479188201341064) (lf 123155503874072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126002723126591642) (lf 76972794044428) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7449927719) (lf 846753701128798220) (lf 7449927719) (lf 7449927719)) (node (lf 3359055) (lf 134148203937872) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9463472261) (lf 963859940656201752) (lf 9463472261) (lf 9463472261)) (node (lf 1843361) (lf 123159664312360) (lf 1843361) (lf 1843361)) (node (lf 8634058124478226456770) (lf 909828286174543928) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712114419) (lf 6789167522324991524902) (lf 16712114419) (lf 16712114419))) (node (node (lf 112710479093899) (lf 113263121031246) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174669969) (lf 1008919578308886580) (lf 16174669969) (lf 16174669969)) (node (lf 14765670548) (lf 115455096930384) (lf 14765670548) (lf 14765670548)) (node (lf 1007679) (lf 9002956957358282653738) (lf 1007679) (lf 1007679))) (node (node (lf 99516071190675) (lf 819738698689347608) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418983) (lf 1117024657305698416) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 74773770665992) (lf 778319) (lf 778319)) (node (lf 3326245) (lf 9003002001051137835064) (lf 3326245) (lf 3326245))) (node (node (lf 14698111115) (lf 6862999529118679597084) (lf 14698111115) (lf 14698111115)) (node (lf 103916332548252) (lf 81370236452884) (lf 103916332548252) (lf 103916332548252)) (node (lf 13282196226605860028456) (lf 9002902897670079692812) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 98966985670696) (lf 13355901063) (lf 13355901063)) (node (lf 10847144912192706764806) (lf 98964368425004) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12249052440094493458500) (lf 1004418178241675324) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16577880279) (lf 9002839861568947552294) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745239183) (lf 123159128334414) (lf 11745239183) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 1008923976489680950) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 120952655151192) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658034801) (lf 9002857882564526833714) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237015) (lf 8855220865286147522584) (lf 1237015) (lf 1237015)) (node (lf 66524279021593) (lf 1004411577682149384) (lf 66524279021593) (lf 66524279021593)) (node (lf 942187) (lf 747674510937079820) (lf 942187) (lf 942187)) (node (lf 3277107) (lf 1098981670956695612) (lf 3277107) (lf 3277107))) (node (node (lf 121506572230797) (lf 1008923974744850460) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 122606687125542) (lf 1728707) (lf 1728707)) (node (lf 131957100675276) (lf 6789149498030877360148) (lf 131957100675276) (lf 131957100675276)) (lf 3211625)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 778263) (lf 109963242799144) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 1004413778987139114) (lf 118211393151111) (lf 118211393151111)) (node (lf 70926084153425) (lf 6936804515414115024916) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1138699) (lf 878300895061114926) (lf 1138699) (lf 1138699)) (node (lf 10994520702001000833034) (lf 136354475212844) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1071978770998018190) (lf 120952655151172) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905775554745) (lf 7748434245155675324458) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1204243) (lf 109960826781712) (lf 1204243) (lf 1204243)) (node (lf 103916265447603) (lf 131956429357168) (lf 103916265447603) (lf 103916265447603)) (node (lf 120410684874907) (lf 6936642379230459625480) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 9002857885863061717048) (lf 3326217) (lf 3326217))) (node (node (lf 48932092846101) (lf 1117002668952191000) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399648923) (lf 76972189843468) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852597349) (lf 828739301813977100) (lf 7852597349) (lf 7852597349)) (node (lf 3227973) (lf 115454627168324) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 89619861667856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 119860189937704) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385855918146) (lf 97862910869554) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846315731) (lf 846758100785922068) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 107214464319540) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852390) (lf 7527091336166825705524) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12470512453668770955282) (lf 111057050402890) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250171) (lf 909820588183814186) (lf 16846250171) (lf 16846250171))) (node (node (lf 7748434236364146507923) (lf 1008923973939544080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9150666037728258162766) (lf 1499191) (lf 1499191)) (node (lf 123709890977997) (lf 7748434226463977652232) (lf 123709890977997) (lf 123709890977997)) (node (lf 3375389) (lf 909828286778523704) (lf 3375389) (lf 3375389))) (node (node (lf 828750302635278472) (lf 783712100156768284) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860085) (lf 1004393986301149204) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781959) (lf 846753702739410956) (lf 16577781959) (lf 16577781959)) (node (lf 3293521) (lf 120953259130968) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1105927) (lf 107212585271320) (lf 1105927) (lf 1105927)) (node (lf 3557138473) (lf 136354475212840) (lf 3557138473) (lf 3557138473)) (node (lf 8634058124478159274122) (lf 101161445818424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443547829) (lf 6789203551122010554406) (lf 16443547829) (lf 16443547829))) (node (node (lf 112710479093893) (lf 15034024099) (lf 112710479093893) (lf 112710479093893)) (node (lf 32439284441139) (lf 1008926175378751540) (lf 32439284441139) (lf 32439284441139)) (node (lf 16376365204) (lf 120952655151184) (lf 16376365204) (lf 16376365204)) (node (lf 2105591) (lf 7453313365971596410930) (lf 2105591) (lf 2105591))) (node (node (lf 12147925139) (lf 123155503185944) (lf 12147925139) (lf 12147925139)) (node (lf 1107986675685179542) (lf 122608163479612) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827023) (lf 6567707499954620760076) (lf 1827023) (lf 1827023)) (node (lf 3162411) (lf 945859281344299068) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 810733703155580956) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548473) (lf 122605479329812) (lf 1548473) (lf 1548473)) (node (lf 7181262891) (lf 8117477196528920117260) (lf 7181262891) (lf 7181262891)) (lf 3440987))) (node (node (node (lf 9740061023700435124228) (lf 117658683621416) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 123157785034796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832738445) (lf 1004423675799896124) (lf 14832738445) (lf 14832738445)) (node (lf 16577650871) (lf 8117414160427787976742) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 1080981571400237142) (lf 11745222791) (lf 11745222791)) (node (lf 3825639475) (lf 123158725607482) (lf 3825639475) (lf 3825639475)) (node (lf 1108007568553853078) (lf 134148203995224) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248952545) (lf 97862441009202) (lf 17248952545) (lf 17248952545))) (node (node (lf 10268893331) (lf 900818891721572376) (lf 10268893331) (lf 10268893331)) (node (lf 12416639157) (lf 1004418174752014344) (lf 12416639157) (lf 12416639157)) (node (lf 1925349) (lf 6936741460621285212172) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 103361073053756) (lf 3424565) (lf 3424565))) (node (node (lf 103914654638221) (lf 123155772309532) (lf 103914654638221) (lf 103914654638221)) (node (lf 1459221259480481796) (lf 122606687223846) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15705342156) (lf 9002758786880050085908) (lf 15705342156) (lf 15705342156)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 1319067) (lf 98964368425000) (lf 1319067) (lf 1319067)) (node (lf 8486466154191170060422) (lf 122606955724842) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105585) (lf 828743700665794580) (lf 2105585) (lf 2105585))) (node (node (lf 2885804043) (lf 123156980588590) (lf 2885804043) (lf 2885804043)) (node (lf 129204361715851) (lf 900818893197967406) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434513) (lf 134148203995204) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153058410315284664) (lf 7453313361573549899818) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570224147) (lf 123154966347792) (lf 5570224147) (lf 5570224147)) (node (lf 134702859460787) (lf 1008919579919499340) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956933029675162) (lf 6789149491433807593480) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375377) (lf 945857082321043512) (lf 3375377) (lf 3375377))) (node (node (lf 84628054252200188107210760) (lf 9150503878454858579992) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 102816351084699) (lf 1004413776973873164) (lf 102816351084699) (lf 102816351084699)) (node (lf 958565) (lf 7748461250260765179916) (lf 958565) (lf 958565)) (node (lf 3162439) (lf 134148204068932) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73733) (lf 918841536031588368) (lf 73733) (lf 73733)) (node (lf 10805813393) (lf 13422788648) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 1004423675128807474) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007157) (lf 1098959680724041748) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 123158390030390) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452175) (lf 963880283500363828) (lf 11745452175) (lf 11745452175)) (node (lf 16309248211) (lf 111057050468426) (lf 16309248211) (lf 16309248211)) (node (lf 14020102025499227619420) (lf 9002902914162754109482) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 29139004465171) (lf 123154967003152) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407757334) (lf 1117015867252473942) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305037) (lf 828737104132898824) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 101162049732664) (lf 3408159) (lf 3408159))) (node (node (lf 6107389979) (lf 123155771621404) (lf 6107389979) (lf 6107389979)) (node (lf 33538661785629) (lf 846758098034458644) (lf 33538661785629) (lf 33538661785629)) (node (lf 62129454243881) (lf 76971183210508) (lf 62129454243881) (lf 62129454243881)) (lf 3293523))) (node (node (node (lf 4765048839) (lf 109964250284060) (lf 4765048839) (lf 4765048839)) (node (lf 1315106070263562244) (lf 810743593928343596) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 44535388921869) (lf 1098979471933562936) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 9002812839971183280166) (lf 8121147495) (lf 8121147495))) (node (node (lf 918820095555379338) (lf 963882483530252364) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11289920815357227327506) (lf 123157382922292) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 48934106587159) (lf 134148203995216) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056431) (lf 8117396152626348228658) (lf 2056431) (lf 2056431))) (node (node (lf 99516071190661) (lf 810731499300421656) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 1004384089891045384) (lf 31339772813337) (lf 31339772813337)) (node (lf 1153045214564941984) (lf 666609716033650700) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391789) (lf 1098981670956597308) (lf 3391789) (lf 3391789))) (node (node (lf 51131384569869) (lf 9150422815860589019164) (lf 51131384569869) (lf 51131384569869)) (node (lf 2105529) (lf 1098959680724262932) (lf 2105529) (lf 2105529)) (node (lf 1925291) (lf 76972793921548) (lf 1925291) (lf 1925291)) (lf 3277149))) (node (node (node (lf 110510650499207) (lf 131952334995496) (lf 110510650499207) (lf 110510650499207)) (node (lf 2751782921) (lf 117661166649388) (lf 2751782921) (lf 2751782921)) (node (lf 61028331806795) (lf 1099000917242314812) (lf 61028331806795) (lf 61028331806795)) (node (lf 70926621122665) (lf 91264834371622) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1187857) (lf 123159933640794) (lf 1187857) (lf 1187857)) (node (lf 33538661834773) (lf 1008923976758116410) (lf 33538661834773) (lf 33538661834773)) (node (lf 189121973370904) (lf 1098999263142862940) (lf 189121973370904) (lf 189121973370904)) (node (lf 3187075) (lf 891810589734125618) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 810731504132325400) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297241) (lf 122604674154504) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925351) (lf 765688907835981836) (lf 1925351) (lf 1925351)) (node (lf 3211577) (lf 1098981670956892220) (lf 3211577) (lf 3211577))) (node (node (lf 121508719730837) (lf 100059182366760) (lf 121508719730837) (lf 121508719730837)) (node (lf 47834057990151) (lf 1004423674323501094) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449731119) (lf 7453250299084138692628) (lf 7449731119) (lf 7449731119)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 1269911) (lf 1116992771199516712) (lf 1269911) (lf 1269911)) (node (lf 13490503816) (lf 1098971775352168490) (lf 13490503816) (lf 13490503816)) (node (lf 8255332403) (lf 9002839851673342902292) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476770955) (lf 109963242922036) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578863022218) (lf 1080973873409556526) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271052884099088) (lf 122608834707526) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2056315) (lf 9002839863767970807850) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 918844284810657808) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 123158993535052) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605901) (lf 8117315064743311228936) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178773) (lf 1098979471933341752) (lf 3178773) (lf 3178773))) (node (node (lf 88520954912905) (lf 9150548914451132366872) (lf 88520954912905) (lf 88520954912905)) (node (lf 846779546229620890) (lf 76972190007308) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7449944167) (lf 9002839847275296391180) (lf 7449944167) (lf 7449944167)) (node (lf 3195211) (lf 990902974870585418) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 89620398538776) (lf 4630618117) (lf 4630618117)) (node (lf 1319065) (lf 123158993141800) (lf 1319065) (lf 1319065)) (node (lf 120410282221707) (lf 1004406083345154104) (lf 120410282221707) (lf 120410282221707)) (node (lf 13724936103172250681396) (lf 1098959680724140052) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 81000834017446539126980612) (lf 123158390063162) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452239) (lf 8043699249423435006004) (lf 16040452239) (lf 16040452239)) (node (lf 14832787605) (lf 111057654505546) (lf 14832787605) (lf 14832787605)) (node (lf 14020088513050675216444) (lf 9002920928561263624234) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10182836929063844724740) (lf 8855139800492854706200) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 123159933059162) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008927827197264028) (lf 846751503716155400) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3195173) (lf 990893079266000952) (lf 3195173) (lf 3195173))) (node (node (lf 14698127515) (lf 810733698323677212) (lf 14698127515) (lf 14698127515)) (node (lf 12685107381) (lf 122605479165972) (lf 12685107381) (lf 12685107381)) (node (lf 108807751488355205487820840) (lf 76972793823244) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490135))) (node (node (node (lf 13355786375) (lf 123158389817372) (lf 13355786375) (lf 13355786375)) (node (lf 56628003282983) (lf 918833285130780716) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132727140421) (lf 1004411581171810364) (lf 51132727140421) (lf 51132727140421)) (node (lf 16712130803) (lf 828753596270444582) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 1117004870861127756) (lf 5301739535) (lf 5301739535)) (node (lf 102816485367955) (lf 1117002670965456950) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038939215151126) (lf 115455701016658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1958111) (lf 7453331380370105925682) (lf 1958111) (lf 1958111))) (node (node (lf 10537312389) (lf 1116976278525018136) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136281) (lf 1004403881100640264) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 6936723446222775697420) (lf 942181) (lf 942181)) (node (lf 3506479) (lf 909830484728037436) (lf 3506479) (lf 3506479))) (node (node (lf 86322065875085) (lf 1117002669220626460) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 1004400584578973734) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 76972793987084) (lf 16846250155) (lf 16846250155)) (lf 3195235))) (node (node (node (lf 110511187370117) (lf 98966985670700) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112241161) (lf 13422788652) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 122609103093828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305946681) (lf 91266445082662) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 79724190736521) (lf 136354475827320) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094107701) (lf 123157785575482) (lf 4094107701) (lf 4094107701)) (node (lf 51133398278219) (lf 6124949611188743929864) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293443) (lf 945853785262669874) (lf 3293443) (lf 3293443))) (node (node (lf 14429905047) (lf 9150404799263056248856) (lf 14429905047) (lf 14429905047)) (node (lf 16711622809) (lf 1004384090159480844) (lf 16711622809) (lf 16711622809)) (node (lf 1990891) (lf 765688909446594572) (lf 1990891) (lf 1990891)) (node (lf 3440955) (lf 111056580591684) (lf 3440955) (lf 3440955))) (node (node (lf 8117414157133615939732) (lf 15032746024) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736550504384708614) (lf 1099000915765919782) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194287) (lf 6936777493816350752788) (lf 16175194287) (lf 16175194287)) (lf 3178869))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 221207) (lf 123156979630120) (lf 221207) (lf 221207)) (node (lf 127008023060679) (lf 93464864260138) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040714415) (lf 801722103438393364) (lf 16040714415) (lf 16040714415))) (node (node (lf 900803497552822404) (lf 15033720876) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1400875) (lf 123159127375916) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 122609640030276) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 113643491687329514818043960) (lf 6789203553321033809962) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805715085) (lf 6641530507245635469328) (lf 10805715085) (lf 10805715085)) (node (lf 7852236853) (lf 123159128375374) (lf 7852236853) (lf 7852236853)) (node (lf 121510733373595) (lf 7453115184498247565320) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 1098976173398753330) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 927851484602286104) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665754) (lf 1004400582834143244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1597603) (lf 7748434228663000907788) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 120952453726276) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 1826959) (lf 1116994970222805032) (lf 1826959) (lf 1826959)) (node (lf 50033081294923) (lf 122607492431922) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443662515) (lf 7748479269057321205780) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 981891933230809140) (lf 13624369291) (lf 13624369291)) (node (lf 4094009357) (lf 1117015864568119342) (lf 4094009357) (lf 4094009357)) (node (lf 12470512453668972421186) (lf 122608834904134) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315739) (lf 8117414162626811232298) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013756563) (lf 1008918476381323280) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 1080987069696573518) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1567303803656044572) (lf 765686708812726280) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3375385) (lf 909828285167910968) (lf 3375385) (lf 3375385))) (node (node (lf 720660063086346376) (lf 9150666008041444212760) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1548349) (lf 122604942589964) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 7748479264659274694668) (lf 6912794663) (lf 6912794663)) (node (lf 3178833) (lf 120953259130960) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 963877532842246168) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 1117010363385823272) (lf 1368227) (lf 1368227)) (node (lf 8043708269824413548682) (lf 1004413779926663224) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443662517) (lf 6936741474914936373286) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321394720901) (lf 117661167280214) (lf 86321394720901) (lf 86321394720901)) (node (lf 1974417) (lf 9150512901047276126260) (lf 1974417) (lf 1974417)) (node (lf 134155184259220) (lf 122609640030288) (lf 134155184259220) (lf 134155184259220)) (node (lf 909407) (lf 6936804531906789441586) (lf 909407) (lf 909407))) (node (node (lf 10268876947) (lf 109961363652632) (lf 10268876947) (lf 10268876947)) (node (lf 828762948696850582) (lf 122604673818632) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1843423) (lf 74773770731528) (lf 1843423) (lf 1843423)) (node (lf 3162407) (lf 1098979471933636664) (lf 3162407) (lf 3162407))) (node (node (lf 14698373275) (lf 900818891990007836) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 122605479264276) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 909804095912099852) (lf 1925227) (lf 1925227)) (lf 3293529))) (node (node (node (lf 13356032135) (lf 100066497314856) (lf 13356032135) (lf 13356032135)) (node (lf 127005875364007) (lf 123157516566572) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832738507) (lf 103360469073980) (lf 14832738507) (lf 14832738507)) (node (lf 16577880247) (lf 846767993974652966) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 981902379597906006) (lf 13892722831) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 1117015865104990262) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553951430) (lf 122610311200856) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249018097) (lf 891810587452407858) (lf 17249018097) (lf 17249018097))) (node (node (lf 3691192343) (lf 9150368770466037219352) (lf 3691192343) (lf 3691192343)) (node (lf 11511308765289750364200) (lf 1004413776705437704) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 942147) (lf 9002758782482003574796) (lf 942147) (lf 942147)) (node (lf 3309875) (lf 945859282820808764) (lf 3309875) (lf 3309875))) (node (node (lf 88521223348365) (lf 1008926173768138780) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221259950268482) (lf 1004411579695415334) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16108044516) (lf 6936723450620822208532) (lf 16108044516) (lf 16108044516)) (lf 3260777)))) (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 516111) (lf 918833285130780712) (lf 516111) (lf 516111)) (node (lf 8486466157489772093634) (lf 93464864358442) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1657395039200723048) (lf 828743699860488212) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1812045835) (lf 878301994572759086) (lf 1812045835) (lf 1812045835)) (node (lf 10994736874783114616842) (lf 15033401388) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8781650092016033906830) (lf 122610311200836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956283577) (lf 9002812842170206535722) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1543675923) (lf 123154966315024) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 136354475868280) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407790235) (lf 666607518621007880) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244301) (lf 891813885987291192) (lf 3244301) (lf 3244301))) (node (node (lf 48932092846089) (lf 109961364340760) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001394393267) (lf 122604942295052) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258181) (lf 7305739392490930634764) (lf 7047258181) (lf 7047258181)) (node (lf 3260741) (lf 1098993765584617540) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1089541) (lf 878300893047848976) (lf 1089541) (lf 1089541)) (node (lf 2214830097) (lf 15034023976) (lf 2214830097) (lf 2214830097)) (node (lf 99739700883462732043010058) (lf 122607492530226) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846315699) (lf 9002857866071852417044) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740152582155) (lf 918841538581725238) (lf 24740152582155) (lf 24740152582155)) (node (lf 11142328850567594852366) (lf 1008906384169156660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698602707) (lf 122609103142986) (lf 14698602707) (lf 14698602707)) (node (lf 16846119099) (lf 93463857627178) (lf 16846119099) (lf 16846119099))) (node (node (lf 1220629) (lf 1008926172962832400) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 1008926177660452950) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 9002812823478508863496) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490077) (lf 9002920936257845018680) (lf 3490077) (lf 3490077))) (node (node (lf 828750302635262088) (lf 810733698323644444) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33539064438813) (lf 1004396185324437524) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577781927) (lf 9002857861673805905932) (lf 16577781927) (lf 16577781927)) (node (lf 3162451) (lf 1098999263142838360) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2617319431) (lf 89620666974236) (lf 2617319431) (lf 2617319431)) (node (lf 6778363945) (lf 15033401384) (lf 6778363945) (lf 6778363945)) (node (lf 1679437) (lf 122607895248952) (lf 1679437) (lf 1679437)) (node (lf 1117027414004498612) (lf 6936777503711955402790) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 702640716170477700) (lf 15034024131) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920815357227335731) (lf 981883683135504436) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1761367) (lf 122610311200848) (lf 1761367) (lf 1761367)) (node (lf 2105583) (lf 828760193340211250) (lf 2105583) (lf 2105583))) (node (node (lf 86321931657349) (lf 1080947480969150488) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107986125593821334) (lf 14966128703) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140752589668572) (lf 6789068428839538032652) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244331) (lf 103359999148092) (lf 3244331) (lf 3244331))) (node (node (lf 33537050976269) (lf 1008906382558543900) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548449) (lf 1004423673115541524) (lf 1548449) (lf 1548449)) (node (lf 1958123) (lf 909804097522712588) (lf 1958123) (lf 1958123)) (lf 3490139))) (node (node (node (lf 9740061028098481635332) (lf 117660831105064) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1035927981061849222) (lf 1116994970222805036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120960038027404) (lf 103361073111100) (lf 120960038027404) (lf 120960038027404)) (node (lf 9150697582724241866934) (lf 846767996390572070) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706439) (lf 1117010368419266646) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579221) (lf 109963646042170) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 134155384815704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105585) (lf 97863514751026) (lf 2105585) (lf 2105585))) (node (node (lf 10268893319) (lf 7527082313574408159256) (lf 10268893319) (lf 10268893319)) (node (lf 101717107974297) (lf 122604674023432) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990885) (lf 765688907030675468) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 1098981670956761148) (lf 3359031) (lf 3359031))) (node (node (lf 121506840682637) (lf 9150666010240467468316) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940561512599404548) (lf 1004418176765280294) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16107995340) (lf 6567806583544469602324) (lf 16107995340) (lf 16107995340)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 1319063) (lf 109963377033256) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 1004423674591936554) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990771) (lf 828743701202665492) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 123158389964846) (lf 5033517067) (lf 5033517067)) (node (lf 837765199679471754) (lf 9150404811357684154414) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843418129) (lf 134155384815684) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905708437688) (lf 7748461266753439596586) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5570256915) (lf 7527055287578597376016) (lf 5570256915) (lf 5570256915)) (node (lf 134702322573461) (lf 1008923977966075980) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029609626) (lf 6936723444023752441864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440913) (lf 101160975892536) (lf 3440913) (lf 3440913))) (node (node (lf 84122774184073) (lf 1008919576429838360) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260109995) (lf 76972189941772) (lf 138001260109995) (lf 138001260109995)) (node (lf 827461) (lf 828739303156154380) (lf 827461) (lf 827461)) (node (lf 3211591) (lf 909835981749305414) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 963877532305375248) (lf 4630585349) (lf 4630585349)) (node (lf 1319069) (lf 927853678659469352) (lf 1319069) (lf 1319069)) (node (lf 120410416455883) (lf 97863514972210) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867061) (lf 9002902902068126203924) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 42334217707533) (lf 1080971125167358006) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040452267) (lf 123158725558324) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 122609103208522) (lf 14698569875) (lf 14698569875)) (node (lf 14020102025499227619388) (lf 909820588586516522) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 29139004497941) (lf 6862891440528599253016) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 123159664623702) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 828737105206640648) (lf 15101304989) (lf 15101304989)) (node (lf 3490079) (lf 1098979471933440056) (lf 3490079) (lf 3490079))) (node (node (lf 10537361555) (lf 1080949679992406044) (lf 10537361555) (lf 10537361555)) (node (lf 68723570810925) (lf 846758100181942292) (lf 68723570810925) (lf 68723570810925)) (node (lf 66527500754985) (lf 945832893065232396) (lf 66527500754985) (lf 66527500754985)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 918841536836894748) (lf 9597689991) (lf 9597689991)) (node (lf 1315106070263595012) (lf 123156979630124) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 51132458688581) (lf 1099000916973879352) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147479) (lf 6936804525309719674918) (lf 8121147479) (lf 8121147479))) (node (node (lf 918820095354028164) (lf 981896882039767116) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 102816619602099) (lf 9150422830154240180278) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106488855) (lf 134155384815696) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056415) (lf 828760194950823986) (lf 2056415) (lf 2056415))) (node (node (lf 10268876933) (lf 819738698689380376) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136309) (lf 1004393985495842824) (lf 66524279136309) (lf 66524279136309)) (node (lf 140752589668512) (lf 9002677717688710758412) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457325) (lf 7453376421863937851452) (lf 3457325) (lf 3457325))) (node (node (lf 85835946946058649289785356) (lf 918844285615964188) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 140750106329248) (lf 1099000914557960212) (lf 140750106329248) (lf 140750106329248)) (node (lf 16040943819) (lf 1098955282677628940) (lf 16040943819) (lf 16040943819)) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 136350381572136) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046766631) (lf 15034023980) (lf 7046766631) (lf 7046766631)) (node (lf 61028197556295) (lf 108858027065412) (lf 61028197556295) (lf 61028197556295)) (node (lf 70926621122649) (lf 91265371242534) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 44531361882121) (lf 131956429054064) (lf 44531361882121) (lf 44531361882121)) (node (lf 3557187605) (lf 9150548933142830039098) (lf 3557187605) (lf 3557187605)) (node (lf 1549304248486510616) (lf 1099000919389798492) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3219847) (lf 9002902918560800620594) (lf 3219847) (lf 3219847))) (node (node (lf 14429642899) (lf 900819991233216536) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 1098953083654496264) (lf 12416622745) (lf 12416622745)) (node (lf 1990887) (lf 7748398199865981878284) (lf 1990887) (lf 1990887)) (node (lf 3277113) (lf 945864778902454340) (lf 3277113) (lf 3277113))) (node (node (lf 121508719730829) (lf 13422133288) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736550504854511682) (lf 91266445205542) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194347) (lf 765693307493105684) (lf 16175194347) (lf 16175194347)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 1269903) (lf 109963645501480) (lf 1269903) (lf 1269903)) (node (lf 13490503816) (lf 1099000916034355242) (lf 13490503816) (lf 13490503816)) (node (lf 7718199347) (lf 846758098370002964) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 109964250480692) (lf 13624254603) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 1008918478394589230) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271052884082704) (lf 1004418178912763974) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 8389615707) (lf 846770192997908522) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 981894679593959440) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 9150666036628746534988) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133398229021) (lf 747672311913824264) (lf 51133398229021) (lf 51133398229021)) (node (lf 3195157) (lf 7453376419664914595896) (lf 3195157) (lf 3195157))) (node (node (lf 101715631349909) (lf 1008926173499703320) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126003273486450858) (lf 122604942458892) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7986815079) (lf 846753700323491852) (lf 7986815079) (lf 7986815079)) (node (lf 3260747) (lf 111057654382666) (lf 3260747) (lf 3260747)))) (node (node (node (lf 172037) (lf 109964250251288) (lf 172037) (lf 172037)) (node (lf 15100813465) (lf 1117004865827602472) (lf 15100813465) (lf 15100813465)) (node (lf 129207314800843) (lf 101161445654584) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724918087124272316468) (lf 1098959680724205588) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 81000834017453136196747268) (lf 1116994973108994106) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1071952929991475342) (lf 1008918478797242420) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443400341) (lf 122609103339594) (lf 16443400341) (lf 16443400341)) (node (lf 1056887) (lf 93464394596394) (lf 1056887) (lf 1056887))) (node (node (lf 10182836931262867980292) (lf 702645113075236888) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 1117024664016584816) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 74772159954952) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 101162049798200) (lf 3227941) (lf 3227941))) (node (node (lf 12550627475) (lf 109961632120860) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 1004411578487455764) (lf 12685107357) (lf 12685107357)) (node (lf 13282160193960349040680) (lf 7453376395475658784780) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178841))) (node (node (node (lf 11208351879) (lf 1116999920441557020) (lf 11208351879) (lf 11208351879)) (node (lf 30239321546759) (lf 927840484519739436) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535388872717) (lf 909830485197799484) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130791) (lf 828753596807315494) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 112163273277516) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 8043699250522946633782) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038389123694614) (lf 122609640210514) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058960071049438) (lf 846774591849726002) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 12147990677) (lf 6641611576436974796824) (lf 12147990677) (lf 12147990677)) (node (lf 31339638497305) (lf 1004406080123928584) (lf 31339638497305) (lf 31339638497305)) (node (lf 876647) (lf 747674508521160716) (lf 876647) (lf 876647)) (node (lf 3162419) (lf 103359999246396) (lf 3162419) (lf 3162419))) (node (node (lf 103914386186389) (lf 109961632776220) (lf 103914386186389) (lf 103914386186389)) (node (lf 680003) (lf 1004403883113906214) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 1098955282677694476) (lf 15772246187) (lf 15772246187)) (lf 3309923))) (node (node (node (lf 110511187435657) (lf 13423370284) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825541129) (lf 927853678659469356) (lf 3825541129) (lf 3825541129)) (node (lf 131405532717255) (lf 5369266239) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926621024345) (lf 9002956955159259398182) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 9731956877) (lf 15033720956) (lf 9731956877) (lf 9731956877)) (node (lf 3825639445) (lf 9150666026733141884986) (lf 3825639445) (lf 3825639445)) (node (lf 104576584825608357357961242) (lf 6272523563778688778248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 9002956961756329164850) (lf 3318163) (lf 3318163))) (node (node (lf 7896026202252887867526) (lf 900822190256504856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1116994424628740248) (lf 747674510333100044) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1925315) (lf 6789203536828359393292) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 990902974870536260) (lf 3473723) (lf 3473723))) (node (node (lf 8117414157133615939724) (lf 136347495268392) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768159698950) (lf 1004400584847409194) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943823) (lf 801722102096216084) (lf 16040943823) (lf 16040943823)) (lf 3195253))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 221199) (lf 1116988373152940072) (lf 221199) (lf 221199)) (node (lf 118210990497927) (lf 122606955561002) (lf 118210990497927) (lf 118210990497927)) (node (lf 8855513644349823500462) (lf 801722104512135188) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 900803498022609030) (lf 15033983020) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 32438747504683) (lf 123159664312364) (lf 32438747504683) (lf 32438747504683)) (node (lf 999912930287337614) (lf 6376063044) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 113643749955258445145505848) (lf 6936777505910978658346) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805715081) (lf 900805697044971536) (lf 10805715081) (lf 10805715081)) (node (lf 7852171285) (lf 123159665246294) (lf 7852171285) (lf 7852171285)) (node (lf 138003542139035) (lf 630578719991365640) (lf 138003542139035) (lf 138003542139035)) (node (lf 3260681) (lf 846777890921480248) (lf 3260681) (lf 3260681))) (node (node (lf 31337759285257) (lf 123158725328920) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 1004403881369075724) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 801717706465624076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 6979977284) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 999887088542466190) (lf 112163608428584) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 58829979639883) (lf 1004411580500721714) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880275) (lf 846758099712180244) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 123157383241780) (lf 13624500363) (lf 13624500363)) (node (lf 1351112876580225036) (lf 9150666020136072118318) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12470404365078690807826) (lf 1098987168514957382) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315707) (lf 846770195413827626) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161240211) (lf 8043708236831480463376) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675319574676) (lf 1117015866715603022) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12839492372788972978204) (lf 765686710423339016) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3424537) (lf 7748542339243313807416) (lf 3424537) (lf 3424537))) (node (node (lf 828750302635278484) (lf 1116976278794076184) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064504365) (lf 1098955282677751820) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040911047) (lf 846753701665669132) (lf 16040911047) (lf 16040911047)) (node (lf 3211601) (lf 134148204068944) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 123158389784600) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 1117012562409111592) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 101161445752888) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712114405) (lf 7453250308979743342630) (lf 16712114405) (lf 16712114405))) (node (node (lf 112709673787525) (lf 117661167542358) (lf 112709673787525) (lf 112709673787525)) (node (lf 16107552912) (lf 927840487606960180) (lf 16107552912) (lf 16107552912)) (node (lf 16376283284) (lf 6376063056) (lf 16376283284) (lf 16376283284)) (node (lf 115457138689183988937637950) (lf 828760192534904882) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 99516339626131) (lf 918817891967893528) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107986675685277862) (lf 122605479125012) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827035) (lf 990866691792273416) (lf 1827035) (lf 1827035)) (node (lf 3211559) (lf 891816085010546748) (lf 3211559) (lf 3211559))) (node (node (lf 8043618171440365453450) (lf 7527082315773431414812) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 945837291984273428) (lf 516151) (lf 516151)) (node (lf 7449960491) (lf 7748542315054057996300) (lf 7449960491) (lf 7449960491)) (lf 3342681))) (node (node (node (lf 1122313) (lf 102265520603176) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 1116992771199516716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849485) (lf 122608163684412) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781975) (lf 846767994779959334) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 123159664943190) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 9150666024534118629430) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999917328870719638) (lf 6980100184) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249018081) (lf 97861904138290) (lf 17249018081) (lf 17249018081))) (node (node (lf 5838675991) (lf 6715425574329711493144) (lf 5838675991) (lf 5838675991)) (node (lf 94300641405253634983526424) (lf 74773166686216) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 13060808272824844976194) (lf 6567806579146423091212) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3326259) (lf 9002956967253887303740) (lf 3326259) (lf 3326259))) (node (node (lf 103914654638229) (lf 1080987066341130268) (lf 103914654638229) (lf 103914654638229)) (node (lf 1459208065340948484) (lf 1004413778718703654) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 131957100675276) (lf 747678906567671828) (lf 131957100675276) (lf 131957100675276)) (lf 3309929)))) (node (node (node (node (lf 9518817189505810874372) (lf 3187075) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 778255) (lf 123157382332456) (lf 778255) (lf 778255)) (node (lf 7896134315035445444742) (lf 1004418177033715754) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657395039200723024) (lf 7305739396888977145876) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 2885787659) (lf 918841538044854318) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380184383498) (lf 1117024657037197356) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 62127843434573) (lf 6980100164) (lf 62127843434573) (lf 62127843434573)) (node (lf 140754200477940) (lf 828755794488393770) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3422724115) (lf 810727101253910544) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025331) (lf 15034024060) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675210) (lf 9002677715489687502856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 909828284765208632) (lf 3293453) (lf 3293453))) (node (node (lf 84626873552489231146975240) (lf 1008918476918194200) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399583387) (lf 1004411577950584844) (lf 103916399583387) (lf 103916399583387)) (node (lf 860261) (lf 7453313345080875483148) (lf 860261) (lf 860261)) (node (lf 3293509) (lf 6980042820) (lf 3293509) (lf 3293509)))) (node (node (node (lf 872488965) (lf 878301992559493136) (lf 872488965) (lf 872488965)) (node (lf 2214797329) (lf 131954818023464) (lf 2214797329) (lf 2214797329)) (node (lf 99740291179273090748661770) (lf 1004418177570586674) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16309182643) (lf 81369229721620) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740957888523) (lf 963877534855512118) (lf 24740957888523) (lf 24740957888523)) (node (lf 11142328850567594819598) (lf 900822192135553076) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309215443) (lf 945866978798223434) (lf 16309215443) (lf 16309215443)) (node (lf 1130536563082215610) (lf 93464394498090) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 15944596496403) (lf 1080987065535823888) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424767508519) (lf 9150566962934502342742) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832853197) (lf 6936804508817045258248) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 101160975990840) (lf 3522845) (lf 3522845))) (node (node (lf 3959660571) (lf 837755296490520604) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 1004400583371014164) (lf 68723570860077) (lf 68723570860077)) (node (lf 15503777959) (lf 891789696731480076) (lf 15503777959) (lf 15503777959)) (node (lf 3195219) (lf 1098999263142936668) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4764803079) (lf 878300893853155356) (lf 4764803079) (lf 4764803079)) (node (lf 1315106070263595048) (lf 1117024657037197352) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 44535388921925) (lf 1004423675531460664) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023543) (lf 7305712385186817523750) (lf 2023543) (lf 2023543))) (node (node (lf 7526974222789667537028) (lf 136352865214584) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11289920813158069854226) (lf 1080987067951743028) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48934106587207) (lf 6980100176) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105567) (lf 7748461271151486107698) (lf 2105567) (lf 2105567))) (node (node (lf 99516339658901) (lf 1116976278524985368) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515577) (lf 1004379691844468744) (lf 1515577) (lf 1515577)) (node (lf 123709958095008) (lf 6936642381429482881036) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309867) (lf 990895278289092668) (lf 3309867) (lf 3309867))) (node (node (lf 51129237020685) (lf 9150404801462079504412) (lf 51129237020685) (lf 51129237020685)) (node (lf 2105533) (lf 81370840555540) (lf 2105533) (lf 2105533)) (node (lf 2056427) (lf 76971720179724) (lf 2056427) (lf 2056427)) (lf 3539291))) (node (node (node (lf 9740061028098951421956) (lf 15033720872) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8486322024707295297670) (lf 112163608428588) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 122608163815484) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 9002857875967457067046) (lf 2039929) (lf 2039929))) (node (node (lf 13892968591) (lf 117660831416406) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864371) (lf 1008919578711539770) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426882073) (lf 120953259155548) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105569) (lf 1098976173398458418) (lf 2105569) (lf 2105569))) (node (node (lf 12282175639) (lf 1008905282778464280) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 1004423672310235144) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 7305676342096147333132) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 990895279094595644) (lf 3424567) (lf 3424567))) (node (node (lf 103914386137229) (lf 1116978477817331740) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 91265841168422) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 6789167512429386874900) (lf 7584211023) (lf 7584211023)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 1319055) (lf 918834384642424872) (lf 1319055) (lf 1319055)) (node (lf 1646790) (lf 93465468461098) (lf 1646790) (lf 1646790)) (node (lf 7852679251) (lf 8117396136133673811988) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 819754099167117364) (lf 9597722763) (lf 9597722763)) (node (lf 1053944579064422562) (lf 9150422825756193669166) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1513271052884099148) (lf 1004413780866187334) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 140754200477880) (lf 828755795830571050) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5570453523) (lf 7527082309176361648144) (lf 5570453523) (lf 5570453523)) (node (lf 103916265447573) (lf 1008926176989364300) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956382669815962) (lf 747672310303211528) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490065) (lf 990893079265837112) (lf 3490065) (lf 3490065))) (node (node (lf 101715094462613) (lf 8855364980474223640600) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001260109979) (lf 945832893937762316) (lf 138001260109979) (lf 138001260109979)) (node (lf 2007269) (lf 8117396131735627300876) (lf 2007269) (lf 2007269)) (node (lf 3260743) (lf 9002920943954426413126) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 123158389719056) (lf 1409392645) (lf 1409392645)) (node (lf 15100813469) (lf 963882476215304232) (lf 15100813469) (lf 15100813469)) (node (lf 129206509478091) (lf 122607492726834) (lf 129206509478091) (lf 129206509478091)) (node (lf 13724936103172250681444) (lf 9002920916466635718676) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 42334217805837) (lf 107214598537270) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745419407) (lf 1080973873812209716) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 990902975072010314) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672658288700) (lf 909820589123387434) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182728842672787832836) (lf 900805697581842456) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957911) (lf 1117010363654537302) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890863261) (lf 846751502105542664) (lf 123709890863261) (lf 123709890863261)) (node (lf 3522847) (lf 945857082723811384) (lf 3522847) (lf 3522847))) (node (node (lf 10537361547) (lf 1116978477548240924) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810909) (lf 1004406080929234964) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642281) (lf 76971720081420) (lf 66528037642281) (lf 66528037642281)) (lf 3408215))) (node (node (node (lf 10134560903) (lf 963877533110681628) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 837768490630152236) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 103360468910140) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 828753595465138214) (lf 8121147447) (lf 8121147447))) (node (node (lf 918820095555379332) (lf 123158994116684) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 100617462112403) (lf 123158725574710) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215151174) (lf 122609640079442) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023663) (lf 9002839868166017318962) (lf 2023663) (lf 2023663))) (node (node (lf 12147957909) (lf 109961363685400) (lf 12147957909) (lf 12147957909)) (node (lf 31339772715033) (lf 1004396184519131144) (lf 31339772715033) (lf 31339772715033)) (node (lf 843877) (lf 6272640659568023879692) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 9002902924058358759484) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663781805736280084) (lf 123158725361692) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 765703202493775910) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 945832894541742092) (lf 16040943787) (lf 16040943787)) (lf 3514795))) (node (node (node (lf 84122371432581) (lf 136347495456808) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174537) (lf 131954818023468) (lf 31338833174537) (lf 31338833174537)) (node (lf 43435743043599) (lf 122608834625604) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306077785) (lf 91266444984358) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035172900632860393480) (lf 131956429316208) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7852171315) (lf 9150566947541339553850) (lf 7852171315) (lf 7852171315)) (node (lf 189124053770264) (lf 134148204068959) (lf 189124053770264) (lf 189124053770264)) (node (lf 3252619) (lf 9002920932959310135346) (lf 3252619) (lf 3252619))) (node (node (lf 12282159239) (lf 1008906382290108440) (lf 12282159239) (lf 12282159239)) (node (lf 16711622837) (lf 1099000913752653832) (lf 16711622837) (lf 16711622837)) (node (lf 1892547) (lf 765688908372852748) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 1098987168514752580) (lf 3359035) (lf 3359035))) (node (node (lf 6936696433977169445004) (lf 112155286667304) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027664488512300269574) (lf 122606687420454) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194343) (lf 9002776801278559600660) (lf 16175194343) (lf 16175194343)) (lf 3506545)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 1826971) (lf 918836583665713192) (lf 1826971) (lf 1826971)) (node (lf 13490503816) (lf 1004403883919212594) (lf 13490503816) (lf 13490503816)) (node (lf 16577896691) (lf 7305757411287486660628) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 918841538447507508) (lf 11476787339) (lf 11476787339)) (node (lf 4094009387) (lf 9150503890549486485550) (lf 4094009387) (lf 4094009387)) (node (lf 1728595) (lf 122608834773062) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 7453331375972059414570) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 123158725263376) (lf 14161191059) (lf 14161191059)) (node (lf 846777897163571348) (lf 1008923978100293710) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 68725718605853) (lf 6936741458422261956616) (lf 68725718605853) (lf 68725718605853)) (node (lf 3277077) (lf 891813886658396216) (lf 3277077) (lf 3277077))) (node (node (lf 101715094446217) (lf 1080987066072694808) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126003273486450842) (lf 990868890211549196) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7047274567) (lf 7305757406889440149516) (lf 7047274567) (lf 7047274567)) (node (lf 3342667) (lf 9002956974950468698186) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 918823944382414872) (lf 4630683653) (lf 4630683653)) (node (lf 1319057) (lf 112158508154920) (lf 1319057) (lf 1319057)) (node (lf 120410416439435) (lf 122607895085112) (lf 120410416439435) (lf 120410416439435)) (node (lf 13724936101522781798452) (lf 9003001981259928535060) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 86321394720907) (lf 1116999922454822970) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433745) (lf 918833288352202804) (lf 1433745) (lf 1433745)) (node (lf 16443482261) (lf 1098989367538212938) (lf 16443482261) (lf 16443482261)) (node (lf 1056863) (lf 990885382684540970) (lf 1056863) (lf 1056863))) (node (node (lf 10182836931263069331460) (lf 83565836828696) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135802102669463) (lf 131956428734576) (lf 135802102669463) (lf 135802102669463)) (node (lf 778331) (lf 74772696924168) (lf 778331) (lf 778331)) (node (lf 3260709) (lf 1098979471933505592) (lf 3260709) (lf 3260709))) (node (node (lf 14698111123) (lf 123155771654172) (lf 14698111123) (lf 14698111123)) (node (lf 103916399665309) (lf 909808494965243924) (lf 103916399665309) (lf 103916399665309)) (node (lf 13282196222757368004648) (lf 891789697402585100) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3211609))) (node (node (node (lf 13355835527) (lf 107212853706780) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912193109426215) (lf 981883680853491756) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 51132727140365) (lf 1004413780195098684) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712130775) (lf 8117396146029278461990) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956875) (lf 963883583041880142) (lf 9731956875) (lf 9731956875)) (node (lf 6863008549520194945170) (lf 1008918478931460150) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116164807) (lf 1098993765584724050) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658067577) (lf 846774592386596914) (lf 8658067577) (lf 8658067577))) (node (node (lf 12147925125) (lf 900815593186639896) (lf 12147925125) (lf 12147925125)) (node (lf 66524279119913) (lf 74773166587912) (lf 66524279119913) (lf 66524279119913)) (node (lf 942183) (lf 747674509326467084) (lf 942183) (lf 942183)) (node (lf 3195187) (lf 990895278289190972) (lf 3195187) (lf 3195187))) (node (node (lf 121506572230805) (lf 1008918477186629660) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630403) (lf 1004406082137194534) (lf 1630403) (lf 1630403)) (node (lf 16175161549) (lf 1098955282677825548) (lf 16175161549) (lf 16175161549)) (lf 3342691))) (node (node (node (lf 684626317392527492) (lf 113262784528428) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046897705) (lf 963882476215304236) (lf 7046897705) (lf 7046897705)) (node (lf 113813078204559) (lf 6375997508) (lf 113813078204559) (lf 113813078204559)) (node (lf 66527500640313) (lf 91266445148198) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956873) (lf 15033983100) (lf 9731956873) (lf 9731956873)) (node (lf 7852204085) (lf 1116994970491748410) (lf 7852204085) (lf 7852204085)) (node (lf 104576584825608357357895706) (lf 6789032397843495747592) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326211) (lf 97863514914866) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 1008908581313396760) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 1004393985764278284) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 6936777489418304241676) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 111057654333508) (lf 3506491) (lf 3506491))) (node (node (lf 8117414155484147122316) (lf 8321859624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118211393167559) (lf 828755796300333098) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943791) (lf 7305712375291212873748) (lf 16040943791) (lf 16040943791)) (lf 3277173))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 778267) (lf 819754091852234792) (lf 778267) (lf 778267)) (node (lf 127008023109831) (lf 1004411579963850794) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974385) (lf 9002812830075578630164) (lf 1974385) (lf 1974385))) (node (node (lf 900803498022609028) (lf 136352529055788) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 58827026571307) (lf 131956428636204) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071978770998050958) (lf 14965997636) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 113643749955257345633878072) (lf 7453286339975785627690) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 720655664502898824) (lf 1008892088101863440) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93091568025198314593337364) (lf 123159933681754) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407855819) (lf 630578721601978376) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293449) (lf 846777891995222072) (lf 3293449) (lf 3293449))) (node (node (lf 48929945329673) (lf 1080973871933161496) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399648939) (lf 1004406080392364044) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 9002812825677532119052) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 134148203872324) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 1318945) (lf 113263120072744) (lf 1318945) (lf 1318945)) (node (lf 50033081278475) (lf 1004413779524010034) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880243) (lf 8117414150532183326740) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 123158390014004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 900819993112264756) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 1099000917913403462) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846250203) (lf 9002857878166480322602) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161436819) (lf 1008919575892967440) (lf 14161436819) (lf 14161436819)) (node (lf 1098981675520925844) (lf 123159127752782) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 15101305051) (lf 7305712368694143107080) (lf 15101305051) (lf 15101305051)) (node (lf 3490073) (lf 909828285704781880) (lf 3490073) (lf 3490073))) (node (node (lf 828746454143238280) (lf 85764860084252) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064504349) (lf 1099000914021089292) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911015) (lf 8117414146134136815628) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 1098993765584797778) (lf 3244369) (lf 3244369)))) (node (node (node (lf 81373256810629) (lf 1116999920173121560) (lf 81373256810629) (lf 81373256810629)) (node (lf 1466531) (lf 131956428636200) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 1004418177973239864) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712114357) (lf 765703203097755686) (lf 16712114357) (lf 16712114357))) (node (node (lf 112710479126669) (lf 119860190797914) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 1008923976355463220) (lf 1466419) (lf 1466419)) (node (lf 134155184259220) (lf 14965997648) (lf 134155184259220) (lf 134155184259220)) (node (lf 2105595) (lf 7305739413381651562546) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 927825091356852248) (lf 10537312403) (lf 10537312403)) (node (lf 1107986675685277846) (lf 122606687084582) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827031) (lf 1098953083654569992) (lf 1827031) (lf 1827031)) (node (lf 3309863) (lf 103359462277180) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 1008905283046899740) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 1004418175557320724) (lf 516143) (lf 516143)) (node (lf 8255266859) (lf 909804096448970764) (lf 8255266859) (lf 8255266859)) (lf 3359067))) (node (node (node (lf 22541666230281) (lf 13423370280) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981531652258) (lf 109963645501484) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13758980237) (lf 990895278490615868) (lf 13758980237) (lf 13758980237)) (node (lf 16577781943) (lf 846767995316830246) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 123159665205334) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 1116992771468492854) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 14966128728) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105593) (lf 945853783786160178) (lf 2105593) (lf 2105593))) (node (node (lf 5838921751) (lf 6862999526919656341528) (lf 5838921751) (lf 5838921751)) (node (lf 11511308765289616048152) (lf 945830694914506760) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1892581) (lf 6789167508031340363788) (lf 1892581) (lf 1892581)) (node (lf 3391797) (lf 990895278289256508) (lf 3391797) (lf 3391797))) (node (node (lf 121506840682645) (lf 1117015863360159772) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940561512599404548) (lf 91265841102886) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16108044492) (lf 747678908983590932) (lf 16108044492) (lf 16108044492)) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 1080962874132037672) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486430125394151096454) (lf 93464864423978) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974511) (lf 7453313349478921994260) (lf 1974511) (lf 1974511))) (node (node (lf 5033271307) (lf 963877534318641198) (lf 5033271307) (lf 5033271307)) (node (lf 102816082649227) (lf 136347764326444) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523155985) (lf 14966128708) (lf 44535523155985) (lf 44535523155985)) (node (lf 1153058410315284664) (lf 7305739408983605051434) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570207763) (lf 109960826814480) (lf 5570207763) (lf 5570207763)) (node (lf 103915996995733) (lf 1117024662405972080) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191345281055680184474) (lf 6272640657369000624136) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326221) (lf 101160439021624) (lf 3326221) (lf 3326221))) (node (node (lf 84628054252200188107210772) (lf 8855355973274968883224) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001394393259) (lf 909804096918732812) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564549) (lf 828739302619283468) (lf 7852564549) (lf 7852564549)) (node (lf 3342661) (lf 134148203937860) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 109964250185744) (lf 1409359877) (lf 1409359877)) (node (lf 10805813401) (lf 136352864600104) (lf 10805813401) (lf 10805813401)) (node (lf 99740291233316286277107722) (lf 122607492595762) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9224480056519836713138) (lf 81370840334356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957921293) (lf 123157517459510) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452199) (lf 7527109350565335220276) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 1004418179181199434) (lf 14430134419) (lf 14430134419)) (node (lf 68727329235005) (lf 7453376411968333201450) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 29138736029715) (lf 1117015862554853392) (lf 29138736029715) (lf 29138736029715)) (node (lf 93696104730989123407855638) (lf 1080987070233444438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853149) (lf 828737103596027912) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 990893079265935416) (lf 3359007) (lf 3359007))) (node (node (lf 6107144219) (lf 109961632088092) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 1004403881905946644) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108016365720617126) (lf 909804095509397516) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277139))) (node (node (node (lf 2617368583) (lf 878301993364799516) (lf 2617368583) (lf 2617368583)) (node (lf 1315106069726691332) (lf 136347764326440) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 51132727140427) (lf 122607895380024) (lf 51132727140427) (lf 51132727140427)) (node (lf 8121147507) (lf 7748434242956652068902) (lf 8121147507) (lf 8121147507))) (node (node (lf 918813498284261508) (lf 927853686511222860) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11289920815357093109778) (lf 1117015864970772532) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 65426915254355) (lf 14966128720) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056439) (lf 828760193877082162) (lf 2056439) (lf 2056439))) (node (node (lf 10537345173) (lf 83571205537816) (lf 10537345173) (lf 10537345173)) (node (lf 31339772813353) (lf 666607518017028104) (lf 31339772813353) (lf 31339772813353)) (node (lf 1153045214564941984) (lf 666609715228344332) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326251) (lf 103361072889916) (lf 3326251) (lf 3326251))) (node (node (lf 51131384569877) (lf 900822190524940316) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515681) (lf 122605479460884) (lf 1515681) (lf 1515681)) (node (lf 1925323) (lf 990868890010124300) (lf 1925323) (lf 1925323)) (lf 3244381))) (node (node (node (lf 84122371432583) (lf 15033983016) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825541159) (lf 113263120072748) (lf 3825541159) (lf 3825541159)) (node (lf 44535523139655) (lf 1098981670956818492) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528440295481) (lf 909818389160558630) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7600842263877932630150) (lf 123159933378650) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094074931) (lf 9150512904345811009594) (lf 4094074931) (lf 4094074931)) (node (lf 189124053770326) (lf 122610311299164) (lf 189124053770326) (lf 189124053770326)) (node (lf 3162371) (lf 7453376416366379712562) (lf 3162371) (lf 3162371))) (node (node (lf 14429659287) (lf 8855247886883911794712) (lf 14429659287) (lf 14429659287)) (node (lf 16711622839) (lf 74773770788872) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 7453250294686092181516) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 9003002003250161090620) (lf 3506487) (lf 3506487))) (node (node (lf 121506572181645) (lf 98959536521256) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687948871) (lf 122606687289382) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584210991) (lf 6936741465019331723284) (lf 7584210991) (lf 7584210991)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 1826977) (lf 123157516566568) (lf 1826977) (lf 1826977)) (node (lf 13490503816) (lf 122606955855914) (lf 13490503816) (lf 13490503816)) (node (lf 7852679219) (lf 828743702276407316) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 837768497676632116) (lf 10403029131) (lf 10403029131)) (node (lf 1053937981793255562) (lf 123158725509166) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513254010252525584) (lf 108858027147334) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 140754200461496) (lf 828755796904312874) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10134659219) (lf 1008905282241593360) (lf 10134659219) (lf 10134659219)) (node (lf 134702859493557) (lf 1117015866581385292) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810525) (lf 747672310840082440) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 101162049634360) (lf 3522833) (lf 3522833))) (node (node (lf 101715094462601) (lf 1008923974476415000) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260044443) (lf 1004418175020449804) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892455) (lf 828739304229896204) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 111056580640842) (lf 3162443) (lf 3162443)))) (node (node (node (lf 106501) (lf 878287699444989976) (lf 106501) (lf 106501)) (node (lf 10805780625) (lf 981896874993221672) (lf 10805780625) (lf 10805780625)) (node (lf 113813212455051) (lf 1099000916571226162) (lf 113813212455051) (lf 113813212455051)) (node (lf 112434676557187077582389300) (lf 990873288056635412) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 81000833945388945089052676) (lf 123157785894970) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 109963243388980) (lf 16040452263) (lf 16040452263)) (node (lf 16443482323) (lf 1004423676739420234) (lf 16443482323) (lf 16443482323)) (node (lf 14020102025499227422780) (lf 909820590197129258) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10182836931263069331474) (lf 1008892088638734360) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135802102669491) (lf 1117015867520909402) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832738461) (lf 8117414143935113560072) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 945857083797553208) (lf 3178789) (lf 3178789))) (node (node (lf 12550643867) (lf 85770228793372) (lf 12550643867) (lf 12550643867)) (node (lf 68723570745373) (lf 81370236354580) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196226605860044900) (lf 990868890010025996) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 123156242333724) (lf 11208302727) (lf 11208302727)) (node (lf 30239724216359) (lf 109963242799148) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688525) (lf 122608163520572) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986667575) (lf 7453313359374526644262) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 1080976073842098252) (lf 3154255887) (lf 3154255887)) (node (lf 133602945179827) (lf 1080973873946427446) (lf 133602945179827) (lf 133602945179827)) (node (lf 103366625961301253300994070) (lf 1004423677276291154) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023647) (lf 846774591044419634) (lf 2023647) (lf 2023647))) (node (node (lf 99516339626117) (lf 123155503218712) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136297) (lf 1004400582565707784) (lf 66524279136297) (lf 66524279136297)) (node (lf 876645) (lf 6789149493632830849036) (lf 876645) (lf 876645)) (node (lf 3457327) (lf 7748542341442337062972) (lf 3457327) (lf 3457327))) (node (node (lf 85837127663781805736280076) (lf 1080973872201596956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 1004396186532397094) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 9002956940865608237068) (lf 16846250187) (lf 16846250187)) (lf 3162467))) (node (node (node (lf 110510650499205) (lf 10939760680) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999399) (lf 136352864600108) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 111057050353732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306077753) (lf 1098969576328691750) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035389081661512728588) (lf 136354475212867) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64324987412501) (lf 1117015865373425722) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 134155384815720) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 1098976173398556722) (lf 3285391) (lf 3285391))) (node (node (lf 14429642887) (lf 8855256894083166552088) (lf 14429642887) (lf 14429642887)) (node (lf 136901614280857) (lf 666609717040283660) (lf 136901614280857) (lf 136901614280857)) (node (lf 1892515) (lf 8117333081340843999244) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 111056043720772) (lf 3391803) (lf 3391803))) (node (node (lf 8117288054694580748428) (lf 113254932512808) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106338197510) (lf 1098969576328912934) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194319) (lf 6789203541226405904404) (lf 16175194319) (lf 16175194319)) (lf 3539313)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 1237135) (lf 963872580610506792) (lf 1237135) (lf 1237135)) (node (lf 1646728) (lf 1004406082942500914) (lf 1646728) (lf 1646728)) (node (lf 16846332147) (lf 7453331363877431509012) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 927848737702264884) (lf 13624270987) (lf 13624270987)) (node (lf 3020251149) (lf 1008919577906233390) (lf 3020251149) (lf 3020251149)) (node (lf 63228026216531) (lf 1004423676470984774) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332443) (lf 846770193803214890) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013723795) (lf 1117002668415320080) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675520925874) (lf 1008926177123582030) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718491165) (lf 765686708007419912) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293461) (lf 891813887195267128) (lf 3293461) (lf 3293461))) (node (node (lf 101715631349897) (lf 1117015863091724312) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126003273486385306) (lf 1004423672578670604) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7047274535) (lf 7453331359479384997900) (lf 7047274535) (lf 7047274535)) (node (lf 3490125) (lf 6980042832) (lf 3490125) (lf 3490125)))) (node (node (node (lf 565253) (lf 918841536568459288) (lf 565253) (lf 565253)) (node (lf 15100813457) (lf 123159127375912) (lf 15100813457) (lf 15100813457)) (node (lf 129206509461643) (lf 1004411580903374904) (lf 129206509461643) (lf 129206509461643)) (node (lf 13724936103172250566708) (lf 1098959680724336660) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 112709673787531) (lf 112163609403468) (lf 112709673787531) (lf 112709673787531)) (node (lf 1974447) (lf 8043708256622689763380) (lf 1974447) (lf 1974447)) (node (lf 16376365266) (lf 1099000918181838922) (lf 16376365266) (lf 16376365266)) (node (lf 1007711) (lf 93465468338218) (lf 1007711) (lf 1007711))) (node (node (lf 86321931657363) (lf 810731499300388888) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 136354475245688) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 990866690986868744) (lf 778327) (lf 778327)) (node (lf 3309861) (lf 990893080071340088) (lf 3309861) (lf 3309861))) (node (node (lf 12550627467) (lf 9150368772665060474908) (lf 12550627467) (lf 12550627467)) (node (lf 12685058205) (lf 1004413777510744084) (lf 12685058205) (lf 12685058205)) (node (lf 13282196226605860044840) (lf 7748524300655548481548) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3227993))) (node (node (node (lf 11208417415) (lf 10939105320) (lf 11208417415) (lf 11208417415)) (node (lf 10847144907794660253702) (lf 123157382332460) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132458639373) (lf 103360469008444) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130743) (lf 828753597881057318) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956871) (lf 123159128072270) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273753084066) (lf 1008919578443104310) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 118211661586583) (lf 1099000918718709842) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658067569) (lf 846774593460338738) (lf 8658067569) (lf 8658067569))) (node (node (lf 6641530511650192507012) (lf 1008901984243531800) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524279119897) (lf 122604673859592) (lf 66524279119897) (lf 66524279119897)) (node (lf 843843) (lf 747674509863337996) (lf 843843) (lf 843843)) (node (lf 3227955) (lf 103361072988220) (lf 3227955) (lf 3227955))) (node (node (lf 103914386186381) (lf 1008919576698273820) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663171) (lf 91265841004582) (lf 1663171) (lf 1663171)) (node (lf 16175112397) (lf 6567788569145960087572) (lf 16175112397) (lf 16175112397)) (lf 3178857))) (node (node (node (lf 7379382255801213173892) (lf 117660831105068) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7046766601) (lf 123158993141804) (lf 7046766601) (lf 7046766601)) (node (lf 131405532717199) (lf 14965932100) (lf 131405532717199) (lf 131405532717199)) (node (lf 113643749955258445950943288) (lf 990883184466690086) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88520417976457) (lf 136352529088632) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864341) (lf 963882483865796684) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 6936606350433440595976) (lf 121510733439179) (lf 121510733439179)) (node (lf 3383707) (lf 1098976173398622258) (lf 3383707) (lf 3383707))) (node (node (lf 31337759301653) (lf 8855274908481676066840) (lf 31337759301653) (lf 31337759301653)) (node (lf 33539064487979) (lf 765688908842614796) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 801717704049704972) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 115454224498756) (lf 3522875) (lf 3522875))) (node (node (lf 8117414157133615890572) (lf 810743593928343592) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007486189767) (lf 1004403883382341674) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911055) (lf 801722102901522452) (lf 16040911055) (lf 16040911055)) (lf 3309941))))))
set_option maxRecDepth 524288 in
private def p32185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c378871c8e471e141f4471d81f234c478f804d044e00b479383d90f223f3c37fc46f1e591bd624e84be8d2f018c20f84108d27167c13c804b04be01a481185ba89af1a5c3648692844f00cc789402d805a0f54789402d9e2600b42b6856920361e3437d873f044e111c07c8d310b2a3cf42c3856f0ad609fc128846705ce0c1418182f51b26384c7828ecf200a046c17183871d29089e113843320361e1c37987030dea03e469884671b263cb420f80f309ae01a237ac0f90ac709fc69844d78ada159c024804d2011089e2b18f390b2a00b407c8d310ada15a42b384451e5a107c22c84bf0992127428484ab02562bfc1138049009a40a2113c0f91a62406c3c286f10f22107c23687870de61c0c2b685671f9e3c7c113841102ca018c03582791cb5089e07c8d310ada159c6258c491e3e135c208847d0f66018403186ff044a396c391822704f2063c03545638b2a3cf401680f91a62406c3c386f30e061e1437887ab0ac613dc27f8ff51e6a384c30a84a9001214b4796841f0dea116c6c9804503de0334078827f00d11bd62938b008ac700b42b6856908c6111a016c0f91a62161c04d8d93005a3c4c1ea83e901f234c404d8d93005a029474a829f0b0e1e3437d873f07c709fc12740f99e26165479e871d0c2e3b3c30a8f350ac6158407c8089004200442c3856d0ad6312c3a48f3920160f8c3c2878d0de21bec3cb873f0dea364c04d8097012a02647938e95085e13dc81284b5099240b478281ed061e3f9c0b7902e8e9303e43a48f270136364c37acf2d08b61bd2809cfdb0f091d263a4900d889a3cb23a4c0f90e92364c04c8e950b2a3cf438e86151e6a00442c3902b0f1a1bec39f84b91c2600f4234902d1e0a07cc08080d48e93115437a471d81f23c4c80687491d2a0264052871ca017117c22990188e9340342258f13204a03e404480210022165479e85870ade15ac8098f05053a40b439b86f10e9240746c9809b02023c9c06a84530b923ce414681ef06fa0dfc193900aa03b403480e8f12a027404c6c9901d88b63cb2809c44b0022026c0808f2701aa114c0f98f38a01b3c4c1ea902501f2022400c80110b2a3cf42c3856d0ace312c81587850f1a1bc437d87970fae1cfc37a8d930136025c04a80991e4e3a5481685c91e0a1594216846d0b3a3c7c209810100fa05bc1e582248deb161c2ca8f3d01f23c4c815878d0df61cfc3c486f50e16409401080190ade15ac8198f27203a3a54806824f04a20a8c17382f51e0a404c767501d8f1a1bec39f87850de21d247898089003215bc2b39005053e1724139828b203a396a819c0890042004462580a50146027c74a829f01763fe412981c71c260b9c800815ea05f0664112502b87aa0f8a80ec2a704d103e62ca8f3d203a40ac07c8f12a05715bc2b6830505ea384c7678043023600a207cc0f90e7e1bec3c6803f07aa406a38ecd9308aa3c9a07cc0f9089600fc80e858704a2094c8068e95053e364c37bc0410202033a07cc03f07aa40742ca8f3d0b0e03e402080431b26384c1828fff0f1a1bec39f8ff904a20a7c8068e9481f300fc80e85951e7a161c2b7856d00520fac3c5878d0dee1bec38e873f01f23a548068251060a40aa07cc03f205e0424625902d1e0a0a7c6c980f90202384c06583052063071c09d502f84a63fe4815c2f52056384a816c303053a094a815c11b1d9d0fae1ea83eaa053104478f5027845e069207cc0ff03da045c07c80caa03b4074812c03f1e25407e06581d903c6089280ed01d203e3c4a811c2a701e2408630382c481ff07a407f80caa03f015c72d805500a6006c00785951e7a161c2b7856b189609cc12882e7060a0c0c17a8e131e0a3b3c171838707123a541129005033207947f38d92a03b016478f8f130e7e1bec3c683d72037161c1f4500fa01e1d22806c56f0ace09cc80650199e4e026c6c950178dee1ff431e50158cd205e41a35013870e0b8a808c797201f20343c2500d9cb60abc134500b85c63b3a804c40f1e3d401e3cb880d0e6d401601c829f2007164c12750018332064c1124fff8b1e00f41f54ffd8c561aac1714ffb821e04ea7fcc591060a094a7fbc66902f2139a7fac4f709fe3cd41ed8615021e12a27f9c13b1fe31cf4405c7e90e391c9e39387d51015021e04c80ca810b021c00780849fdf150c2a94fed9fda066c0af4fed822e08940ca815e9fd718ec2ae85bc9fd3026415782969fcf057c01081170206032a08bc119022e08927ecc59f1fb216f47eacfd50e85121e30184869fcb1524301848a9fc701840144fb9848e0c4c7dc4fe18a92121a7efc8210fd53f7640687969fb71bc43c84fd980023f5e2cf825e9fab20343ef4fd3901a1d227e8c16f04491ebe37b87ae9f9f16741fb4fcd8de61f823b0c6f70ec11e4e37987928e8b203c3a2475f901a1d0a3a5c75f10061d2a7e5c59f0b7917ae0b981770051179e2f585690bcd3f260ba817100513f1e0b5816900513f16031826a9f87151421984868417082c102869d070a1adc7e0c775104220427dfc30b1f7b046c1704fbb815e03d27dcc11b0c460b827dbc213043207ea7d9c215043607ea7d8cfb31f6e3ec26becd7d05ea36aa7dbc2fd05d23b827d9c2f91f653ed636381b707393ec67d88fb386060bbc76a4fb19d860bd47844faf891a2c0a1f2c3d507c9) (ReplayFast.packedGroup 6 0x2056019904a9027090c83e480f878e417a1f3c3d507cd203601e903690131724804480387ae3f3a3f9c03b1ff11f562c8902c81ff010407f46fb807a1bea3e9c65b0d191f2e1228fe885570f1c155443187b210c21f9c3d707e50fe61eb83f886630f1419842ad878e0ab2216c3d908590aa61e382a88f0700f41f244a787b6129a1fac3d707e90fde1eb83f687f70f5c1fd44a387b6128a252c3db094913f629e84fc88ef150423b472f8f061cba3bfc7830efd1c5e3c18716841f1f54107472b8faa1caa3cfc7d50f3d1e063ea87ca8e2b1f5438a400d8f0200323a0c7810e811c3e3c0870e8e131e0438447658f021d9237cc7d30df11f0e3e987c28f531f4c3d4470d8fa61c323d8c7d30f611fc63f987f08eaf1fcc3ab47538fe61d4a3b4c8090ed11ede40487b68ffb20544094777902a1dda3b3c8150ecd1d4640a87508fb320843ec46fd90421bf23e3c8210f8d1e8641087a08eeb20843ba476b90421daa3f4c7e90ff91f463f487d08f831fa43e047738fd21dca3e7c8030f9d1e9e40187a68e17200c38547bd901e1ef23d2c80f0f491dc640787708faf20343eb46ef901a1bba3d5c80d0f551b1641386c48fbb208c36247db904a1b123ecc81f0d8915963ec85648faf1f5c2b247358fba1592399c7db0ac9083e399820e8e5f1cd410746fd8e5e083a006c6fd00191be637c800c8ddf1bbc006438387860e0a1c2c3c3070913ee29e84fa89ab14fc26a44d98a7e136226dc53f09b511e62a0847888570f64215442f87b210ba214c3d9085112a61ed84a8a11b091484945538a86154a2a7c5430a9d41a61219068a08b151c8224f358b5a3cd2820c5c920812bfe1ef8afe9f8b18b47e2474387be1d0a7ffc3d51ffd1c0e11a87029ffb091c7fe41b1878606c23c8c3df0f211bc61eb86f0891715242454293848a0a4a14bc245052d0a5612282948a1b1514286444987be1122221c3df088511061ef84409f7f091c7df44858a921212241c549090512262a4848884d7090c13542678486099a136c24304d90a66122829885bb091c16e42e1848e0b8225ac3e109690996121826488230f7420844eb8a8e13aa274c54709d1139e2a384e685cb091c17242df848e0b7a171c24705c50a6e122829a88270f74209440f87ba103a205c3dd081510361ee840c888b0f7c222444787be111a271c54709c513962a384e49f8717dc7e145158a8a1452288c5450a21143e2a2850e8a271514289454d8a8615322a5c5430a9515462a18550a10f0f74846507586e2421a82dc24520b5160e2c190749fef151c7fb41ff848e07fa392c8090e4942860a781a28e631cc4107509f807a0fa284ec10f20f5426e2b9864a8f731f543dc476d90121db284cc05b04491ffe3ff863aa12f18ec1f487ff8f1a1ffa84ac10d20f5424e158809d052d42462d5868ea11f015c031841aa11b018c2d68412a11703a4072802887d30f541f450898aea007c13450878cbe42160b683468e5b1e0c39641a1846e0682841c16d0685201e4048806a103015c83fc04300f941f61578294a0f70f5401e8139206a0fa283cc3e1098941de0228086a0eb15d400f826aa0e7084410c81a08a9f08ec2a7474f8f021d3a838c017003e01f2837d06720d141b600d807ca0d70b94014828f037e0e7a834c05704d5419e2d585a70db541962de806b20c71f94383c7d30e0d418611b81a89fbf0d240b6817501051d567ef8754a0bf035c156505d836e07ea82dc5db014a0a6282cc6dd0c661ad282bc58b0b790a2604682888c0318042fe8584a0ab13342795053811a0a322a9c6e90aa5274e8278984923324644e980af14d9414649780af13cd413e582904d89da2c2a825c58b07d13dee22e845b08a23dea824c6cf0d8e1a52823c6df0d6941160b784e6a087084410c81a2a083024c146503f8c4213023c6c7d30f1940f61088219035140ee7f881388e3f1f4c38f50398b2a192a81bc3d508be07347ff86fb206b1e3c390c7810e4140ce2b885730d5940be2b4856b0d591d262d68748a0531b4436983fd09054096376824107a5408e2f783c701ae0aaa80ec5ef0c19406e1ee85490a8e104a80cc6ed1fe9402e0c38138a013024c145475b901a1d6a7fac5430482154a0d5c0e3020d069e0d3821303553f1609384b4865f0f1419740f981f21e1a1f3c03307cd3ef61ee805d01da104a79ac3330e912bfe04d84428fc320843aa47b384721e5e0b781a881ab174c30240d181a2004406a4269848609a23c8c09b08891d261218fc4890f152407684868e87026c223471d8b9e1792350c16d04720db40d441b18d4206c41c145f38d5217cc36d47038a8614cc2a741ff8c5a049c17041fd83fa08440ff46fb85ee043409d46f38b1a0942378c5a300a20fe234bc24f0d2701a4113c73901f3203c381402d9e76161c2b7856b0b2a3cf407c8d31044e00b479383d904fe1a5c72d859f00963c4c39186f10e860984194869304a20b9c18282f51c263ef476746938e721bcc38187e10d251a5e07c8d3104fe089c2ca8f3d0b0e15bc2b58f130d2e1bec12882e7060a0c0c17a8e131e0a3b3c08d82e305c20e1c0bc8e95200a364c02281ed02be08e40d446fb81f234c47898227005a3c9c1ec85870df51a5e07c856d0ace1a5c38e46fb8e7e1bec3c683e88e3b03e46988f13044e00b479383d90b0e)) (q (ReplayFast.packedGroup 6 0x48863af825ea43f004c01080cea43b0064067521b8026008406952198096480290bc1c7019548562b585790bd143c637090f0a42719dc31d51d388ce474a908c4f9085d483e2ce804d0b7601a424883f6a41b11bc581520b88de023c21652098b3a16ea903d1cb04a1481607c83e8a4070bf4128520180660fa407c8068a3ff3f6c3c283e8a0df1724837904085030a04019878f0f0e1c247e6806b06b2415a8fec70900d547ee7e9828ca3f3159c2b885e4a3ef159c8b9c5710bd11c9e30385e6831f05948b98727031d47d630385baa3e7173c3c851ed807e47b412851f1809a01aa0c2c03b030a09ec8c751e7807e479a8f7d0f70b7147b639c8fcd235947ae01f910704a147a604680b8a3cf441c127429b8bb6029414d51e580620bd43795125a24a16f28f1d0f70b752c5e58b8b12a3c317242164b17962e13b44c651d78b120bdc8eb51df8b1a43e437951dd844e093a8edc54101b6083a8ecc6470d1946ce08682f32365475e30b91baa3ab2c0c247891ca3a7173c3a151d18d1a2c5a8e7c593007e473612991cb8e7e1e341f551c9831601aa8e3c58d007e47168838252a38716741f951c189fe1d0a8dfc059082146f604985c9085d40ee81d8252a37719d431d51b9824e18b417251b780060014146874b059d1cee04680ba8e171c2c39d51b58cea2b3a8d9c1391fe21bca8d8c59d009a0fe28d7c03b02723fc412851ad8b3a415a8d5c03f22f146a630d8115094d469e0c48138a347468c12851a584a6468e31d87e90e79468630b863aa33f05540d2519d80ae099255bc3c30d3a1f62556cb091606124448e49c393862adc1d78aaca33700fc8ccd02b21c6093a313c62b0c4d465e70883051e65075e058822b03ad465610c8514a327031c11881faa32300c413d859105fa463e035822704a14636025803300d603e41f24fe3844a04847f1518b83861aac28851898dca1a428c3c0dd01be00a28c2c53321631b94858518380ea01bc0145181835a1a741c14241848215328bfc6e51fdd45f61db828521d945ee3b687788e471f5c39151798b260fa240ec3af103945de7e4802905aa0d1a198c35902c61954198517582f213aa8b9c6530d0104960d981f4824304940908224a2e312ac271516f829200a28b6c15b03e945ae0fd905d036a0a628b4c1b7077a07d28b3c1b70449442607585f7221144460db839ea14308bc7fc90a096770a5c2fd9110925f2cec49784911649459630180ed091144f60da90c981ce43220b3c1672279458e060843708d54586173914b1f61457e04c9138a2bb44741f551398ba20a5a86fd1390386437c1cf515b84561b7c05890f0a1ff1f6487f51598286054c01451578082032a8aac4ab09cd454e0258260a2a312cc260477d8efa07528a7c9e70a3e2c5a8a6c04300fd06c616481b0a297046c16e514982f213a28a3c16f09d14516116910484170a14105513ba276450e25586cf0a2145061f083df0a1d44fe31190389ff314dc10c816b02d2432c3898ff8a27b195c197513b8956143c27384390bd544e621c81c10a2544de00d815ea26b10cc8985133837a0892898c6c70d96144c897c21b1fc144b634e869b15e944ae39681d68efb1cac3be481d835a1a7440e81d6a253011406551278436144a892cfcd0ac9448e2558ff6a24302e488fc70f0f1d44762de911b9f9a1e1a88cc1fd1f6607ec88c8106a1d701c40144235846a43aa88cc04300e2440a88bc04320be00a288ad05f00f9444e24e84c0a223176c7f0510f847e154a886c4330a9a152c10886c70a2542fe12086ed217d442e0b681a4a1bf0a5c14985db21bd42ae11f854c88ef17b406c90ab08ed442620084889a2b35041398d14959f40645675107a1c60fa2882c5ed01b21c5a1c2c1ad0709440e0d981b500510e161d78384a20306cc0a381f8a1ff1fac30650fd8cc21b6a313c6270db50aae2f882aaa1f708cc82e50f98b7a43de7e68738a1eb1aa41cf50f38d9e139a878c0d70bde1c5a855d0ab01ed43be368839ea1db06b41c2c69d070943ae3748550a1d3174414a4fd18a8e3f420a5c14b027e00a2873cfc3086603ac073850f096600a2389c0c902b207da0c8c1910e4a1c4a872c25121c71d043c750e18d56145227ec6df0a3e06bc34d84230d6e433427e50df8386144a40ec6b70e5b1cb440e50dd842a087c0d150db82da0d2286cc05704d13fd63748ff4a1af06e428950d58b5a1042869c2350a99434610d8106a19f08d4299854ca19b1e0440d50cb845e053c0fb50c9886e029a863c433090d43161f6841690431a7441085ef050a08163f587e10eea0814155420b8d3a1adc10588110fc20aaa861c2350a6a1542860c23f217f14c42a850bd886642ee0e186ab0a2542e611f8feea16f026c06950b58dde1e12859c23f0aa142c611a8550840b08141c250afa0be0202856c69d0d6d42ae3d08710a1531ebc3c550a78d3613ea852c46901a1428e10f81a8a12708ec7f7507d8d361ada837c74f0e6941ae04e80a51fc1417e029805504491fde10787da8e2f03dc30687170fed412e2fb8488a06f0104065902d803201f280fc58f212d402e25c8ff6a01308bc8504ff9818200a27f4c3fd09d13f9e093862d05c53f3e123906a8e47163c3914fbb808a3f9a413c045203d2096121906e904700bc80548218dbe407240fc22b1f75) (ReplayFast.packedGroup 6 0x32ec22b880d1ffe30d43c792990e42336c0878134a39b151c2a283e11f8a30d464780390b1e0bd48e644438a86151c2a285492546305c9498cdb08864a6c5e7811d096a15cc2bc84490032026c80d8ba3053e105453944438a8e15142a4844308820084953c57909694a6e94d8ba30a8e15141ef929319b63f1461a85490b9e118c2248c8f19de008440684b50c4233da918d2310f1d4a6e2a291d2a527151494991d317454a4e2d0929325362f3a952c37d07814a8e2a28549254302942ed8448a53f188c171529b8d9a150c36b85450a92498c2e7844b199e11246478089014a00e460b83e50f1e1c3c3a0829f017203cc5b8819d189e1a542c9922b049e0d745445293821e00d4931844b08c6323c677928f839a04d4946c80b0f160f922d0c5a119cd4a1e00c80caa0b3151c2a28fc5097230d417b8bce8b43323c2d08cf70b1e1b5c366868d251e4a3429b844b253e150c2a38545108a4a4c49b899f05ce19e48158c4f0f1e1d042f88bcf098a19fe83d8fc5250d17c6173831518da0edc91545a1991e4a3c946853708964a7c28b8fcb1696150c2a3853b0a8a152431884bd096e2f3c66d803d021e13342678ca3210e2fd449b87830f0a1e3c3c5875f0e421f0409c83b51326266c27a869b0dba416440b8811100e1f6433f85f10b420d74948c35304b94a3e2a1898d24c632ec2a18549251e108c4c9528f8a8615144cd528da53e4a3495047fd8ffa1aca946d29b19de150c2a29291251a085c10e92a318da07e41d98319251d4a8e1e4928ca5374a341e4929aa543150c4ab529f8a86268294dd29b251e33dc1818c6ca5374a6c5e78cef0a86151494ec15b25214a6e67785430a8a4a4410b821d025607e41df812b19ee4a3c17b8c35098e4a662a3854524d146368c68b70a52f008400d811b203630d42b89227089213e465d529588be0faa8c6c27123194a4e4d0896d0c66267a946c5430d9a1b5c946868f19ee313c4cf867919cd4a3667785430a8a4a34948c937133614744d0528da51a4a3c10b821d077e056c0fc528f8a8625b2946cfcb189e08842a386d70a920bec1748bcf186a3ee467384bb0692421c66d84cd19453f2e2a185471f96265a945d26319750aae06d82aaa50f043461a4b8d8a8e15142a18b2b0a922c745898aff17193f2e11082171f964a1c0d25289a4d2131a943c155189e150c2a38ac70d9a150c2a386d70d2a2cc41ae8a40a4d71ef43c34fcba502107c935844b1f9606746738bcf191e1e0c942c78b25071f0427852818a86151c582526b8a86151c58985430a8e15249358b1ca4ff1134667526ba4c632ec92ec5430a8e15142118b2aa09f150c2a389290a86151c2a48b1d091e2c4a7e5c5430a8e265a5c6c423197519ee33685430a8e413a184c5470a922e8c2c58b9b061249ac93f8fcb0cda19f433d8b85063200fc1f487850f1e1d7c384925d169a45145c6908716fa48d4025832900d605f41bd51458f1e1c248a2525d863208842a386d70a92010c0ce837b227e0d2c02b908724f145168a291f09f970c24935927f1746162c7e587e50f1a40ac225926324ba12f45cf527f9746151c2a4827d170a09cc13f8b7d169a49f602b90870086067493cc415010549ae1848b9b1746162c36686d7174e1a3433a926b05ce49e493dc03f212d49e62a385450c2618545cb9277823a12d2937c7e90fc549ae2c58acf24d63f2c3f2878d007e0fa2935d26b06062e1a935c27d07922e12184cb9b1746162c36686d716f200f41f4878f0f161e1c39087410fd23f349378ba70d1a19d47e5827d170a0c241828ace8613475c5c1867524d60b9c184863f02762e1c1db87f2a4df2de45d186cd0dae49bc3368695007a162c1f487871f9a3f2c2ca878f0e82151c2a483c9170e09cc1808b7d2456421c14e8b8d170216742e892758b6e49c630385e2a4df2de401e858b07d21e1c7e6878f0e821c849378fcb04fa2e1493a9271159d49d6935803d0da608741738317061a04ec5c3839d24560edc939c3ab15f949be5bc803d0b162e6c1f4878f0e821c8493586d30a86151c10e867d170a49bc1738317061a04e409d8b87073a13b491583ab15e149be5cd8b7924d649bc938d0390c460bcc5c1526f8a86151c09c926d89da2b1a935c5470a8a0424087810d172e2e0c31684b485e30bc409d526987c23f12933c329059945163c38fcd0f1e1c243c28fdb0b3a483c91c804d0b7645140345265971a421c5be52638a8a1524930c5cf0881497e02c840c9f97162c2a38549235a2e348438fcb16f94976229845f1721496e35581c3073d186630c869d059d435603190d4a4b31b8c34a5257a23616ea92ac58b24a719f413b85bca1a30844868423f847e45fa928c37d0531493e028825ea423023c22b9210a49b10bc2b084a8a47f0a8c91f47638f621d8a925c4a700120fe2924c3030546094a923c67509dd49162e885e8a48717442f25241855e44e291fc30103963fcc129523d8b9e1112045c3db0226022c377523b870e0b8a91cc59d009a0fda91bc33304d548d62cf9152a46716742de52318e4204e28bac66922e948be2058413245b016420f522b807e094a680c03700623402914d0a907d5441e2c9803f220d489e08a861b0951489600582cea447165423391c18b9e17a23b2c4652381024616787650e69013e048804f0019))) (q (q (ReplayFast.packedGroup 6 0x323c0058ba30a8615144f18537162a116c6674b7185e21514005821716e208740fb854313c52dc61788c8f00162e8c01c8331097a33bc21383e516971e2c3e885228eff164c91542f186622d2c6778ce7088612f45e78189189e002c5d182f103961dfa178c331169633bc25e8bcf096e336c0878c8f00162e8c01c82f108aa0f943c7870f0e42023c09d80bb016e03c45b882e7066212dc66d84bd179e043c647800b174600e42c9923f05e60a7c6368c35182e188c91d4b718662339c22184bd179e061c5b8817d171b004c8364b4b991e002c5d1803905e211541f2878f0e420cc42a3854509f2336c1f08fc5097630d45e7810d039a2d2a3e6c5cf08910bc665d82f10e6a33ba178c00b17464a8c60b8c8f0072109c1f2878f0e1e0bc45e7842700162e8c9518c17011a323c01c8331088605f42a285490b9e0a7c22480bb002200840e381d102be0c6c63642f1884e002c5d18c8f0072073414f873a8017339c0058cef05e214dc5c6800b19de110c19884bd179e061c5b884b723191f2624f87d685e3002c677825b8a861514234853880170cc4221817d0a8a152421387c90f0a1eac005825b05e212ec0228cdb099a1f34651929702bd0bc622184270f921e3c3908517191e151c2a28bcf098200f40c483e11f8a313c61a810d19ee31b40e782f099ef0cc422185430a8a0c5c67b8133159214745684cf7821a323c01e8b4a84b7109c3e4878b0fa21e3c3908517191e151c2a281c70a46096c5e784c1007a0f847e28c35021a2d2e179813a84b70cc42a284bb19b613e48e98cba8017109c3e487850f563f74198854504b612ec66d91d3197613e425284a30016158421747cd86621b3410b831b06320f4a3e4cc8f0edb00fc1f24427991e112c229928a84b7151428b84c10a8e0cc431084b500422f3c1f08fc5186a0434647803d07aa08842a186d70a922c745828b2b082a421c9178bf5069615c457084491976109c377825b148118d602885a307ed17c65fa804304e22dc2198cc8f0662112c931927f19750cc6647803f19ee163c1f5878b0fd20cc430a85f10c6a0c1431d463599ee0cc431a85f08e6b118c9314635888618542c783eb0f0a1eac0878735094d17c667b83310c2a3f2c2c783eb0f161fa43c787410e1e110c2a18547179e18d43e4863d0eda33bc673867909da313c5898ac70a6e17c44f047c98c6a33dc31984430a86151c67384ed166518d667b83310c2a3f2c2c783eb0f161fa43c7870f0c6a18ec3b68cef0f9a33dc17e8c4f0f920ed43bf47cd8d9a150c36b91d08f9311a42318ba31976023c05d83b30eff0f24636476d8a8a152427c851d19764a8c93184670b9e112460b8ba301120a7c05d43319f9633dc2c783eb0f161fa43c2875b0f1e110c5a585470a76151466d83e11f8a30d430b804f179e12e467383310c330bd431d433199de33dc30b844309da0bd42a185470c7a2b1c28e815b13c1013e30b87210b1e0f5417b86fb021a18f431d8229035e186416782cd0a3a13ec1d781630f921f343b6877f0e5e0cc402790ec9f97110c36685430dae1514673868d166e20362a185470a8a13b4595473589da339a33fc059203516868fe87348887323c673867f101a2e8c2218cbb0b423f2c1108547042e15147ff8bcf034600f48c683e11f8a12dc61a8cef021a114c3c1878f0e420bcc09c518d8b2a336c26084cd08d2328c02c917320353ffe33f8443197616847e582210a8e1b5c2a484bd097633bc66d845309f2133401f8ca307ca421c3c28bf50f56489c61a8fb9069206748c6467f901a2e8c2a185451ffe33bc234867f03de14e2889d0170f1519fe67b8c8f0b1e151c2a28bcf060a13141f0867e9fff323c8898517088632ec2d0854308a63ffc0aa8abb251e33da889c51719ee112c647858f1ffe00fc1f5878b0fd2444c947c2f5186a48c694c84bea22720345d185a102aa054c0a784431976150c2a29113186a4a6466d91cd89f22b22889c6d3043a0b1c30b863d0d5e31b41e083a1013244e415e80869fff323c67b85470a8a2f3c263803d1ffe0f847e2878f186a1c8408682f7027120364068c8f0072110c65d91cd19de115c2a385452226336c1f08fc5097630d45e7810d251d444e2d091cd191e00e42218cbb19de115c7e582210a8e1b5c2a484f92226055467384cd1946421c1f287850f56489c61a8fb90c460d241b89038a39b323c8e682e7097a16542d08fcb0442085c25b8cdb19ce06940d184cd1946016480d857306f2192a8e6c4bd179e00d48e684b719b6043c561d28d027120364068ac319dd416622a83ea9587416467b84431976023c2d08fcb0d9a150c36b854502aa12e46478cdb19ce1a3422a80390b1e0fac3c28ac3094248c459b85430a8a18cc59c52318a8615145644ac38a92151c7e584cd1946421c5fa87ab0c2a110c65d83d90b4212a437780490096406c5b88597033a1f5c62784250cf20bf4561505999ee151c2a28bcf006a473494983e11f8a416461a8c8f021a48c47ff529399ee2f3c8e6803519b6043c6478fff0f1e1c841828138a39b110c65d8451199d2036949880d088632ec22b851719ee473425f52938072323a406ccf70b421b342a386d70a8a20349498cdb07c23f1461a815519ce1a3415182f518da2b3c33c83c9189d4a4e28b86f4901b2f3c64781cd0886) (ReplayFast.packedGroup 6 0x99419983d285a3002c2a48bbf191e023c2388bb90b1600e422a83eb0f0a3f6c3ad8fdd178611bc1fb8635085a00240248ba90ac2170c2e48bab055e204c132837d06520b445d6838706662ed45d782a304fa27da238c4711771159633a912488e32efc22a80390016162c1f58bbb0a92151c8438ba908e22ed43c38fcd0f1e1d0438787851fba023c64782730b76181c2b2842d0b86178c2ca8bd306061bca2b2cbc3176a124415180b888e32efc22a80390016162c1f587851fba1e345dd800d0aca15242a390871752023c1ec8c8f17921ccc216869f07461e1c7e6878f0e1e115401c858b011e323c5a285170a86151c29d8bc308e209cc2de85bb0dc2193c24887db0fb202dc3c08811035e13ec35b849f16652f2622a80390016162c1f587870f4a15945dd85430a9217242128bab17922f0c24b89df015e2a0a5e4c5470a9214dc9228567245d15965dc800b179215242a38bbb210e2ea40478c8f0b1600e422a83eb0f0a1e1c7ee87ab1f9a10bc92a85610b862ebc2b28bd30b2a12dc5e384a9022a48bc5d68573061a192c33692748acb002c5e486cd0a861b5c2a286310cea1a3459b400d801a15942644c8f8a8e15242cf859d1752421c5dd4c35986a19dc33a8c4a986b33ac33e8c52979f151c2a4859f0b3a2f948438c94894315842ad924a87e312841f886ee8deb162c13f85bc8cf7151c2a4859f0b3a18665f0908718e9159637a800d00161b3436b868d0cf631e46498c870cea18645f08bcf0b3e19d42c483d909f2320c60b8c350c2615947e68c6d84e616f230ccc93190e19d42c483d90a8e15142a4908718ea16745e784f919060f847e28c17184630d430987d70ff218625e7c5430a8a2cda3cdc543161519ee00686f50016162c01c92950f0a1e3c7ed87410cf61e6c33b867518962f3c13986f305ea48c46174bcf8016151c2a48bef210e10544cd8bef196632ec5b5923908de331a3cdc0390b164a543c38fcd18da1e6a4cdc5470a922fbc8438c9c8cf7002c33d859f0b3a313a33dc00b19d600e42c592950f0a3f7465f8bcf0f0e3f343c787091fb60f543cd867d18a612fc60b8573191e0fb43eb899b17f2105433d8cbb16ea09fc8f84cbb80860674651c0570105266e1f685430a8a1bc431a84ed084a266c583819d0835323e2a38549245e329a636c58b0aba167c2ce8c4f097e00e42a385450a920f847e292950f161fa431d8c6d210e0bd46124c6d85ea2f62627c5470a922fe48438ca6986b150c2a484251649305e2a3854524ed2f3e2a385450ac2184c908927719bd1e6e3cd84be9747046c171479b8a8e151408e84b50af215ac2c592748deb003400585470a8a33cc2c4879b19161bd466b83e11f8a30c467186170cea2d8e17a90968deb003437a479b8072322a178c5470a92167c2ce8bf1210e327a096c5d10bc50036054800b042e08740068bcb177e07dc22b808f025a1e6c5dc858b00724a543c2878f0e1e02ec0e882f117691e6e22b82e70b1a00dc3a7873f0f1a0fac5dc4767978e109c5d6474f8b1a00dc129412d801a04b2221c27d0de504b62ca80a9053e04b45d5442789f2489a178c7ab1fba115c1e082f1178e13e490892270b922eb41c38baa85e316543698547043a15141f08fc50c420e845dc9039048a17442c5803907d619b42c285e30f0e165c30380ad9f9a16da006c00b097602b4213808d05e2338c66b8cb719160f6c2e4858b007211541f587850f1e3f4c3d58767169230c408a861b094e00343eb84cd0092165c80d8c9e85e3002c25d80ad084e0234054821d0446029c36686d705e232bc6598c790b1600e422f83eb0f0a1e3c3d587410e9e15843cd8c270c460c4c81c8695200a0d3413984428f3712ec65783db1966150c2a38549022a489c253800d099a012464a901b07ba421c2bb8be500962d8c021802908d6051c4ee851d16311d3e3d58fd307b602343b38b49184e045430d84a7001a1f5c26680490b2e406c64a42f18b920bc464184f924221e743cd874f0f5e489c611876716910bc62e484570b1600e41f587850f1e3f743a09211053e0bc4802827d0792311a5b8c37f20812d26311811b06260b8a3b3c37d053e414a213c5470a9230146048c0d1822304c2c5803909f241643c287871fba1eac7e69211244e156c2b08bfb0946188c18984cd180e40e4843866d17ae09cc82b42f1806e16343c2878f1fba1eac38787412456093c13e827304fe17c422a808f017602e4078842718d2318427c82f08be33174177844285e318c491382f108872f946218c2706663ee2178d22708aa023c21580bb085e02e42b080f104560364254811102260bc4213c1d116da31345f88331833a4202178c53b16920c1c3b38730815b02a4178400b8662002c5d18427015a2f3c25e829f182e4a8c178c595025b11ac92240ad815a0bc40058543042e08742a2812b025a07dc4f1412d994602b621382f1191e002c5d180390662110c05a80ad0b260a7c1f58c170f0a4a8c2e885951fba1eac65d85e9085e158423584bd096e2f3c66d812d0951109e1788c8f00162e8c01c8331088605f42c98b71038e333c5e784bb097a336c677842703a24a548cd8c6d0f0a1e3c18d87ab0e82489c9158c3506b63ee408d8c4f066617c40af4ccf96e2323c2c9800b174600e4221813323892dc65b88ca385e2)) (q (ReplayFast.packedGroup 6 0x1b5c6418caf007e0fac3c2875f16f21a5462382e9227e30b25bcc00b079212ec369821d18c20bbc6168b491f720e7c19483330ba202645f582970b3e2cb61398adb854e097255cc031009641923a2c4f9001a0c2400187670a861514583804505ce151c2a48415083e0f74843922f00b215dc3b08ab90e8a067455fc10100f92ae62b986cd0dae40e41e486948ec301143698221043a1b5c08d8b491f7200a41a48099033a0e7c0f6815e8e8b1d1417482f9183d1d1661c82ef1839000e3b3800d00161d148768b8b0cda12ec2a291d3097a31e46418c8b09f21d840018c7f0976320c27c82210a8e1b5c2a28549089e11bc55c8c7506260c648438c23069630f45f0832b15b5000e2a291d318f213e433d858d0a8e15242258c7f08de31d48438be104e616f43ef87e71fba1eac3a082510006001492647618a8a15243238abe8e8b43b45968b790ece002c2c684bb04421b5c33d8c8317c246641a48c3d1f72308c30d811506560b343ae87610e8a1cf4130800104a1466618c8acf190e46340be819d16be00c48c7c04b231d46362a1854719ef49b44b64b2d8ece12ec8768c830a92151c84390ed19ee1d9c0068b8b187a31d42a291d318f2002c25e8c8b09f2321c2a385450cfa133459650ed96f2002c7f5c58d23d532be66b8453195d33de5bc800b0b1a1d9c006830923d615148e983190976150c63c8c83097a47346454b798ece0034005827d04e609fc184804516f22d4c5ed819d0202021403e805908292de602285470a92421c5bc8b59177f040402b8cf696f30c645bc4ba9833a04048404b798a92151c8438543082a2aca3b3c00d0016151c2a48b790b1a3fac5dc803f07d21e3c3a08bbf0ece0944139827f17522d448438057008240160808cf6977f002c647800d16f216345dc803f07d21e1c7e68bc30a86151c2a4866d0b6e1bd42de860716a209cc0808ba9155a2eee84384148ecf0b9c2a291d3177e2ee42c6803f07d21e143d58bbb08d22f2c81c86210c461d9a5ddc58d177200fc1f487871f9a1e3c3a087851fba16542a291d3177e323c2a3854921da158430990051756024c5e1844d085a11bc5dd9087175209cc82b8251224b19b41739038a1db15148e98bbf07b2163464787850f0e1f5c7e685c9200a2eaa7f5cbd3001a2de40058bc31fd62ee2802c58d191e174487691f50bc93fae7f5854523a62efc1ec858d191e00fc22683eb0f0a1e3c3eb87410b8617245d58099053243b412882f5060640145d650ed84e61f2c5d4506d8a8a152404d8448a00b0e1c5da4feb8a8e151430a8617178e49a45d6430986122e2a677c58b20561e2c3c387e91f9a3faa5ffc2a103a202ea5fdc02102bd20063c7870f23d1003601b800d254633bc14f82a31756002c931844b0b1a4a8c60283eb0f1e1d0460086cd0dae0f245ff880104fa094417e82e918362fec7ffc6231f971a5481c4cef801a498c2258037001616347e5878f07d633bc63f4fcb8a8a00342a485cf0892008400c80890022498c2258735006e002c2c6870f0e8202ec05c824f0e9e0cc4078827d04e60b9c7e583c9038e3ffc0af819d16da07445ad4fff979607445da4fcb8a8e15245ed8b59210e33de20a808099df151400685490b9e112404492630e6a00dc005858d0a8e2ee46458cef0e1a1cfc127833104fa09cc5af8c3d24fa2f82677c67b089600dc2c680bb0172074462b8cef079230f413e91e3049d33be2a1854919cf12445414cdb85460c0c3a74ccf8236057a64ec115059d2f262378634968b446c1f449f787d621f688f80ba888702b43c343e38b3e012c13c825e866316341f142d18b160faa006c2d1001a0cc401b844288e3067403e4443897a0a8c14f84430016163443e87871f9a11c463883c918a630d413e91ad20ae167c62744718f161fa43c787410016163423883c90f0e3f342a38549168a09244fb91ad18b2421c5ee859f20ad2d1625c8c610c2a1e2c3f4863b13ef19d463244718016163425c86cd0dae1a3c40089f718c211c461c49f783e20f0461a8acf05fa0bd45ff83871839200611086d705ce1bcc13e827304fe2ffc61c8bdb16b20c3c02b82af068e0992221c00b0b1a12e436686d719060a8c62b84bd19261a3464386150cea27dc567863b062a200461e8741088527de17e864f879230f2198c00d06620b421f8c5d105310cc625c84bd006e002c2c683f1197e324c047845510fa1e3c38787410172093c078827d04e609fc6298bf906622dd21f8c037001616341f8864f10fa1e3c3a0824f0e9e09f418182f5183e0f2460e464f801616341f88c79190619ec61183d9022a186c17a874f0e6e1d6c3eb82cf0b8617241be8c0510262f84139864e910317243eb487da0b20fac22d8caa88e3185417e921287e300dc005858d02360fc4238830b0c9e09cc13f8be117ca2d4c22a808f0086067482c815f0f1e071c38780ba88e300dc005858d04421b3436b83491f721a3c2388c3d18862f6c22a8273233111c6366821704fa27c44fd835313de0c3c1e943f1806e163408d9299048e02a41118547043a15142a4908708e2029c327827d04fe27dc61e8c47188630fc5ac83d508aa023c021805707d600a43c2888110fa0fc443f49f786161b4c10e83330fb7452c34fc3c9073d193e2a189f888e31b3410b85d1055e204c89c83870032) (q (ReplayFast.packedGroup 6 0xec14f808d04a61cdc7e9875b0516158433d44a997c600343b38ba9022500be2cb859f0b3a00bc2cd867f17c6157c3b385b10df212a42b28415197516c62cb859f0b3a00bc2cd85b105ce19c42b288750f930bc462746718cfe1f6a2afc59f0b3a00bc2cd85b10b2e2f8c17982fb0df21f242b2402f84fe00ba12ec4b5098900be2cf859d005e1be425485650b620bcc12e44a985d216c2017ca4500ca16742cf82210d9a150c10b86d7005e15940d48695031619f44cf402f948a01942ce859f04421b3410b86d704ba04ac0c381a3005e313c3468675129900be311859f0b3a09742d882e70b2e00bc5f1833305c2006c91b402f948a061c017855f0b2e19c4384878f095129162ce859f13351be62a385490df121d617e85b18b3a167c2d8899a8e5f09fc128467b86520ccc612810d059916ce2aa855d212e0fa42d990e48b6316742cf85b1189e1cbc33d47db97c61f2602b92368e5f19d42aa855d24f516c62ce859f0aaa15742cb85470a8a16c436c83e11f8a12ec3108c8f0cf612d401e810900360fa483d901b0f0a061c5f18b61184a1d6c39747b1807604e2397d26720d11c8e03e8101022516c6391859d0b3e15542ae85430a8e152433d872f097a323c087803d20f60fa43c2878f0f561c84253813b09da071c2d883170c8e2cfc8e383b70e6731648438bdc8b63165c2a18545114a229c56786450c82161429c87330b62177456647338a862832397c49d0e461304095825c8e47167c2ce856504fa15548f5867a8df330948438bd88db3151c2a48beb210e326a362c27d04a11a7e02080828ce3406c024806a8b37151c2a48b61210e2d4a2ccc2fd0aca16641e48c588b33151c2a4840b245a406a2b2c5470a9230fc8438bda870309fc8f2425d8222000c006800b0b2e15542cf859d189e044c12e8be317b2406c02c85a116a600c48f2873f0f1a0fa433d425d8016151c2a490870be2167461282f50a8a474c5e7855d0ab6301c04983c918b20dfc14e828d236e3f4c39b87d48227151c2a492648223003400585470a9209742cf859d24ca002c12e859f00061674627859b0b3215742af85970ab61d9c185811b0a8e15142a4804523a62f3c2b2811103da057c0ce869f17c6107c20541118b1a0c2c94c86d3043a14ec1cf914b06662d1c5f58be317ae2f7480d8093053a0c0c02480590b422d4c12680310e6e1cfc39e86f91fa61c1c3f4811102264104145806b00d20e0406b822d0e5e1b14338863a8acb002c2cf859d189e157c2cb858d0ba21b6404c8be30532406c1c3805917ba16845a983030062094439f878d0953205433d425d801616343b3830b02364a64001800d0a8a15945d38cdf008a474c65f872317f209cc3e4815f03da07bc67984f9095217448af82a70e663efc194825d0e8e1d7c3c687df0b76181c2f3844b2056324a399c56b057e178a254cc712532337c1ed86d3043a306c1cf85c9053a0b8c30987d70e661cdc3d8824f000a12a23e4c2730a8a474c65f929919be0f6c2c6817d033a2dd4018804b00d61c043af825f246a0a9c1948fbf22be184c4408c1a8e4715148e98cbf2532337c1ed804500161634185811b0da6087412a83330db2313c7df914b18360e7c2b986130b9207b483487d702be2dd4380817d04fe00c48f845658aca1a7e3b383330616452c369821d0d3e1d9c00683090db30ccc7df85790f9515963b3830b0006003400586cd0dae1b640be819d0d1a2ae42d085650ba2457c04c82a705320e1c56287230062012c035825f0ebe1c02391cb6b0e462d6a2d0c27304fe2d4a2b2c54523a6002c2c692990b422fac5f28bd717de0f6c30a85c90ac916862a291d3033a05f4005858d25321f2433a8c11196633545b583d90b921854018804b0b411f260ce92990016151c2a285bd0fbe1d7c3ed8329246a09744fd8a43148a21d45aa8b69050e1f223edc30b0da608743ed4ab98b1a2df45cd8b4d04e619d455c4ac597ba2fbc391c30323691b663b3830b0db24a643b3811b0e8a002c2c6800d165a2b1408d92990da608742a2804523a6057c0f6839f05c6184c5bc8c6107b61c8a5bcc54306060a7452f47238b1a317462b85c9007e1c8a562c54517023034022861502be07bc0f68c1318020c0c35791d3158a3022596c00d22be0c2236cc7670616046c94c800d0db2088c2a282bb25462cb45be8beb17ca01140af81ef03da2fc45ee84f906061abc5654b2d854e002c2c687670616000c36686d704e62cb433a868d0b7a1f7c3af825d06520dea596c767001a002c5cd830b02364a64022815f03de07b4596861519a92cb62c68b2d18ca1abc6714b2d9966150c2a28ac5060631a463084f916712b161ec85450a9218f45658ac50ff210943eb4adb81320a5a178c62305e117c62e887ca85e31b3436b8fca80071d9c00586cd0dae000c17385f10e8a12f41788c4d05d23ffc61842f1897a322c01f858d07d21e143af83c9097a0bc4369821d18d20bbc6188b491f720e7c19483330ba2026414b8b2d17e11d1600683088be3000c005858d0ece00342a2830923a62de43a28bcf18f200fc1f487850f1e1e1c3af87411f9a32bc62183c90be2317413982ef049e309c14e8fb918120ca42e8809915b60a5a657cbcf05ce163413e82e90b7a309c336913e96f315148e9851705ce002c2c684bb0d9a) (ReplayFast.packedGroup 6 0x151c20a8b048b6304ac2b2c517098112a61ed81130b1600f41f4878f0e821c8409583ed083612a42b285170982151c2a283e11f8a16c45b58c2f05e61cba2d8c5450c42151c25a810907c23f142a18189030e2d645ab82f30276073c3918b5b062e2ac22b2c4a90aca12dc671818716d91596254811307da106c1ed858b007a0fa43c38fcd0f1e1c243c285430a8e15940c38ab916d115967ed803d0b16044c5b5827f241e331a254c12b042e08840d1811307da106c2a1898487b7044c1f682210a86085c6438a43025612a41ed8b5e8953290c2a385450aca320c31084b50212004c189805702260fb42c6803b095216c409c880b0e7a094c36c900517151b66010829f248230122d8c31300ae044c1f6817d24f115965218c8702260fb42a384cd021e163401d84a90aca48fc62b85b1031230f418b8415156116c6087803b02721c6c3de84f08acb0c4c02b8b8b0aca1b642d84a43990e044c18983ed001a1d9c5c584bb19061334940841b093e321c36685470dae067434a8c3d0cfa09f45214b4d8c46192a5a3c03b1fe60942596c2fb13dd2316157838721b215c414a48c38b2a04b23cdc2fb04a11d862ca90390df315e42f1449f8082127a2cdc7d70b8641b2250c2f30602307a24fc057157d0c4e1898bee87af05f403e431397c21b64089802f0d9a1b5c2c5803f0b3600343b38b7d06262fac25d868d093e1e6a189c3d70a8e133446188c507d21e147ed87ab09420fe43eb8049009a185430d8b5317f22f6418987608b3700fc2c586d90226150c2a383e90f161fa437c8bf10b362fac55cc4cd1609166e2a3854507c23f1425b859a8df31b642a18547160a145c01f81130b160fa43c7872102561b642a185470a8a13345f583e11f8a2f64264810d0c4212d4009801b0df21c8c399c2f320f51c8e82681330c8e2aca37cc10d026a05f40c3808316a51b66089867b87da1052327c0210026032a30cc00107d1166e5ec91d717f116660e689d48acb01045c5449f97f219d45f742df8da6087402b8333246e09942b982df0792127a254c2fb0602193c62b449f855e0e7a217c48d147d0f6e0d1841b030e2612089c42f0b3609fc2c685470a8a127c3b381130db20f847e284bb0df2313c2af82f523d5044e24f800d02261d9c217859b0062163401783db0aca313c30a84a917c618643eb87370e5e0c0c55c85730b3118662e1906d0cf63252254c565189e18541ed849f001a044c2c6842f0b3600bc2a385450a92421c8e98be50e461f5c2e185c917ae026414c84a90e7e1e3430c44a9885e166c018858d0e5e0e0418186f9070e12a2391c42f0b361e1430cc8150abd159624f80028abf151c2a48618893f127c4cd44a98a8e1524399449f885e166c0c3827f0256085c11081a30a862522217c49f022601042178bbf17c5127e391800d085e157c5f1849f18b2015c25485730ae2088436b90390aca2cb414f8c07055e204c132838706de0d1a2b2c2fb07921592596c54314bd1c8e0068035085e157c24f8c590b1a2cb401782e7062e159413e91e304a1127e24f8113095215cc2c68722893f10bc5f180570abe12a42b985710082040403e858d02fa2f8c00187cb0076127c1808c07053a40ea596c4a90c0e2b12391c00d093e1c8a562c5670ae2178a391c03b247d127e2a385450212043c25a86d8885f15242a3908717c22b143b3858b007a0fa43c7872100b2157c25485750ae615142178fc5096e12d437c8bf1002604241798139027605f40e68722885f15242a3908717c22b143b3858b007a0fa43c38be90f4a12a42b88567085e0404089845b01e2178c303849a885f2b143b386d9021e15242a39087005e2f844cd858b007a0fa43c38fcd17d21e3c390878500b2157c25485770aea15cc2b88567085e044c91f8bdd0bc6181c2db866d0cfa192c18b8564885f1d9c0878fdd007a162c1ea802f20da2f942268b2d17ae172404987d7085e127c27c904f08d22fc2596c0410442087404c80290532455c09481c7070e04ec1808bdc958b157c440c12b000519c60f691288abf12a42bb85750ae200bc2a38549189e1624338855f210e01644cd8be10cea2b1409588810df200fc5b14ac5989e19c42a385450ece131401e8fc5212e0bdc37c488187aa00343b381130086046c836803f00522f941f480990f0a22045eb46718a8e151430a86170db23f1437c455f97c6313c2c484a90ae615c4017855f0ce200343b38113182e41b436c8c9507b61f5c33dc5c90f96301a338cc4f0b1200ec18286710aca19dc13e91a28ce32f8c02b8c4f0abe1d6c182867b04ca16242548571005e0abc6038c75007615142a483d50fae172464a906d0882044c225829f07d6438c3f9455f8b121fe433883050abd19c63ef86710b1200bc4cd86750b792ae617a82fd0df215943e4c3331f7d19c600681130ece2f8c13e8ba90ac912a625486f90ce2159455c82e705fa1f2255cc67f18ea12a437c86710aca09f42c6867f007e094439f878d1572044c82c9295192a1cd464f4ab9807e163433f85450a920fac2258aff192a113464c4a45821e469a254c67f17c6015c11086d7058e12a41a3826a90eb1d6c3eb82cf0b864942254c67f17c641a425490d88abf46ec4cd44a9895216341798415054e2f8c02b82af180e157c08987db808216c608080808abf))))) (q (q (q (ReplayFast.packedGroup 6 0x94206ac47b01a94b6e7e381a880db0f9c019806ca5b300f480f52d78ef61d5c1554faf9f5e2c2296ac58d23014aae32992aaa5a7164c8cd52d189d2274a7fccff90c154b3e2198484a59b02fc0628fc8a3030a7c8c052cb8426087c08352c9861e132226ac65309a94ace1ee84168e5b049c26246b78e5a1ada8aad1550a7147160de92b29e4711547914b978b4a47121c1c219043e029c7e34203972e080c1c14fc1816220723eec0b1091e36823bbc2c90fba1ddc5f443859f820e12295c52b21ad2a7e06c80d7153d4b1e1808e38a58b3cc433a8f329f433cb47d086771f3d42b616990ad07390fee02883faa587010403f51dda3ba01aa12ec52d04b9493636a924d16c14b062768aa0a57f047425f52bd8752273a95dc617193948ee36886d524754ae687b824ca29f453c59f52b785de3bda95acedb05ea3d827accda51eb211547a552b389661452958c62305c14abe07184848d2f00c434b52ad977e274a761cf091c120bdc761524fa4ca493a955c65515c106b60d781ad15e94aa628f851d16294a6e04b8095044917562ea8296a52f028411250ad84320d1a7d5c6771f553f067e090aca52b175414a526d8a5e49b2917d22f08294a4e2b985790c094a3e1f083dd22ea21fa659c39b19660e72256c4ad09cd4a2e25884330a194a1e022815ea503172c2f1527f8a6e07f293ec243048e0d123becbe9075e06b43be527b8b96179293bc0310d260cc2926c3fd24992d862ff8b60a4eb005c01280d2a4db12c45c052678a6242aa0bbc4e709c605dc207526587c20f742714885910622142c2525583c2034a16bc2d7068d494631684c4a49f17ac27446bb858e18ba343c4ad20891a0e34386bb0d05493625684e2a49708ec2a9523f813a0a5a91dc515043213aa91bc69b035e1ad4396c72d03a948d68be81ad0e631ddc398522d870e0a52915ca9b091e2a7a910c0b11375484e1699014a42305e41a5520b833a107a8fec6cb0daa1a328fac36f0d1d47b61dc82e50645479602c8484a3c714c42a551db82c62e5a8e8c59d23bd40ee026903b2411473608b817aa38f0e4411251c587fa18121fdc5a307f546ee0188331009a1a4a8dbc179069146ce01f8250a34f488439b51a38b46493a8ccc2131fdd426684c8a88a21b048c8865181806e47a4385824ea25706bc895907ca2bb017c135515b86f202120efc09703bd452e7f3834aa293250c09989aea267018c134406d81f201b284bc05f212d44660258ffe9fab167c1f18fd50b7544361c482e2a1db14b425584bea1cb0a5c871c0110032020a3fbc65502c61fda86fc00f250d427e1af89eea13313b454241df83be032a80dc0452035425e19c826aa0df025c0ef80d29f9700447e55065809a48021fcc7851fb60fe2831c35906c227c282cc11b05c1413e4f889fb06b224f20f9c1f301a1413608b815ea077418c034501b83da057c01080caa00b05541934fff806601a407c83e69ff3201c3f74ff38132033a340c76b0d013f2e00c807e9f8b047c1704e038082033a680c059081d33be30b810d059d201692b83ea8d0320143404cd580320a5a659c0a1052d32be2c5915c99370f64837418f89da063a64cc589242516ce01f85b297ff02345ff4c95807a4162647c03b236531662c591ec830b0bec0c24c3f8d56437a616c2131ff13096249915a90430eb4410472f8b1a1cba60dc10122ad1e6e01d879a982316542f14c0d80724162603c58b213d30062cf925497f300e494a4bf5878e476a389c5370e250cc6018833097df09e491a4beb807e34025f4c3af230120561ea881497cb038c8254be386262fd25f0c58b07cd2f762c783e897b313fc2234bd7846244625e7c0e709091b162c5803f0d892efe3349148972f195419742358a5608d25c0c1b90a211036030840c80bb01741124b7d86020bbc7014b79a0ce09ac0b590989087189c17148419082210c2c24b638a7e2cc2183c2c9060d2d862fd858496ab14a48864b538da23f8223cc0d9092217b423c4ab98146140c2234a4381320a622d8c545226512a611983d287b7191c26b42df8cee0bf413e8cee826304c4001413595fe32ca098c3db0b16044c18983ed007a0fa43c787210e8212a42d88415026a4a6431182df0212043c52181310de609f462383330e670c3417042df8b1604ac189907b05ce08842a18217157104d608983ed05be10542d884a907b6162c01e83e90f161f043c787210e6641ec399831300ae044c17981348e67042438d8ab0826b04d43998c2d099a13c2399c4b70e3630c400981cd010204045c142df8b620f6c2c582df0e6630ba16fc5b1062612a41ed858b25323354087907b05ce0bec16f8c4a95730b7c0d289849563043c0868c2c8e6704343994a43827a04d41738109021a1c6c616862305c20bec1998c468d8313ec36086fc8e470db40d2471b8a8e151436cc621096916c618984a902260fb42a3854502fa16c431084b50026015c93c45b189520f6c2c5803d07d21e1c7e683130b62335408786d902fa00bc2db85bb06c2312c24f83c9173648fc63246d98b6205f409584c109520f6c2c5803d07d21e147ee86070626044c24f8b9b198e116c2ca87350bc632cc2e1920a8b6305f425483db02260c4c1f685430b621b642668cd7093e2e5c20a8cc308b61c8c580853713a91b6608983ed0a86) (ReplayFast.packedGroup 6 0x82410683e90b661e3c3c387210e823f343d28751268a1cbc2db849901ea19d40c840ad8b0e00fc8548b9509722ddc18283e90b662e643c3867501592dfe3038587007e150407884990f4a1e1c1f44b7b8b0e00fc1f58c190f0a181c3af8fdd0bce15a42a0853d08d2118c5c7842b000e02240498b7f052e0abc15392e916f51fce2c3803f2152116c1f58bf718321e143c786071fba1d041eb8bc5195a179c296853d09722ef43f980af0a6214dc4f14bc588c6179a1ebc5410a7a466a0e9c46507ae074a3f6cbbd0eca2f123a8c305026d074e2c386c30a8214f410382010d7a2dbc6198ced08b20f9c66e87850f1e1e2c3c380f101e63f743a087d10f4a2e842908523092a182c35781c70fea1fb4068872b0ea2119c0e98cb90fe610ac04982a49867161c01990a919b214fc25c8bcd07d21e2c3e08ce919c90f5e1eb8464982b0ff420a46fb854e0b121ebcc910b0e00fc8548cf117ee30643b687851fb61e3c3a087211fba01942a0853f0df62f341eb804900b20fd465043d7808633943b6878b0f8214fc1eb84f08df71b0c2a0853d0402083435e87f30c161fd438a80f5103e0a7c05582a30df630542158c6b18660e1c82d8cb899e3116422d844d19e13246078858719ba116c22c844d192233c4854c3e921522f42678c569174233b465c876519b133762a08497197b1e248154c91807204045d04c518b92300a5e8c6150a7a14fc2514ba598423cd45ef446598a211945e8853d0a7e324401e845b08b211345d28cf1197a173c3b28cdd021e12943d7878b22f14d663e08794a387025404d8fe099eb150429f8a2514660ff451a4ce9830e13c2637c5410a7e470a628cc9108ca2f442a0853f26b2314467487830f161e1c3e087a509de125467a85b51fd60c041e48c6ea6b311945e88ce90a7e1e0c0c49284a68b09f43cd519b811e10aa85bc53d0a7e043c252446588ca3242652c11d00512dce7ed91b08a4b01341fa44658a8214fc2c990b716e61494652804d07ea3f6c3c2846507cd2fde2a0919a8a4b1494232c44d08ca32f2292d0b716e614945fb806307ba090c2a0853d0eda1e143c38fdd0f561e9424b80f3174a01149a280290112026c2158cbca68b14f429f8109023a129466e446588b611645d28cf1008a119285bd34508b642dc5d253458086150429f876d0f0a1e2c3c38fdb0f821e9424b80f1268a05f42788ce8a68b01f42a0853f009201641fa8ca4a3371db43c48496a16f11642268cf1197a07bc85b4c198a824d12232c1ef08c9149602582710b264d6407880f3174a149460c919a8a4b306497d82e70a493066225845926b60342292c593006614f41f5878f0f161c243e8806b02fa406c63783b1053a0ecc60c852520ee4d6e0f78cf0a6b3164c1389218a6af186c166506180de4182140c59f00961e14140875f22a5153e372854ea0d717dc8359138a6ab124456051d5a3aa2c029a9d29505363f829a8c65f0db54d3e031934e8a9b08ec2a65221816648829a7c5ad081d4d3633284e8a6970f84257908aa34b16448d253498c52189436d53478cc21b6c31484eaa68b1db43c484948937126c3c4c7a70f114d0e30f861d0db54a2e351928aa683051c0ac908aa67f05140ab908a9897312c112533d8cb619642c24a438ba2290a99dc5ed0922183299cc37121b54cde32e868ca66b0ff47f49333843e1222998c3bf09514cbe1fe9164a65b1974274532b8dca152a994c5a90db54c9e37285508db3132436c84c0a64b15ec2b685e2a6470204029805909114c8602c8080a25708ac1db80af225545fe2e685e2a29705e45df8ff72266452a098c131001504f611d917e826f04f40028136a63f043c0868ee6895b198425642d78cc60b5a8edc35923b549b60198bdc8e5f00c439751b78d4649b2343c6610d0d450633491b6a26716b48994fe387ba3f8a89dd1412275439e8a090e6a63b3cec1398e5aa63716d4584531984fa09bc73e5099a132255a98bcf3104e6396298ac2731cc14c4e22f84591b1d397672e82731e7d4c46009801b010542de020846588ca42da987c2731ba14c3600a801d01054c2e7a58e6725f54c260cb8224a60f292452084ed12914c166e68f9708aa3e02981cda9053e3a92733cf6904e6399a980d05b08d5399673282731ebd4bfe02b92ee9b87114c6e14e9f853e3a7a97ed2f30396379297dc593240f00fc90352f985460a746d282731af135ae14e82a31ad54bde2c7902a9cdb3dc41398e6c9c5f398c1398f4e9bcb37941398e2e9ac7358c1398ddca5eb39c41398f84a5e7356c1398db8885f291c2178a389397095c4e54d199a3209fc1388e7e8b4f169c13352f18b1a013434951e182aa069a68bcd4304e6345a750c09323c13696151829d1aa935166d2829f1d4133ee14e8cfa9a3334641398d44a20f09c46b04d0799f20a7c6874cf999f209cc6834d33a20e1dfa68dc32706660c92688d2f11a2209f41378d1a9a23344469952f184f609fc1388e5ea5df169c1344d1184e63442976c59f25d709cc8ef52e984e63f5a973c615203d4b7613892dc9a1f34941398d0e8c7b185431e4d13a5ce34e41398d12a5cf09c413f8e6aa5cb404421652df82aa068a7d7cfaf160134f613f8d3c9a2b4b7c68a52e39cb63cec13c8d30a5c309fc1388e46a5bf09fc1388e78a5bb012c349c0310d26)) (q (ReplayFast.packedGroup 6 0x122421e84b181c603ac8ac807c815b2e545c48727000e14ec29f83e1015a105c25588e5096612c45b08483091210f428484ff042a445c26440ad87c22e545c48727015a001c29f83fd07fe23942db84b116c2161421d8fe10436144c296879916252e860de8028972b150429f8b1d0e4e02b425584bf0a5a2c44646879908b647cc5d04b898a822c0c3938b8909562e525cccb610906122421d821f269a16125cac53f16092e3e21d85e8971314fc5c48b0496a7086410f8b530a292e2639387f317121b54368847b232a139a5c4c7271712087c7f0843d02e61fcc20483dd015a119466c8bd10f5e1e2c0568465191a23242c783e9005600a25c4c7f3080e0f74393800709ce1b3c3308b5d1fc22dee21d8b77919216125aec21b08fa14523f9c4e509c6087c36a84888e4f14f480c88ef0a822c7c29f8b2b11e21fcc0038b5d0e4e493499984e496bb406453ec53d160d1fce80c853d160e14f44778541163e14fc59583e1000e1c9c92684830912087c04f87f30ff7173c22347f3a69a3fa436a8661090610d42c247cf8906121436a87c5843e13aa3e1c483090a1b4489347bf8a1a143c368912e8f7b070c87047a998ee116465a47a7889a113c64447999972113464646a7a476120a2dbc6a30d4e16122d9c5f71fc11256071848888571b5423d84ea832300e41f540f5855e44ca056c0f5089611942c485410a7a06442348467099201140568c85196233848158cdd0f0a1e2c0788fdd0fa210ac2918089242d02b62c485410b662dec63b8c890f761efc7ee87a70f9e10c424b80ad180603c43d4419181ea112c2328589092a06443cc87bc892b03d422584650b12125464285b71731125607a85cf08961194003854116f61efc3d3927109291ef622585890a7a11ac2968531032216cc6378b070e4e31ca0c8cc851732064465847a9838e021a3ccd35916f50f5e2e685cf0a190e062e7858481eb03d41c0419180720f5c80883ea81eb119400380f5089a47042c4803f032232c22c3c7bd0ff5126630786da81eb11942c485410bce181c07a4381870212645c484650f52119466d8c550b122dda24cc0070b0e12642f444318a8214f404985c9086112662a0853d0b8617342e785d118ee300c04984310f321e4c3d28c6f18e6126406887658202107a24cc49918ed1c9e2a0853d0a7e2cac1fe8b1e893315042f38607092a126422780f1191207cc62a91110e4e0ff45418b27075a2bb2393c53f15e22a141d68b328b0f001c2a0853d0bd2170c2e785d118ee300c04984310f321e94867854101a203c43938498870311942c480070a76161c5ae80310eca0cc4397838116fe0b9c1818305184230ec62a8bb7048e046c3e18b89053e300c92183870c1e184442147c3808a07b483792751fda461c0684765990a1cfc3e18b7b08c9161e2328c850cea161c61d84d704fa28ba2c3c587176e19d42c48cbb17be167c13985bd0fca1f0c5bd45878b1200ec1828b7b0f761f143de8fdb0e821fec637934504a2475c6398c3b04e62e92160c7c10fc502b629e8522800f119405687f3058232340038b890b0e29f462a4587991a001c5c485870f522dda003c44b000e31540f984298586179a003c44b0606001c5ae81010a8214f406886f703de022404d8099176e31dc601803b0b921f548038430800f32342b485870a8214f413f872f0e6e1ce47ee87ab1f9a10a463b8007092616ec2ad859f08622f7c04987cb1805001e646872f0e6e3f7413f85690b0e150429e92dd0d262f7c00387cb18a210c2160c7f3015a11941608c55171e1d945c44b8f858231546468a7d99b61ea639f87c316f632123b2cc8d0ad2161c2348765053a179c60186070132457c3e586f7054e2f7c5ae87a384e63f523b2c5410a7e29f45368c1514f50b0664685870a8214fc1608765171211a40f98a7d14da29ec2f383fd17c91d962a08b770e6e1cfc7ee87a9092a181c1eb85e708c631da160cc8d0a820b0463b84630bce181c24a87a31fb61eac6378c7308522e2414f8c03014a49045ef827319e910a62b48764858332342b485870a8214f45c783d7085210ac5c485c9011211a4601829703e60b042f34b8f8a821e743cc87410f4a125430385e708d22e245bbc03716ee2dfe13e92028ecb1d945e88c8096f714fc92347f3815a32340568c85015a11943f9853f0cea13bc3df87a7015a32242278c7708ba2e2422585410bce181c24c80f10fda13223f9cc890b0e150429e853f190a19d427787bb0f8a1efc3e08fdd0e821e9c3e787e3092e125429085230c0e1abc0e38c550bce1fcc5c480af0e9e0bf45bbc3c918751fce2a0853d08ce31dc21584290112156c60d85bd04fe2d723f6c09b0ea3011406742df88ce074e04d80ce815b11940e980ad0b0e0b7c22c803f19c2064629f867503220fa216fc5870a8214f481587850ebe3f7416f83d70856001c04480930b0e16cc2b48b99181e0a5c3e582a725d22fb216fc5870b661d4416f853d19c22e643b68bf708ce1e2c07887d10a46071c06842df8a7a32d43b682df0f1631043e885210d5e0f2462d47518b0e16cc2dbc03907d61e3c3a08cdb05be318c1e48c488b6714fc33a902b032349ac27740f5997a1252056c1d308ca1fcc5bd844d0896161c01f90a90ad2179c3038b7f015a03440e381ef0fda0c1401f85410402) (ReplayFast.packedGroup 6 0x142601d842b04e22db48188c1a88ff0264182803b254632dc1ec843b0b224a641c38cd705320a4c2e182af17e213ac3eb87190e6e3fec12881c704e211fa275c02f001512c6679846500162f2c0068b9f013201140f680d3089602641f88387191630c417a92fb04fe11fe60d8b6c88cb33cc2c886d3043a31a41518303173e02648af85d124820a641538bf1073a002c017827308ca044462686771fb2477a232c30308761644215803b04a22d1c39e83b7202d10ae087810d085510f6005827d04fe09cc6268b6d02620c4c679843b087a0c148d2867519c510f65e5800d17522e7a21dc6170c2a10ae618929919ad101e2c6827f066243dc9194209a34e093a101c35305921a7436e86330406204435942038ed61dd4101418d8c8a19042c240ad86224052003d01908ca02b42a0853d163e238446f853f163a10ac21d84030b6e101400384ab083e06344c9868700f208240ebc1c11741063629f8541015a2c7421d853d163e12ac215840503ae277c47088df04021af420f818d0382070c0de8aed0052010c03b84c1124e145c2968b111f822c9a0c6c53f0a8202b458e843b0a7a2c7c0c684ad0956119447088df0856100c2db800704130e0428a418d8a8202b429f8b1d087614f458f84ab1fee2b7c203846511c2237c21584030b6e075c4ef80070c621afc10082090d7a086428885150a2e107c59380650d62205c392818d02662b043218380887715040568b028857150405684151605101e1aa8a3e83af02b42a0853d163e14bc0eb420782de08bc0d141d7800e02b42a0853d163e1e640dc846511c2237c0eb9173040d075e0eb853f0a8202b458e88df0a7a2c7c0dc8407085608cc0fd442b83720794389913a880f08cc0fb41d78a8202b4003853d163e1e640dc81d708ca150405688e111be14f458f800716221e9c10385710f221ea2103c5b70702144a0ebc0ad0a8214f458f81b90a7e2c7423384ab0a1d02b623282070d92075c932843b015a10f423f84070d961b1c2558b7b0855075e21d82070962119410381d708762e3c89844b18a5a44d223fc43b16aa081c37480070a4e2a14898443b840e14f429f9019165610f45834407840e1bb421d853d040e1b2436580070c4214fc595847f080d10ee10386c70d96001c310842b086615e400386eb0f8510ae2418b5d1fc1101e3e28488840f001c80c8207080e188430e842b0f9e0ff453e8b5309cd10ae00384070c42081c29d934308f61fca203c0070b2a081c203843b203214ec21584ab0fe60ff4464443b87c20f7c1ee86a688572d840568b990b6e161421d8fe10aee1b6a203c407040e4064003853d096e11fc3f94407840e4064003853d0a7610ac47784b109d6101c23d9343070113ae80c842b0a7a105458344b1a03214f421588ef11e2081c003846509621f3c241862116c112c680c842b0a7a081c23fc3fd160d10ae103842b09561efa215c207203210ac10d847f228613aa215c4330876081c00384b10856187c284851f8ade17a2284c381000d10ae10380070a7612ac288821908564d0c2ca820709120ff4258843b07be40645bb4207a03214fc59981d7203214fc47288e70a7a2cac0038207165e147c284928b086616545b0912f0d45142680c853f040e2cbc58984931252038c28490190a7e081c29e8b2b000e2a1621d87c38b2a178228fc53d0a7e2cac2ff851f08662c4c2498b0512520ffc24a451f8a7a14fc5958a850f85081e0eb90190a7e2394473853d1656001c2ca820713c246dc0dc86a31542147c2b8800716c716542f44aa18bee14fc10a8a8509111fc61b784a88d4716dc2c2843b0a25147e38990e6840f001c2ca81d7203214fc0e382070d46147c3f883c08a3f14fc47288e70a7a2cac633851f16263f0c219821b0f86144c2db8a8587fe2c123f8c1c70a7e0c5c54287f116260b0c28f80b501a22e723f8c53f150a2bc429e8b2b218e3f0c2198aa101ce1f0c142829322662f54520826f17f91a8e29f8007203214f459585f716c616540eb88e511ce42ec85e843b23ee16120ebd0190a7e14f4595852f166627840eb8207876e2a120ebc007203214fc29e8b2b0a5e1fc44f0852d16262ccc28b86310d7e081c35e86b510361cac0eb892901c61a8a5b1c53b26851fc680c853f0a7a2cac2968b131666001c28b86310d7e1af459784930d6224a440c80e30fe214245208b8116c6191438e4b818d861af42da860a8f33187c3108b808e4f070c355839c8d770de411c83d28d4717dc7f0859508c64702317cb01123a124c58445778d9e13745ae44eb843e14ec36d84eb07ba101c1fe8007119216542db44eb89d6141c24145099fc211942fb927a896317fc203848887030f7c2ca838088cb1654003443d8d961b2499a40ad8ae615dc2038b98800f40645ca8b890e4e001c232853f015a12c41ee83fd08020ffc47285b7097e13145ae85170a5e04ac59989e10a1210ec21e85850d4618bc99e8b310c662b1c0ae916e8d4714fc472812b0d7e081c10086bd023600a40ae8ac7076a1ada284c53f11ca08043de8fe115e21b545b086bb0ef912c60568b950e4e12c421e8bce89631c9c0038b89172a105c29f87f311ce239426285090d4612fc2968b13008612c4244904b0daa2cbc3178493023643ac49444b1808614fc47288e7096114260218b610906))) (q (q (ReplayFast.packedGroup 6 0x3f6c6bd86f1053e39249208e82992b0f741ef8eef1dc637f46c08ec7007e164c64a90351489324601283e11dce360c7008ecd172a3236699826f053e393c9208e8899170a8c14e8d74991314dc2f44c8584fa2a12640c21d0db531de2bf856d0c95109e01f8593084d23361ee84151199109e2299229084d31ce0f8815e8ebb164c8d946bf8d7e1d743b883628e97197c1a24115822a0dfc167874b208131ae889902a98d305542624c67836e0e6244fc5931819036e06c80db113e2fb44444ac195824c147bc84511b69316e76782f51e79314600f801707ba0dc493c487b9ffa1432433c537097d036e06b80db1056314444f46ff98660a5a2c1d2b30dfe160c43d8c5b10ce318e1388e7c98b709fc433487ba566345c43346ffa566219c37f887b18ab09f46a1487b90f60da469846ff90f60da49598c5510ce0f741ef8f271e3e4b8c8448bed0dfe230262ac27b10cd21ee959889b10ce092443d488d8bde17b44468bed119d31461ee83df255d133e26784fa84170eb41054c0f87ba0f7c5f24875981e23f241fc875107d313619d826a989309fc8834c4184220f4a61dc14f0981300e2bf856d07c2130460184be98670afc9924c31a0e24aca610c027002e0f8426084bf0c8e057a60cc3752049305e67d8cfe982723c445c83af246d303e42c851d11e1300e0ad864a97fb0f741f0816f09c92fde32e926497e30f7420a4bed8c060f741ef80ed09152f962fb848297bf03b47f24bd99c3e389c27c8e2297ab06cc0a281f897a308cc1df81f8979f0dc48854bcb845e459a49dc9ed06c224ea5e2c4631fc10e161d783848407286c1018a30977b16a432e91be976f14043564ba98b96173436d47f18b26479a310c5cf1742165431087f109810cfe19f91c6974b3d747a3845f1b412e862598b9f88c613225cec1ef21a52e661d48127824e3fda5cac2fb15092e3e36a86cb0d2910fe073843e97131b9c3894a0f949a0d7c5074b81895e13125bdc297052617641ce4b779f9a0b325b6c5a90cba104a0c8c45b03212d760f6928696a700e48904b2f8cea39da58fc53909fe1312589d1c50a712c4623391f28d0f0f7420186870b092c162478a3e960700f41f54aff9e62116c6cb4adf8b16167c4024ac195be2b02310c62107012bb6153913295bf113422a8dcc95833e5c22d8dc695430dfc912828c887f10fc7f0471d88c61c72542c59323d529f611f813d00f928ee32e8694921f421c20b42618c2e0bb413046a993e6243c0338954875319a490841b18d520e820b3c3a9059206c48bd816691df167c92948e5831647c246fc04b11bd1426284908691bf09d48e448c9a442243a2edc0a50bb60a5a3cad2830f2921d617a8303060a37e241fc83f05e60c04770483f9c560bbc703483d8cbe4ce235dc6e70d75208e14980e726a5200e13f91ba8fe740fc32547f188c617a23f6c13126851f3e2a390fc8f97189c17244b389922f6426241bd837a12cc28747c5856a09a2270c4e108251efe1c482e48f53164492447a7808632923ccc26704ca15c466a42038752080a3c8c6e70fe11dd623387ec8ed70a4c04e92968e4b0da48a0471386de197c34a46ef8dde2b3c1b08a0a8ddf0d6c1af8a3a8dd320fc41e80288d7f04549ab424d8b1a0932358c6d525fe0d22353d1cd0449147e2be851e8d471a8c6c48d8f089a3632351c6a31e1e114478646a388b63c8a05bc45b00720fac88f80b68c3f1f34235461d8b26163478b457788de12c2289c57b0ada1782284cff70e9113ae5df913322810b5616a834288cb440c0fa4035806a072c05d42cd8b3e16ea130c59f065609dc2de87df0ebe1d6c1308009059904be0978c8a887b150c2a3854916390f662378a26825f164c01f83d9025e15142a4843d049e1cfc3c683eb08962bfc665844d196d0f660978b9f006e10f41ec442b982e12fa1eccc8b173e00dc0978593049e1cfc3c68c0d196e0fac2259262825f0f6464583d5007e164c2328b6d0a1232dc0978b9f001a023c22a842b07ce42d40258130825f04bc8af82a70a1232dc2328b6d1916164c1578bf1199611341f387850ebe0f8c005412f8a1232dc2328b6d1916164c01f83d50a8e1524609829d053e024c2e48c69173e332c22684b107ce11bc3c2878f193e1c248438bf109d6012c21d8fff00d61bbc17380f102fa04bc80d8bca8a130f649518c13053e488c5cf446588ca327c33f85710a1232dc83692a3173e0a7c609450987b2119464f8131001609cc665867f0b2e15cc645803f089a10ec8928cae88cb322c01f83d9001604c4028850918260a7c5cf922308c914261ec813100a2002c645803f2546119665b8ccb089a11bc168901310050f6667983d918260a7c5cf8465060a0bd417e8c3102223132232cc130a8a474c65b85c90126332c2a3854908ca2fc48438c9f08de322c258c44d25ca1db223fc27f001511962a291d3196e332c2758c8b0877113497d43d999e610ec2c892a3196e1194258842b00760c141ec8b9f0ba2322c60687850f1e1d6c3a0847f04a2204c5f884eb84e6002a23fc37d070e0b3c61843d999e612c4182842b08ca4a8c65b83d90876164404c847f1862142427588748a130264182803b0b221c6439b82510a2614243e58bf08a271644182803b0e6e094438c8099085615c42848bf1055e43645b6882319c5) (ReplayFast.packedGroup 6 0x14c429983f9106e13b442d8851047e30c227ec64718d1129e80c84a689f71bb485c44a7894e13f4028857f0ada15ec2ba84fb065e1ad437f83b111091ad62bf856d0af615d405a8884865f0cbc38184550edd13ee3e381af09da2114336851707ba0f8447e86dd0de21c0c3b7803907ca1e3c39084fb097a055445386331eca13347aa44fb8d3615fc2b69079105a18c432586b505ce206c09c8781021e13ea378c57f0ada15ec2ba83b7110913f606d805111ce23b429888d109fa20cc887851289fb13f44748c251866223a27ec6f109fa14c446846f1876e21fa27ecc0f0fba2372253c0db00a20f7c32684a711d61b94298852711a223b447186f11082237421184fd1b3e23a4058910f106521065f690b9181e223c4198c2511d11bc61da8c191141129e420864d038e036c0289025094e0ed41db8887038e15fc01380170d760dd41b7815f05c21bc40e586fe894f15fc013801711fe1aec1ba836f109222a40af82e1094d21063268051004e007c0128017065e1c0c3b784550a62236442084bd0c8e227441681330d761ba2416c3dd07c220b2420c1c7004e005c1f084c5204a1aec1ba815e905b38742668e228dff00942bd83e10dfe13346d98d33053a30cc14b8d728dff00942bd83dd1b5a34cc14e86ff1ad920ae1518d328edf0f741f0876e8f8f0f741ef83e111e21ef429688b911aa23f41d7832f0e0611543b7cf49099a3d12389c07b25651c0e1ee83e11b3a13346d146fda0e2105a326c3dd082a232a2d1c1c70a710cbe1ee83df07c23d4c2668f5681b7014426892650c9a0f741f0917517fa1b24272821301b6058409e832f0ede087c1ef86d5091608643678515108a23c447085a310b208a40d78c3317ea224a2d1c57f004e0f7c29b81f522da235425e82e1114e108c77a83031db1134e298853310a5134693286c907ba0f848cc84e4827b0f741f084e50426499436491751162154c85c87030a6222cc416884f115622d46128c331115036e1a683d280a3036c173805117ee2ff4268857f0ada134a028c0db05ce15fc2b6813d0cda0144269c64b20f10fe611d85530a25014606d84bd027a007c2ba8c3309a609b41e4857f05ce009c17083dd07be0f8437e86791c923b146bd8ec91d8e3b3402885a3113e13341fc46fd8afe0b9c01382e11daa1bf41a988ac89a70b9c00b81f1004e057c25e857f06da1c4c17184d3070e4a3c47686330e520d7443547299d320a7c6cc471386da30cc84490828d83239c2998854827b0f2409e44a790ba23b409986f0827b036c173857f004e15b42bd8575094e04f417084d311d6210432f86c104722f3a360c4bd2312239a269c57f05ce009c170856d09a61b04325428d811e0a7c2e4828c8d830f3438944d38afe0b9c01382e3070e0df41ef83e10d821ca42668f9d1bae3b042698f8a8e530f741ef8f951b823dd42698eb08d830f741ef86c10b220bf478d8d8b1d1e3c2c0478c0d053e17248fd87848d83133417e83df07c23c946c88e931e22134e0478455053e1724146900f0ed904f606d83dd07c204f436084bd0dfa0bf426946fd87ba0f8477d84cd1de504f6475857b0aea129c2b6857f108204f447346c187ba0f8437882fb09a73b1c2668ecc894f036c173857f0ada15ec0be84d120f2192c2538c8905ce05f426884d318a21bc409986c10a622162378c3dd07c238042668dfc8d830f7c0c481331af61b0476444d389a604cc80c885889a70f841ef857f05ce009c17187bd02fa134483c856d0c960b8432f86310746145c269885911e223f4114923724b21b7c47a44d385ce05f426890790afe15b4325802705c2197c29892590a251346013801718e5129e06d82e70afe009c2538b8905c1129e06d84a710aa461447344a782fa0b9c0138017038e04cc0af8df706b621aa06dc4a70de207c428b80db09a20c5426983a3025615ec2ba81550ada15fc42088550dfa135c47546fd8452145c473852711c623b40d7869b0dba1ada269c6f1094e07c428b80db09a2055418a830f02560f741ef83e122ea2fdc269885b106e213c1ac88591d8a35ec76485310d83115442944d397ee0f741f091750d8232342698ed51af6185401c901f0cea3b4a269c01f0aea0ee4619826d09a619e4728826f15091b065fb8ec51dda19e41dc84d3908e23fc45e82290ef91346013801702be2ff445040db874615fc013801707be0f8464a830f199e213417187bd11461f1c0d7853f02560f741f0889b256601ec415822b01b6075439484d30dfa13443608f728f8f0f1c61988888d830f741f08c911b7d134e3e3853f099a134c3604c95804e005c64a831502be226c0ce92b2992b31441ee8c8d099a3b1c779803f0cf24b9a646c02507c2360c7668c8d150932460578d3298a30f741f08ee7099a3b8a378d079094f15fc013856d097a314432584a705c20dbc32f856d0af649642f144a78de2129a628c3170622129a378c57f003e15b42ba83e1062e192c5fb88a118a213347738ef91fd609fc1398d290de2393a628c01f0aea0f747718ef11fd609fc1398d271c9a1bc6628826a894f0f846488c95099a1bc46bf8dfb1d8a00dc98f8a450e32202c3d5873d094e15649a28eea8de3324464a8025007e1bc46fb8d491a662a1414f826f1bd649046ef46f1899a009408785931a660fa483d87850312)) (q (ReplayFast.packedGroup 6 0x214e00b918690a3005c8bb484f802e42820a5c0170295213600b91588c03005c3004849802e30b2423c017222d211600b8fce9083005c7e4483b802e3f1a2f5c0170bd500a600b80288b0b005c2c24837a132092441accf7159d1fde23192608aa718a428084b48917122c3fb83e108460a9c1e582c50aa6220a3fbc48b07c20f3485c88828a5314a485547c784e6385a2fec24704860dac841448b87c20f2424582430f8e0404688448b804600542fe87f70916032c1f083c90f8d17f61f083c90fee0f8412380230486420c68887c718360eec2fe8249112917f62118243048a095c12485fd1c8e09f47204091821a185c04847f7803a090c00a88331a221fdc03e483387920f82418d2e11a1d20be288861e905b00e41f247f782021f1a3eec65d24b11f1e12182450f8e1f6613e826f1ac20a7c72347c7848609143df829f1c8209cc74b47bf9aae09cc6cb428181c62f1213ac27505011ea62c68b7e8dcb1b948f1448b86e6122a16dc1bb05b51e0601f900289c316a4270477982461efa3bbc0370f511dc62c693448bf705ac83042d582e20b520f9c46903e510fe2fd843e8edf001c5e04769800e31f2395c00716c91c4e0038ccc8e07001c66446ff800e2f9a37ec00718891bee0038c0a8de3001c5c946ed800e32a2374c00719811b060038cd08d73001c64b46b5800e331232bc017054e108c845404f8a7a013a1e2c3c50fed097612e84c88c9b09fc93b464b84fe4bc22fec423112e0a1443c4165848e090c0b1816510c60ea443445ed800e30a22bec6fb084515be0038c5e87c315bc2be84fd07c1149e10983d287c3149c1f045a3850a2192293c423054e3fd4162413d848e091442f83b7075a219409e884a87c323ec1f08883048e09141db83ad116e04f442b43e1910621b401180150b4623cc37583e10196149a1f0c423048e090c122813d116e0a147218257049222bc1f088a48b47108c15390208b074c6498e457f9072420c431457b81b23442211c423057e15422b6d30f1ab915462b7857d0bc5153e6248cf88a4f090c29385359ab209cc6d445278486091414f8e4304e63a92289ce9f1b41143614f8dec89fb0b0c2f144cf853e361a245c247029a0efc18e44238a3e42fc44843f98bfa0aea1f0c3692661081614285ef040a182a1efc6cf0d920ee4620839c85b70b6c1d043dd873a0e642ec8ada865f2c344ea851d160d0c1e2cf858d18d90b266d08f5d039a388211dc7710e7107561dd84a8827b0eec6334025879238aa00fc35b06c22b3a00bc0250af615b400b801f17e2178c1618080804b00942c140d98792344a028c39907360844013c6c707a500961ee83e1004e1394109802524ca1b242a888fd004a0f840138bfd07ba139410992650d9215444228bf711f212fc8ba84c11f7204ac31883df0d9e143410c857f0ada1b7460188750c96216418d8229073a304a013c02507c2014409e832f0a9e216425f84c1091618c409588a711fa0ed406c88f5004e21d4478869b03aa1cac40d86b883ab06bc0ea822b058620d2013c02500a20cbc2a788fd027a216424588a7076a0f84260812b097e18c42bf802707be1ef445c82e320ea22c41648be90ef21da4183834f10dd03660128051065e153c47e848b114e108c09e8859047614fc2bf802707be0f8406c86df07f21ef428688b905c61a6483a88b10cae1dda1fcc02500a20cbc2a788fd0dbe036409e88590916229c1da83e1097e18c4211823b0a7e21d447881af0d36411c40d88110f02133c3ec423b80a208ec473432f80a20f8401284c102aa31dc25f423b87c200942608155097e15fc2b6823b264e192a09ec051004a0f8461d4051804a014412088e680a300940288c21027a13b4466413d97e220ea028c02518060094858864c804b1934028813d221e009400b853107f104f6197813c87f314cc066413d827a14cc2988051004a005c11f80cc827b14cc09e853111b104f609e83f900a213b42988027003e009400b80cd0dd21c4c45f413d89fa14cc46583dd082e04f402880250ded04f627e81c70a6a04f227ec3dd07c2139410992650d9201440128fef1196306c20b41158c360452269c22f03ea134610c81a4894f13d493583e489170f8427e405180a21932211c3c71866224a06cc5ed0bde23845f6889280a32fc40288531117d0146028832f24960362197c44b0a25036624580d90a6222fc293910f181e231c25388c1105e108c058832e891714c4289432f87ba0f7c1f08dbb099a371206cc3dd221e1bf2028c3f900a20364269832e827b14dc42c40d98c9a2ff4013801f004a005c06c85310dd1036609e853104520f7493286d507be0f84272821f091608643678515078a084c3648bf711b2234c46788db0a7a06bc36e869b0aa642e446b8831111a03643fb405187ba0fe493283df07c2139410c86cf0a2a014422584d10b461ad2268c4d107f11ad61ee83e109ca086493286cf027a2fdc163857f0ada216435a864b114e131416481f1073a22e235ac213043215d61df916c894f14cc42843f9a032239a06dc15506e60c72028c0db094e1b0425383f900a20cbe42c853711a9014602884a707f20cbc42c86b50afe15b42bd857511f223f437688a707662212376c15b0c8e41e235ac57f0ada19b42768845029e08bc0fa90790432192c1b981a487f3) (q (ReplayFast.packedGroup 6 0x218422587e50fc61e343f4902b1932324a2b2c51709920f543b38565031204c4005827710c2112c2c682fb240e321a2b2c76700161284430844b0a2e30f42c584c109924a640988c1d04e62282213c9d318950f5625086f900161ef4098827307aa323c60e812b0a8a151c934856487ab1be425086d704421ef409882550692002c2c6802f10c2112c3b3800d09763ee45c28c3d188e30741ea902b084e186c3c2859b18851be625086d704421ef409882550692002c139802f10c2112c38d876711363ee437c867d10c62b3c1748c23007e32ba431c5430a8a055494e471b89421b5c11087bd026209541a4800b04e616343cd82fb235e1cfc084871f0e362ac44318623111d1ef6005858d10c2112c28b88b104fa229c09582fb191e131c90387bc914f22c428b85470a8a1d9c45982fd05d2229c61b48b3801622c413e86d709421b34347858d10c2112c2a19207192619dc5678155133d22c6005858d094221842258c3d18a640ac3c587e91162307417a8617186a18ea458c517246122be17b90949137128436686d70d29223e3d8810915620c4417048638f6204dc0878862911b00f456147f38942088c1108217043a312c7dc86f990c2112c6438c2f0b260ba490344c3833a1fca250c4a10a8e15248438415098515ae2b586f89117223c63882ef186d130e44584a10a86130c0958cbb1136002c4568111111a09fc51548ad8a862aca446cb7505ea2d5a261c88b0942095428b85430262130c24e888d1565222e45684a11136145c264815b111522b62a3854917761282455c6cd0dae4762439c30b06660dea38cc57121b112861e48873094219b45f18557801600bc430844b060e1f943c6876d18ae000c180889089432f8c005827310e61c642ab88ab0b2a145c10b821d03f21d9c4568a85169a1282456cc57039e0c044d548ab910221ca2abc8730632155a450c2f3240d1c6643983170a2e1654001812b0fe504ee01e928d0275155e2a385170a8a1b6400d80210212004c260929910e61b4c10e82e7062e0e744508bb918ae308c01d81cf02761c644058fd30eb61cf445682530aae156455088aa915b0a74455c3f118092286430844b0eda00fc8e7878f0e42228409d8bb5053a0fc45d548a190c2112c2c991cf11562ed483d817d114122ae2a183ab076e2be2450cbb51142073403e8101170d22a628b842b0c2621842258ceb0ffe321a453d269097d223e17a8303183d22362a28547111a49a44478bc69117150c2a2832e90e7222c095800b17c609cc439858d005e2184225851708ce131c94c888d240e324c63c88a71151222e0058be304e621cc2c6888b11560f2463848ab801616345f1887304e6222c45582f502220f2460f48ab90c2002c5f182730896481c454c3c918ad222e3b3800b005e2184225854308ce222c3578303240e31e4453830b15a1229e1d186d3043a308c1ce86171486301414e837f1935222e430844b1926481c1778111186d21ce005858d0a2e09cc4458c93171600340e6812b060a131c5a3929910e5222e005858d10c2112c28b85470a8a40ac3c787410eba229c5d3800d02564a2444548a7860a1d12452c0210969228e5568cc691432d6c0c38c64913f043461b489d8b162c0a44bc18703122d622d0c2550b4109d613a8be0912300ec97547ff8b1e1ffc81548618a86218444b8abb0a2e087444a889091370954098489790c2150c51c854310c2092453f489582b62f42449c0190101224643085430a8a2c6458a851d13b9223e1828cde911b222c5e982f51759222e18282f3186d21962bc856b0bc9218e0e78c60885710ac264486190ca15242a288630882218243bc04b009a044a439c10d1845218e4318865889e114c63f48638b9e2186655845918f1217e080841c9073003c90e48298c2a185c64187bda532308a293cda51c860a7c6ac40ad862e02b21efc36907be42b41a386c70a4d126630884988e9717742ef85848bfb004400c80a100fa067c98445a3808244522bfd133177d15f607380eb1099147e08d8b5c878f0b94170831124b5070e0e186ab24b60e742ed81ff0f7907564e3851d15910596245887702ca075443083e1078e075443085fd10c6217c41483e10846091c0118243048a00540e380af01960ee41b98865050a35946aa832b1acd059641c81d510c20f840b283c7877e212a0b2c829045a059442f842301ae075443083c707c2008c00a81c7015e032c37883b9246a21920eac1d5069a122c12382430a3e0d7c1a888730e96218a28fc1d509160d3428f857f06a6135c43941d59116122c2be851f07c2108c37583c903aa217c2d186e49117008c00a80cb0916147c1f082471052217c42580af079222266cc82f51af521b61828df68aff091c121857e8dcb091c1228e8305ea3a622c0c22f2196053c268451f8b02147c372886c8b030b9c2c09038910f0a1496b917c90db122c43648859076068a02ec06100b9220e28e912a90ff03ac0144879845e08640fa80bd018620ea3d3d133090e4d3a2e0c491121500060008009027116fe2e085550b7d16962d29328802f005c3d3418d802e06322dbc0170b6d075e00b81d688cb005c2324875802e4d02437c017220521ae00b933c90d3005c99f485d802e4b6a42dc01725990e0e00b838290b3005c5b04857802e2f5a42ac0172305) (ReplayFast.packedGroup 6 0x151c4558ac6809f013c643410f85ae1cd409740f995aa095c54b404f809e324c414800d01f205f400585890cea18ec2c384f481f3013c36685430a8e1b5c2a480f9163a264c276868d164903e663f804f192620a4001800d05ae04bc36685430a8a043c63a867f0b2e1f4c00585890cea23dc31d8b370ff21f5c21280f8821f0b5c097846f01f31cd463c404f809e03e416b812f0442085c25e81a4809f03e40be82d7025e12dc6418003001a06745dc810f00761ec4405804e81f3151c2a180f9190e0b5c09784bd177200ec25b8c83021e00340058131005e1634139889104a246bc67b873709da0c343d591a9184503e66438c3d0a86151c07c800b026209dc98340f98c8e003436686d7231a1a54567404f8e7a002c09882730de5000e09a8b5f026a2dac00182d7025e03e45ba8679043a12e40274227801a2a1210ec13516ea2da430a8226826b000c09a827b001a08740c58a851926000c8c8887700150876001827b001a2a146434135800609ec0068a85190e0b5c09784b7000609ec018800d11022a140068c83026a2ee4382880b148904d646f88e50abd000e001821d190e331c5b5800d0b26105c1f6899b04e24b7497d80f3026a2e6a111c7391f9a482210ecb6b043a002a09ac5450a92112c2268134843b00342a18549005e21dc13f872f0b1a1a4c39c80f11f9a16ec30388a28007088c001821c844f2d7c01f82c0843b003416b812f043a18c42c88b5f007e45e45428d330f0a1e2c3ad87e9009e12e45b486150c7a0b04113831506162d6c5ab83ad1939089e336800d0442150c2a388372012271c1db83c916b5013e3188b5f007e45e43c587e90f0a1d6c3c78b4316a2131424e82270c2e1284160804f101908765af8b7501f30034542800b0b4204c2001c4270446000c2cd8691001a03e410e8319192611fc542421d80061a4437a800d0da6151c10e861b1332061c5e98317061a2cd45da839d17721f8c579461b80061a4437a800d0da6150c10e861b030e2f4c5dc8317061a34cc59f8bb5073a0eb457b461b801a0b5c09786d30a86151c10e871b096e0c5c18689a50f7a0e7430d898081f3088c2cd842700061a4437c84ed01f21bd400682d7025e1b4c2a18547043a1c6c25b8317061a26843de839d12fa186e98383ad04e234cc30d40f985ae04bc25c831919be133407c46f980061a4437a800d0da6150c2a3821d132e061c3f9831506160c640ad8c71073a324c4f086f915e11fce00686d30a86151c10e8bd3062e0c345998bb5073a2ee457887e3875a34ca3dec00d18ae31845da859321391c6e0068c9317a613142c9907b2532227a37cc3ab1a651bd6110821725bd1a4600682d7025e08842a18547042e2b3c67b817d034612f486280f88c37320c266855e8b370034018800b005e19d413f91de822314dc2f340038d9a1b5c3468003030e04422abc03123bd109e36686d7084e1a34323800d1159109e00682210a86151c10b89d3034605545594223842e08842138223043a155c44b8c4a8acb09fc5424557987a003416b812f0b26427462384b72532314c2508c1c884f109c5d7451f806209c48c74111801a002c09881110e5d109e110821703520b5c0978b59001a151c2a484bd084e30f45428271121e2f6a250c58f115d109e11182210d9a150c2a38217043a1b5c34884268627107c4e942c1801a2d7c80f8b74844f151c2a28b5724d22da207ccc9316ea313c018917901f20bc2088c22705e1003600683c90581003600680030602315c01f800d0b2a04c400582730b1a00bc18982e7183e2d34336911d07d100360068c7106020c4c61b811105810036181800c85e300c4025827100d500361898c1f060a2ed408d82c105ce0b5c097800b001a00bc5c381ef250e06746328c5716b619d4936911b0de90b0616082f118a612841818c3889e7008414c44a185820bc462982d7025e0c145d7800d03e2096c5c242f185820c4c60e82e705e10f563e084ee86270bbc17982c706260f543b3442b801e44da1eac2d7025e12f416083c905ea314a12dc2d704b604ba189c88b11022ed2160c42b11020b041ae834d0d9a150c2a386d70d222cc41ea82c105ae04bc18984b905fa09bc66f84cd189d0b0625083d50a3e0b5c09784b905820d3417382fd05f2337c6278c7103e20c4c2668c930b2600fc1f4878f0f161c243e088e516ea010c667817d09e630d4005451f85d20bf461b44a182620b06160842b85f61d9a1eac2fb05fa2f4a160c88106260d3436b822104aa0d2444082e905ae04bc25c812b05ce085c005800d0cfa0bf417c8ba719be30dc638811b0a3e0b840be81a90ae6324c33f8c01194e0b0482a42d78442150c36b84a107aa226c16b813104aa0d24215855706a20d7c571455785ae1284110813111360f540be800b0446150c2a38217043a312c139930688570b5c098800b09422184225842b187a163413992068857128436b822105ae04c412a83490aca226c00582770fe619f4567831b0aad0b5e28b82d7097d0c4e17e8cea85af159416b88b105d20b9c095800d07aa05f42509299023a3ec45ae8b8285af12840058c3510c2112c28b82d718a630f421586130ffd0b5e44d84a1001630d4567858d07aa05f401785170442150c2a3842b115215cc30982d713a6166c9298313211e09aa2cdc00b0b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc62268dca95a30c948b482e4958f16545634ac99d7e0a7c6e84ac791c221da227c45d089e11646d74ac392be095c4ba4ab19b620a7c75547cb84421f2a550cc491a05284614f8ebc93c3107495649c7a26610724d5cd111337107c5154427884e4d342c249999af60a7c74146619d2e0a7c6cb44af8bd6493c9a686610e9505ce0b984ae9123199444849978a7207c4262494f9caa09cc78b490f84de3a02482d3131e5e116c6ca48ff9d1a0a7c6c448fd8b2631aa47dc5f925fd23e6030816f082523de08b81210989126e0c8845b093523d601f859f04e61ec2478c58d006223c2479c311169923c613f903a91a3234442e48ed8b2609c488c469f8442043c0cb869e91d720ec0148117034923a6149886108e1239e0bc8669072f0e5c08748e59422253c1af8a4e872f0e5c64045538aa61312471c30904ee0c92470c5cd0bd1237e32e817a91bb0bec17e8e38868f198c1a348db8cc6421246cc21f042a069246bc5cd0d59235618a901a895f12bc27248d392be4b0455148d1808a069a342c6e10d090e8644d83a0912f0c241e184c4824f049c80a4131822604c444b48cf829200a23b1d2bb0ec646a241bc83708e1233678786771f0d232e2268dc8918f1654413426da1221a3c32f826c852b176414a48c5a372131a460c11f0a1522fe23f86ac917b44e42e8923f099922e602081df0a8522de45582d081a70f1406948b5861240e2430c01910c10a561c78294916710dc7f048b19bb219dc6ed455f8dce157a457c05f04c922b6331811291571b3c1c583469153486c94348a7827609aa451c1130276198c13548a18676044a44fc749015a421a094c1290051226e2e688978d4a16123e7c7cf0cca1612130cf8f1e263ba47c682611ce5224620185ae911f364c33a8d96911714ec20746638cce198c2c24881831a47f243bc6890d16044a431c5d10b092186010817a8fdb1fb481c4299854e108c14c85eb106d211e13b8fbe90870e3405083f0906f0e34087482988d6179a413c47f0bc5203640688271ee219e47b448278cee19f47b54825845e07d2409c0b501662412406cf091e0e19d478242618cee1624130480b81320f741494097812e032a005c59f0cea002a402c66b08fd1fe62d58c4c8fef09dc1a087f388fe16123f1c09724a91f5e10d821503f11e260f581e1021d125e303920887cb125c3c483e48fa70bec8d747cb82f6043a3decf09060a3822321c643064d052e936867502961e1a2ebc5d71ec111d602092c322ae20ec23a47b18b1620123d2c19f032e0f123bec58b24ae06423b5d1f704d11d9e1e280ce8e8b496426b859510d51cd6437810e8e63046c014471b820603ec087470580a6479237cc83b204d1bd6051810e8a23075c28846f3823e05ea36dc5eb09c91b5e2e8922c82ef19740bb46d38146027c16345d7860a3882285c27705c1112628585d7089110e64298029096a02fc0eb8439014d1b36349810e8d4f03f4087469b945609245394693837e1a460dd802882973f342df40cd808a064c0cc83c5029603340ec82208d07028c223467f9e1e0624716463d90a6041a313c16d021d0f7e24a932285a70b4c1dc83de8c3706bc36f83b70a3a17f683e90cd214d052e0b283c5008a052c06645f38cae0aea2d2c2af0bb5017e02f805b021d168e02a807100a606021c8c391021d16862468a828b37010c25045878142043a2afc65f23e915262da83610d05151e087886f09410176334817922962e640148853037e043a000c00100b9151600091148a8700042d1453b80021692266c0010bf91266000849889430004826447f80022ea223ac00117950cfe000833e88e70004353447180021daa21ec0010f95109e0009346884b000442143c580024a6a1e1c00126910c26000934285af000485742d180024d42163c00120010b060008b7884ef0004313425b80023f8a113c00122cd04860008120844b000442342218002417a0c0c001104d04ee0009066826b00044124131800217ca08bc001022d04be0008fba8227000436d410f80020892027c04308e100be00081d9209900362438b3a8017162431d926f0b79000e2ad842c8003000c00580010ecd002e16b812f03de096a001c74500030b5c0978735026204d4027803d0016043c16887870f4a1e3c3a087210f0a3f6c017818100060034139877f02262f8c23783f70012000409d817d093e0c2405784968263002c0c08273026208840058be3009e00f408782d10f0a1d6c001800d239e089c18482a3053e317460485d1118a204c613837d19dd089e005811307da04d400182d7025e150c2a48469044d043e027800b030204d400185430a92112c22d844d021e2e44139811307da089e080841523a9088616b812f0a8a15243fb8cbe843b162c1f44217960a242a0c0c227009d04d66638181026a13346618181026a013c00682d7025e12dc25c929919a630ac5e18617094213b496c41818016044c027800d04e62a1209ac43d026a0b5c0978735195504d616b812f0a86151c23a847324ba04d410e8217162e14dc11085430a8e14ec36b85451662265c5958b3313c21a6c36e81af04520f14570818106d20d1a0c0c2290a8e15142a18b2b035e0b5c29d82c705a62bc41e1877d17d206043984217843a088410b8373233d087600685430a8e2b1a09ac00d0a86) (ReplayFast.packedGroup 6 0x5cc25581c50c7e25ca0e2c799038a24da5e1c8cf015a31544d584e50c22107c25591d30f4e27841619331057e437c13241c587720efc0e249898cf219f46314799855e1e624b9c97306ae26225c2c1130a7619aa0e2c3cd07962e1400c81c500bd2e161359033114d26664c385b5131124de330827f188d23fe09182e48c371ca45e188ff0b1e1e2c3f491a1133102b6467899b18aa186c49b863f133a267c1ab86790b6a25d463182d312fa26841d68b85015a0c4a31fc18b031218fa49bcc61133a267c1ab86790b6a25d41698c6312fa0c6c5c283ab02b624da631c27b1a8d31861b0835515c60b4c57b8b3f075a2e1418790150625186e467899b1a22122c30d85950ad62b141c0841f181e2c2c58487a70b6a310c790920d1e51186e63085e7098a132420f849d0a6e14b458489d5160e186c5864c61933634444678c5502b6107c4e98b0b1612139425585b509720cbc79f43d58f1619d41ea4c5fa2ba13a231fc27d1a1518e631f85590c712f0e47f92f70e512a0e5e19086919f0f6c62a415d82ba233a247ca7f1222123c5414c5d857e44ca447c88f1b31303e798827f1a5d253626584f08f430d7c506412f81f604ba23cc4790f421fac99d4941981e25341a98940981f0d7c60745d58566175262bc2f51e652aae1aa8aaa98ab107c6284c1d983a007c4c4835d12d113967fb874909c613942d5915c98a709ec62a4c518d362aca440c881003e25641ae8950983b307451749f186b60d3c4ba493d927a0d6c1a78952927b24f41a889f0989f1bac2544c4d82460b8a625cc4901a21b9c2544c49847a1b9c1e94979803e0d744bc445d88ba24147874c479a5a0a8c67e49178926245a622d2fd1c5d310e42c8482851f0a3c1cd46918a721322147c39d051e1a42620ce7304e63e3261ed05b090d30a60218ba0967b06dc1f8470b84e63562129cedb05e6388201ad1cf04a61c2c9798de5006a023c7be82731cdd232e18192c688af010424f85f2889f113c4658c2908ad244e915891292632cf44988491164d30ee47b825c9873056c23243f98ae241a41fc4c3784e63db261ad1cf25e930ce18182ef1dd92116091884495e3116c5784c319dd23e247bc81151d5930be7ac930a985b22fc0fa4c2b9a662f065e08c2b25e9094e5f4825298574bcc13984511ef9154e5c685529853117c6e14c27816a0a9221ac3ff086a16125e5c21917953096243922e9847154c24c4a0789ba45520ebc1d70a291dfe180877e92cb159c84d493f959e25945678a0706b224fa610c2e325261092532d06306aa299260fc123005117d626f84148b5f17d42d742039426080c51749458dde25124b2c36112c93076504835f128529d64f98a770b6a29d260dc58d21f2093a27fd0bb1fcd12ce26284c9096613fc9534c19a562048e091811f021d304e5678a090b6a2ad24bcc34f12f1303e00f8351143122064fd909f127918d631a876c8ba7174c2ff8880981b141c2604c0b8a5a4542604d2ff0929115e6d884571eed30165669355122d11566de84551f252fde7c28bf71f352d4e5a981908e5b0b4445343a982361cb202ec05d048e0ea24b2c35712c90636345818c980729c44aa84ed14ed2fa601f8be897fb3d746e781cb1c6d2fde22a8dd097e3199c86c4beda4a209725f4c0370076353a5f3c6cf0d8e1a3214dcbe7053518d6809863497cf1c9c9504be3a39e3d2a51fc38108d5170652385c1147d2f6e42c848897af141c280846a97a740cc09d4a6194c20c041778e0494c33b7c1798e288887162c22183e8831b1a2423f818c94ab26e453083af14a92f2e10981f48b4700642d1455784fe155a232c3e108c90f1e31183c690f30f8443c47338c461cca3a5cbc70e95138603084e0978f0b0c0b24ba18b9e2e82507c01f141d2f16334914a90af0f8442b4851a4fa21425e1c48722652f067388e6f08a2356a5ddcf13201a3c9a57fcaff1e2d2ee618083031c312ed6008902c899b02742664baf813a0284163436b86d6436a5d6c4c5099214bc25a48dd91ba465a449c01111252eae4a28b9b86a228521a3c34704860d0a465c44f1f32373c22a8f82889f113c465445d920a2e6c22e8d8897530f844294ba782820692213c16f084d2e6e4828f1485b30b641cc4b99846214bc0fd4b658982048436c45538aa61322465cb651ef6232a3e7c7cf02252e4e02f8268818702f40618028917f06e445f4a6394c6095c5294b9183b243421bbc37707b52e2e0a2815700512e1e68b827f18c522fe64081b7117d2e165c2827d04f634e25c2cf0704fe34b25c1c65b0d292d865b0827d04de39aa0a8c151028200a242ac1bb10a92dfe313910d2105158e2b18f3a96f3107c5394b758276099a5b5c0dd01be21325b4c68d0bba177c435457f8afe0ea25b2cf831ef636da42dc1030e36216c4574b619ca609cc7834b5f87c207ec0fe804310dd2d7669b827f1ed92d6e14f8d1c96b30a8c14e8d768a0b366c14f8e9a838315cc0e08505005206ec8194b578432029c4204b51854637641398d5e969b008405187ca88e721bc2394b47960a149a5a1c29d25c234821a5c0bd01860d2a59acd131667341c97082a118912cc6751829f1b4d07060e081bf0d590d2e4208029021e048c1a54b1d8d462aea58acc8b1a892c161399302960714e425f4af983ae1a0a579c15b08c9)) (q (ReplayFast.packedGroup 6 0x44f2431c3bb21f517362e68bb685230394148444981461122398c2470e61216e12288628fef05941618870869708c41a5429985320a5a23ac16508e91c96121885a87cb11641f245d5848e1fda017c211005d0bde248910481230bdc048450993ce36aa01ac03518f2132201ac5e7203211a4231844b0a6e0b145628487083e10549178c79176a131426e8c7d07a20f3c23f88e70a121c9419280350baa144c29385c1120e24c41db8b048bab17544b5403585ce31546488b57006a27e2473c37b11ce325428985c10492301264acc910bae297a473d08d0baa239c1f84c7d864e1ef46028c7c85430a8439d499d933a16124f3c29f1d4d26ae4d589e697c72c545f14c938f7a41647d84401880231aa648ca87191f339c4884c8da5f63e0a645d2fb1e8d322643781fa8f9b1f342354bfb80222fea0acc159028e00a25fec64f250d1f3682d80a50bb6462c3e6802908024592164c2c917f9321e2e8908c97734be4582496b8726044a3fdc96b10c21fea289cbb90a25320e0578a58920702cc4814c81950a36224b5c68312d61fea5acc19700f21d9a598cb5916612ee6151829d1ae11ef66368bb90f7931fe03c8073005121f601c887c98fb31dc5674691a4b61a4263cc415083e016483f4ae189da2b8263bcfa1258a19e433e8fa49137226c1cf4c6d85f60be417e8e2a919b23347c242ed959e0bb4761436786ce3c9a5f6cf411e7219d479f468582460b722ffc5b50d09146e954851a88233f8424285ff08212a9e7ad8f5f0cea3d82241c4872266120a51ec87f146f21647f04a35807600dc6a842c998da0b2250ec57d1fc10ea61d48bec83cb2a445048257154d076e0f281db04412856021819d00fd059e51e8a37146a285450e8167141531d631484e298e708cc5af4c6b90fe1222459c02910fe22ca59cc4bf18d612d258cc0f3230100060f180008a372c6428d8b388eab40743aa902298e30b74315839e98db073c0e88d5098d74afc264425384a60c041778dfe935726ac59f447382ae11ca241c485090603ac9774c69843608540fa409f813e48f2575c335066e0e54640810e9387270c57592bd13b52bae1da83a715d514263a485090972346a4cec8910969264e1778efc920324044c98491133931964988633125d2f065e0811290ff039c43f4c318912039c3fd4b6ba59608dc0838b6b03452f8e5f191cf1861314e1978d18988f311c68949e593ca4ad20f3c1e703ba043a5e0c13b0c092ede3148bb695434b8468f47f19a2a2f0422d844d15411a163708ff90d09045662987f10229318e33a92ec965f2cbc73a4c619efa11446dc42098b3e082262fced705ea3d4262bc62b22210e560878395189931562c985910b1a3e42629cd331e8d2f4e5e98268988f0bbc1818d2b04fe3c0a5efc27f1a69139e0b784e7157b1b245ef450f8372143a557cfbf05c205a40d149c5957a27141d78aae822b3aac7728f77022a3dfa36cc46b0982141c36c439b873629846238c54873729841808c5283830f841cd83990382226a623c2f31dae311c7254c559bc6311c70d4c5385de377c6fd8c4784e64b4a0ffc4c503fe20fa4f2c303256d277e4ef830305de3bfa4efcf6b05ea3b72483c9e5120e12444ef4bdf8d9e1b543e746838b9e1a0a5e1c12305c12e8e8b2874906252aee189874917bd245e29d85849197245c55d45d79196175a5c9d1fd0a1620fa5becb7d1e96399c9694917922e2b325abcf470bae34ca59bd23d089d2b663a4841494cf078c3b345d98ace15c42b98ba311b516de1d583b715d513ce0ed9072872717641c984f3087914562db85148c37186c4884a65924602bc4ee49438cf219f46ee42ff928627ca176ca6505fe0bb46fc4a659c560bac7704a2f807a00cc68445878cc6436a04ec09d0b0d284e06480c11075281e1e291289377046c2124919902624622fcc5f9209d23267998d9908b63c62409c81311910d4650b8a0d06a225224c8c9bb075e299a4bcc21f16ad25ae04f810e928b0a1450146f393620edc52546ef8dde25144b5835d13210e4637983908003051c0ec8001005125061db83ad13a124fe4a08979127d085e10b8a389357147459b4989a5f63c3a0b9c4c509be05ca4a0c941127d254e5df8c5e86cf3ca433a8f2a84a30b8c41f423b86ce08ec12847598eb20aaa4a1c909015e26ba49bc13b172502b680c80ac88174d3c20548cf98ae3b2a056c0ad1335198611c86eb07a50d3e5178a1306a62822160c215214502b61a780ad207a08e435086e720920b04688463fa2ca2ab21a7c41f015a40f411c86a1035205ac31f8d110e9222bc15e81a722ca05545568ab3181e0d741a78ad885230a4415d463f857e099468840ad815a2de230dc0b1137917e6532895906ae254a206c0af13610d26331834888174504205840d0b520d222b1d13916290c4e301831284c7098c4a1445d86aa0d8456c40ad815a266c629856288372e1c515431381da0aea131ca1306b228ba0e2c91d015e27520b9c4c5140e1322056c8cf06262f0c05689ab09ca05cc0e282bf09d507164678c550f321d2420d8a2b097612e40e289891615071617389370cc21ca422e830f0cea186a0b9cc55015a26ac27282c302ca05cc2759015242619a45df82630bf218443fb8499083e1e9c283902e82e72f0c62a88cf135613943a4841b1456) (ReplayFast.packedGroup 6 0x960128e189383021405649b9806e093a4cec03123b9247e48f80af13b12646009801b0101245e1b980849227016450a45cd8992173426248a18676099a352cc1705462d6a097c06f025d146625585188d0b142433a930288e33edc82e84708bb31a145e181b70d4a17641cf489b81322cea43cc0c703e91d8e562812d034507d611890d103e905ee6ea8d850ec63772030c06102f521165e584711796089a312c06f12ad07c626e85a90c4a19aa0f3c1f11752079a06ac0d5022505a60b48ba68fe70d0c5f890848d4f44e459945b78b6e2822348c9af13b216d44eb45fb987a2e8a2eccadb101615e45e1439ba3da0c9a11bc24300c600a20d1c3e1113501ee35d8a7480eb0adc450406f83460404161807b0fe6068c03a806f00f6053c11b8101079211920d1c07b029e402434881a6818b2f7c7af407b80f60404056841f0189034e4228ab2818b03140ca823700f6054c069926702aa3142062c237034601ec1cd83e1085202fc062883a8b6f27cc1d889ae873701ec08081bf879202b20d0c033240901ee43c839b07c201ec10f80dd01be213407e81a080f7245c43c839b046e01ec0b681a502aa08dc0b681a507c2189c0df85b680f713ec48b807500f621e42fd839b07c208dc16186bb11d615ac01085d902aa0c748028649034a0b9409685e3043243d22ecc56b0ec2324c55945b780f601d41f0823707a60af436485d91fbd15462a885b713b60eb44e74551932229e21cdc91700ea244c16186a7043e05a40b781930bce2b142b5855104ba20ec461839a8d4f08dc353491790f202b2343c6871455244e43c8917122525061378e749227434416185511225245e10c8237233d21e643c82c306f20dcc3b04879a03221e41b9807b06f20b0c1b6819d079207fc60983e1032e08dc07e82bd021e06fc2388a5f13864c0a489c1bf078123de1618760914b20fc559487987920f845b5468b8b2a1a2c344882690ab1b3c36388c6908b27541d88a728fe704442c04733907621340d24719a1061c641a3451b8a363972332d25f1a02199482246d98cfa3eaa348c3c910f11a1e98d8b0a8b4331c4557457f94fe1684543451b84de39fa280c2c3158906fe0df8854899b250493989ec8903298c4fc4447937a2a2c1d78a6887370e0405341eb81a207ac3b3430d9866317a15cc8a5088d0a3e068804514cd06ce23f8916822b04540d9841f06ea105402c851b0d121a2c2ca866d02ca0dbc1bc9019031a209c3a48bb5171a01f42cb91f7057e44e439983c900560104225828f149627e450683b314c232bc282428f851e09241cd428f8382297a0d9c11506f206cc08a841f176a2e3420a851b17ce47f45d083c906de1b9c80c80590e9207fc2628113112e4cdc03e8b6d096a09745d68041090e070c45e8a0d0a0229644e28b4683670dd408ac1b3083e165408a8ac50bce1d84940812d08960b9c18b836920d20b141e78373217e0c4c15d821b0a860a3c2e089c0851f0a3c0e08c90851f144c61a41b3883e04540d9819d00f201cc0cf830d02ca2b142f3856b082a133436586d10b96424c2408b9707fa0ae415983c906da21147e8883f051e21bc04b8acf180a2a9c2898a548903105491784811875133620f811503661054562819d00f201cc0cf8165058a0db43a484cd00522e0420a8fbd11ed0c361b9811503670f2401a41158c1e06cc30888b503660c643088309083e04543a5841500b2100c29d830d096e0dcc5c6807d00821b62186c61103660c2408a874b082a100c20f83690e92478c2258317061a0c64260846308d20dcc5da82bf227226e484c930711a6149c12b8ae315c22b0a08ac41f06d206cc3088595062e0c3418c830902ca47dc2f4885b07021fcc834847f082a0ff426e836905ce0afc1b99019176a1bdc2bf82170a2604522bfc50114fe144c2938add1225140661581c19772149a0d9c3c9083e105402c851b02ca0f3c0e0804100fa065c0d941c1883e0afc45e83cf2032105402c860f0c22146c568857f00f20db423285010bba177c0e0850b024609dc010874b07fe03ba0e0c1650992225c2628687038217345c24501a42a14022bfc41f057e22f41e790190c1e184428d8ad1171a0dec2bf833709321a447fe899c8d2348541718c2d0d2115fe41f857f106a2c5452f41b396b211a41e28029019606cc0fc44cd804213342f94ad1883e0c941b486eb06e640645da8b8d079e183c15f9139087a09dc20a925b00b201f40208ad10a0226762ee85df13392b7612b8adc8fe7238c33587f2900b0da44024aa1812a03ba4e4cb43089a0a7455049c18a2627e24dccb1516fa2f8a4d6cd190a9e344c62381d1138226e41d689c88a0305cc264850109890e961d883a513591006007801b08012bc65788bf6978311fc5e04c61957a31d43e745d9a1b217648ce488580e6221261bc59f13d319f465749e382aa31e2094c86f0251146e9058c788a33146c4ee89e90a32278a280c5390a022e125d7cbaf1099303e684827f1c512ede61b8e6890fb064422d887c97331b8436f89ec96331a8c58c827d15e32bc46304b57981e09ec13e8d4096331a8c13e8bf68d2b21ac34a499d82ca107c20a84c5112e2e34899899c960b38a46f78d091a9a163458c496b8b1a4ae42de42f78dbe0bda498d1610f79179616185e491cf06e45cc48718182))) (q (q (ReplayFast.packedGroup 6 0x192c69581930fe646720c1c719030634ac1b4919c8e330c941e483228a03192c69590d90a024202325c2e71e061c64078864a8e330b9c781872f0e7204de7e681368c97192c42b4497806e179c225874f23d10f7614f90e91d1504de781827f0b1a44cc09b418385ce3c0c39787391f9a09fc2c69133001604de7798497058904be1ee849f1a563c0c38c8137025e1cbc39c8fcd0e7e1c1c39b8fdb04fe00c42c68ef7241e215a097c2e7107e04bc5fe41378e32090c09b8fb1107e078c0ec88af00be0ce41e28158826f071c78183dd093e34ac13f87191dc204dc0f181d910163a2c14e8183063e409452f418393de0da4457413787ba127c6958f030e5e1ce47e6873f0e0e1cdc7ed827f00621c64054858d1c0e0c9409b8183226627fc779864b241e4824878923287bb1c64781817d00de0f74703883f11aa071c09b8d2b233a0b141b68660826f04dc39748d58e320f7441f806f1e06034422588d51a561cbc39f878d17c23bb246ac06f21b2455c8ce85ab099e42121eec06f0e323b84781804507ba025c89480d120ee02542258e8b11aa0b1c69548d5853a09fc9698eec87bb04fc0228f03048608bc0ec814d00be0f740148095078a189c0ca8eff09ae24c476a88c18cfa2b3a09fc06f027e193a439c85f05ce1594776485f83da04bc80d471987921c640564857a2663bca38cd0d9093e46741e4856702da1c622d2c08f011a169477a4081810201bc04145a58b4a3a2a3d2c1f308d210a23b2c67d1dfd1d3e0798ef6899f1e945da40cf819e133c78140cf8e9e1d94417819d019e05f41e48d871c0e3b8441f81cb1dda1dfc09bcff1026d033e4498041019e03fc776844b107e473a267c82f033a1d943a784cf1ca209cc42b8d8701fe3bb441f8fea90af0a8c419c3c91dc1133e4498057248202047458041099d20be3b2874f01091d9608a874f9e063bdc3b2807701fa040408283c91b0e0f44770858d054620043a7873f0f1a0644776480180de0b9c41f84a1217201523b2cef71e0601bc0788eed0b16040487183c91b0e0af489c8ee1007e0a8c22d819110023a2a017c42b00a6003c01781e3044103fe02081df112603fc16b46f38082077c3388095058e3f2a345c8d503da066c0ca8a0688cb08c403b807108c918f616189c08a370a744f9442f879e043a1d2c36d04722f0a19dc04303490c5672e827d0a350a6e14f8e9683bb282459a8a56836701bc35384a082af055c023415f95d62f0a0a4c2c30229051e16888de823b18c426b4119a03226f2088c065015903862e787c281bb10a4353823d00de038442b80dd094103868558055022201bc353842b010601bc3538ccf02be046411e84a101c2038c14d8399023a2fec215800b08520b0c1e8882f0d9e231c562826913590446235842880ab1a9c1e483e1047a0b0c02a80190222322202ac3c9028e05241e882bd07c21a9c11e82c3036601542b181dd14be0c5443184bf084a0cec1b78a751dfa0bbc7b4433b80de0b0c345837a862b051c1f081e7097a210446089de83bb00a4038863c80ab0f241f086a7028e00a402a83d1057a002c16181dd118e01bc344837b2132274c19d8071132507760a48314836706cc161856a83670f2402a81dd0da21b541f0814907a201bc16183150d1616544e981b308290c561618111097d07761e482bd07c21a9c0a380290ac6015415e83c9001607745c385a7211e0dbc43941dd80e229ca0a4c05507920b0c25d84b911ce037e2b58b3880ab056c0a48101079208f402a89db16bd01560a482bd047a088402a8059036e4cb406f41498d4e0f241f08147047a052405e863c82931a9c1e483e1028e214c11e85eb1722043a06fc06f178a0dea06ec6a707c2214c08e80e301ba086c161882f0d9e1b1c46384be8017052400586a705860af41e483d107c209045068a0313f2077410d80dd01be038c42980fb0e6204747d98b7b07320e942898a21085e0a144178d691d0a1b3c46382f513cd07760a486a700160f241208a2b07c208f403784a110ae02f4000885e82931a9c18a814903ba002c1208a2b07c2214c18c8765048228ac1f0823d020e01c40ae8429082a12fc23584df0de9139608785f5097d077618a836906ea002c12089f900de4c1c51586a707c2052442982bd047a107c08087cb1066028458a400b83ba056c27d800b0de627e2005c1dd06320dd418a82e713b2266c25c84e5150a398c7a48f511e9e1854005499b83ba0b9c18a899a93b301bc983899b950a3d2a0eec3c90d4e08f403789db03ba0dbc4ec81ef01f612820eec1dd104f07bc09741dd847a01bc1f089db20321a9c0ee84a101fa266a0eec6a7047a01bc0a381dd10a61f2c41349db80de12e47fb837b0dce197425e868c93b301bc80c82c3260e27640888bfa93b30af480c88338ac627e2413c23d106618f2353d0190d4e005451546a78086107a00ac3c90086011415e8011002a44cc4c9804320322de200ac9db0792010c02282bd002a0044007806f0d4e27641b48bbf10e6209c4c9d1391669209e1e882bd001e0b0c3fc82690ace209a439c06f058629d46018b871ed221cc4c98a568d4f276c1e48043008a0af4008800f06de099468986a7203229ca4edc043082d27660ae837a93af450417245059ad614124e7c03913ed271603782e70f7a3ec466785372325) (ReplayFast.packedGroup 6 0xd3415e838f003e122c1aa817f055613ec54442ab86aa122c114834d092e0aac85f8ae28557125c1be81710555125e36f81c7092e082c40e80b51539125e28b8241229d0aae1be85570556221c85f8aa2855742fc592417f86fa2a345528b4115ca0eac8be828502e21dec3a98757184e0aac58d85571651007e161801f141e29341aa84d8803f05fc00f84fb149106b63b08c6c82ff0d340bf835514460ee424b417f869a0e3c03782bd00e2140c0bf82650bf2286456983b707722d820bfc38f00e201dc16185e701fa04141a682bd05a605c4281810114d6071c26688bb0dbe147c2ab8aef02fe14a4280417f84522bd489681ad0a3a41f435b881b02fe2fd22abc8230aad05c601082d502e216c442886c917a5155e01488b3086e25e435844d995f60b4c572438f871e0d3426c801f06aa155c4e683bf204a14022abc38f069a136400f848b05a611dc4e8451f952a0b4c549450395fa0b4c573450195c60b4c57b44d9944626d41dd8497a04a29221c7c2bd05860e3c5268a0513f6293c36f820b0a2e0904524438f8202041403880770916007c24b838f0231125e00f848b057a0404082838f092d082e2f7820a892f0df403782c313d626fc266893b1732123634e827d040911de03b8071020204141c7c86f0ae90e3634e86e1156e1fac408860b0cee1aca148c5850c020a421a9cac521b10cde430809c84471b3c364813b1141061636483370a15040e33082c4818741245c7872c817f087c147876700824372036cc3124c100567548eb7017e00546908eb31ade164c0c8878f0e82116c078827f066201b41518e9d0792061474840159d6602fc6b7859303221e3c3a0845b04463914121806f00ae041407e80c31d220f2474e82bd05461dfc13292d31be20ce41b480150a8d030e0618eaf1d6602fc6b7859303221e3c3a08eb70f0e3f3401f82c304fa1ea436291ad1d720b9c33687608187088c72282bd226502fe75b83531d66040c07d8d2104fe164c1118e45017e37c424180c3030e3ad2061c06f058603c44a5806d091a251a05fc3531a4209fc2c982231c8a03c408b80bf20ca3aba05fc045048601bc0318237018602fc45482e70ac90d4e1118e4500de127a111c35304463adc1398ea902020f246b78eb31d3a116c15192d286a7088c754803f1d6e1634748838d0f1e1d043d483531d710e360808d6f03223aca1a9c2231d6e16341398ea900de1d741c782e705f20ba46f8810101fa04142cd8e9d1d0e010c08b81db048e4ac44bc85468447348475b82710062012c03780f10b3e163496e806905ce1c04384875f0fce2fbc2de83290cda0d4c1bd8e90841f1abc31c4209869a02b20c2c18b1d6904be1b49068825716548bf928110ee1d82067c12f1ca23bdc0678d2b0256361c1ee8eec825706140be812b1c0e3c0c0978e5104e6167c0678d2b0b1a21cc77082090c0e16ec3d187e7054e1d04198829d041d082678180cf1a5604bc728858d04121e8c153822284133c0c0678d2b030a05f40958e071dee04bc7288273006221cc7708045009611dc2c6877504460a9c2438fd704121d1c3af829d0e0e1cdc74580690e5e290c83b8ff309220ecc7da90c3164d088e23b82c4830b3c0c0978e5104e6167c0678d2b00961634178899d0a3e1c04384875f0fce454c1f185bd054e0d4c8af8ed504463a2a095cef71e0604bc72880cf1a56012c2c6812b030a3b541c6843b879220fa1c6c04b0b1a06142cf82730e5e147c2ab87370e72061c3af8fcd22a616ec8ed86550c121a02067c0cf007e3bb2067c4971b0e010477b8f03025e394413984770b1a033c16f8ef51dda10ec22691cb0719125e7818ef7019e3b540978e510b1a3bb40c887871f9a23bc77f44779dda03c40978e511e06163477b84971a5611dc96e83dd11da0b9c6c38459104e3c0224bcef71e0604bc72882730b3e16340808d8703221e1c7e680cf20ae1d9476a44779c0e03c40978e511e061634695804b25ba061441f83c91da90f7622d80f311d90e3e137879a871b01041738ed51f621dc40ef8e07203619c4145c095058d083e8af8e8a826f015c3ed412f9e06083c056812f055e3a2c09b8223853a20ca09bc223041e34ac13f80310b1a04bc1578e8b054e0cc439b873f0e723f4c7ed87071f9a20241458ef30306200c09b9239241e08b423b428b841e34ac13f812f055e3a2c15383310e6e3f4c4048ef513e6088c6c385ad212e474c2338eed022a27d477b871b08b2140c7804223841e34ac13f858d025e0abc74582a70b4a0a7c4dc87370e7e1ce47e9870d1f9a0a2c2ad85bb0c0e125a107c58d025e0abc74582b5054e033c76a827d041e088c7d882fb1c0e0e346c385a5053e26e439b87391fa63f34145855b0eca16f2111c12f055e3a2c0678ed504fa083c2c682b5054e088c18f8323071a361c2d2829f13721cdc7e9828b0ab61d944b5438d893e04040ef82c684473b5477f84d71181083e76a80410086361c7038323053e2cb2045c08b0fea4cea045c7b9041e022c26c41838b1a09fc1118330826f163413f804d133904be0978243026e34ac86c919d0ace15c41b688da825f060c09b8d2b233a04bc2af8881019e3b5209bcf0322663bcc097833110061ce40788136825f04bc6c382a3053e0f747708e8b071a0e3c1e583cd126d060e38c81830a02)) (q (ReplayFast.packedGroup 6 0x48425f413d80de0b0c09187cb0d2615ac47f40a388d62d3405184e4814f007c27d80a7027a0c6415e807106d209941ba82e700160b0c2f3844b239e31045448481165d04f600f8101020a03f40d984fb00a9029e161856b02be04f41618101003e0f241e8810501fa01c403b85e7014e13ec0b0880114bd05861f0812305c6029434990ee8243048421c405d803e01bc1e882bd020a01c403b933700ba0dea053c15f027a040400f83c907c2041407e807100ee0da4192812311fe00a43498b9f014d057e1618101003e0f24232811907a201c4013815f05ce179c22584fb13f2473c622415f858604ac00f413d8586230c0378105003e040415e9139013a0f24232811901fa01c403b815f066a04f4030415f80de041408082bd227202740b085d121d2176c14183d1079203f416183250e4e32cc400895114a2179c52e86d1045211ac14081af14b62fd43ac413d8bea131205bc2c90231029613b815e80c30f8447483370d260e445bd40278ff2231a00fc2ab004e007c08082c300c2363c7988ecb1e1e00dc1058f2d06ba0d6479940618cf601bc013801f0202041407e8077058603c409e8aff1b2e3b4c7908f170eda18743c2878f1e761d6c387817f1d2e0bbc78388c310863d0c087861705ea1ffc47e86730ad6179c052836708d6023c28b80b7070a0b3c16592bb02120ca479b84df00c1029642185d1048a118c052905b0532096c8c58b3885df0a8c17791ce82ff00dc14f91e8827b0aac013813d003e0404161833f1af61efc6c4803f1b260d646cc835d02fe4bea1aec595120a1c74351433f8556009c00f81010586082c225845b0d4600dc7628f130b9e1f0c1ac88c884170aac2cf8027003e0b0c078803704e64b541058ec51d063b3c65786751186033a105c2ab04e6007c1058f130eda4bec3c382f51f9a0c1c336833f1e79082e155801f0586082c746835911863c621acc2f518c5082e15582730b3e01bc00f810501fa01c403b820b25f632bc17382f30cda0cfc70c86e52032166c2a38a39260e17d4433433f85ce23da155c027027a007c08082c301e2355c72f8e591c92396c72a80d508b6082c4618e608417185c17a86750ffd0356720829f011a397c2c680d508b639520bfc2c305e60bd46a58d99182212f42e7882881ab2d4c4a7820a804f009c20a8247027a007c080807100ee0b0c06a817f0d26409462485e70ec616544e282ab0f7e253c4158b60855727e46408a49054620320bfc24701fa0414091810105860af42b585e7067e155c17240d581aa0af436b40d581fa04041238105024600a406a82c3014e0af4562856b0bce1de42ab9141082503561238693070e029a013c415048e04f4080810501fa01c403b85cf0556048c01480a3021e10a423190c909c2009c0bf838b05860af41e68ac501a905fe1618c1102464b240bf402782460b0c013839f067f2b142b589d708250aae12380a5183d082e78b92d51d1905fe16182bd079a308209ec2c3057a0d4a00fc13d069a007c03b807114fa0f6c5c4820b15560d3400f86e700e204f403783db058601dc53e820b159a2e240bf810509ae190407e8bc30916191434a82bd12e2256c0b889670d2604b40d8420b80de007c5c4807100ee04f453e89f082ff24f452f413d869a007c03b807114fa01bc1ed8b8906a1007e00f806f057a0d34161817f027a268c4b18959134a05c44c0820b127e0ee4812899e841701bc16189a3057a258c4ac89a502e22604169820584922b3a0b8c6df075a123209ec06f003e04f427d89a0827b01bc00f834d041640944ab806f069a082c812817f06ae007c4ba820b02fe04f41db83ad02e201bc082834d07a61b1c812835d091603f40388077040a1a4c1cf82d3073a0cfc41a9318840b01bc245801f02020af4082807100ee08145798932827b082c0bf848b003e0af41a6810501fa01c403b82ab040a11dc09e42ab87a61b1c349839f073a0cfc5b0420b82fe0d74037801f04160ee427d896c84170e8c0bf801f057a08141df813d09f618920b8c2bd069a13aa09ec35700de122c08082bd069a041407e807100ee0b0c09e8961127225fc4bb828522fa221c0b8877b132a1d4c2ab8c27131d04f603785b5027a13ec4be413d8e2601bc15e813d09f6257a102c35d00de0b0c440895b12de259c2da8713027905fe00f817e835b2084003813c82ff01bc27d8948827b1b842f783ad0d3a0e343378204803f007c1b08359027a05fc0d683b909f628820d6c34d204a28841a6902505a6285a09ec1ad003e0d7c1b0806f02020af4082807100ee0b0c155869d0dba04f41058881141e27fc2f78821040a001c1d5420b8dba0d841c7884b041604621d5c66f07190e3e080810500e201dc1df8c38827b0e8c09e83ad11022bcc4d342ab869a01bc47289b7077e4094525420b857a0d34080810500e201dc16182ab0482409428b83bf1366082c4d442ab9362291c50183bf1912145c10541ad803e0d840d683ab075e27f20d6c2c3003e0d3427d82bd035a13ac1ac8361142d06b61b08a4b06c2291c1b08a03148217bc29f8653071905fe27d801f06c21e8200fc06f020a03f403b82c3071e071c00f837d02fe2b3c25083c1035905fe00f838f04520af4161817f149a27ec5278497217e29220bfc17f09f62cfa0bfc2c300ee01c407e81050202) (q (ReplayFast.packedGroup 6 0x6cc02a80dd00c10cde1e48b348417082c28940558a66015205ec0bd03b2210438d43218afe0b0c24742f786224a7a148c2571179008e011829080ef086c03b42ef86e60e92164c6c70591061636a818485b3016c3e241bb83760b62176c2571fe50b3e1738b92829b053423941ff85ce07fa000c04500010b365e384ae859718ac1ca42c98da20e4a155c09d052d080e1018a08853334441e48d13166629ca115c22b05ee1b7c4f98a27110628ac5aa8a2884af095c2e8908d057a08f48af810684af174400f806f057a4392038c80d00e1093e521930084634064580420b804e038c037801f21c62cec105824f22660704118424f804e038c00f8485259e118c5988c73065d082e01380e3003e006402b8b3b038228aa013c01f00de05c408083c921c60af45398a2b2272009c02b81c08107172c302402780de05c400f808300860af487182c302020f24539913914560f440e08249004e467468d8ab282e305c4105865d05861b9c463868e841705c400f820b08162efa105c01f05862c2c037898501e2040487182bd233a082a120c70f0f1e1db2105ca7314560d843df913901aa0a6c2da8ad704ae2a620b8c01f00de0b0c4c2820b069a08c41ad836115662c2c15e8c4914e62c341dc8b0915d205c454b4231803e28aa105c101003e082c55982bd00de08c4871824107b6274a120cd9314e60a7c89c8e9484630b0c00f820b15660af4037837506d2438c1e489d3233a158c53a84811cf9082e00f869a81434234920879901420ce421741979422373a0c7c4531139060e68a8a2a82f716342c98f8482a30c9c0a8914c825f14dc3eb40258082040416f40039c6204bc71c800304160902001c0ad1a1a38e41a68e3f030605ec13f8d530be237d401280f1083e04bc00185e6804b0d3408a851b0049060e2c6817b059238cc0c182a3004904be0cb8d0d031e38fc0cb8d0d025e354c303803102f617c46fa8231083238fc0cb8d0d18ba05ea118ce3913e638c414e8e2b0f4a38f422c87b1144a167423387a71c6504be71f81971a1a181c0bd8e3901e623c471985ad025d065e11881971c6508c610582311c62181c71f88f5059637a2118c2c31c62065c719824f2641065e7188e3f0b1a181c0cb82312411065e71f83ed058609f41398e191bd2015c3fc820b010a26440cb84e91845093e0208d5308b638e20c7c27f1c7d060e13f804d006226741278697080e060c11687370dc2063c5b9425f80ae0202120c5e708961db43c7870f048203c40808d5302fe37d41558e35057a176a120c5e71c7e097c6a982ab1c6a118c14c827d048200941518a7284bf112c3b687851fba3f6c02084671c6a097c9908e32800738c42338e3508961db447687851bd217c43d38df51c66024c00142c98b5a0b22165c0630b5a082c04080411aa60b2671c812f9c7e0b2c03182c904fa09fc1358e191a1a04bc199820b0876295a165c29f01ea37d2164c58d13721cfc3c681911c610aae21082ab1bd210846a98e3f04e6082c4f9829f1bea174484682c90102016438283d91c650b266a98e3f04e6082c4f9829f1bea1084225800f002200347188a2711ea11bc3038ac5081e38ca155ce350416015c24180810f4e00440208e332482354c2378df5053e29ba14cce3108964bec96984671aa60a7c1518df51c56416c1c380cf05d2009212fc46f17923a846f48df51126490212dc2bf06da4672118c7e504531e348d5420b9c7e007c08a8e1904fa135c71d867d03a7406452441af8082074a0bdcde91c7238c413c859f009601a41ee825f1aa60a9c0bd92d304ea00948af829d1be905ee02582790b3e01a412f82a707ba354c2c684591c7a457c3d28df51c560a743c0864d0e72124c5bb4069809609fc2c680310e8e1d7c383878d0fbe01a41f384930599058617480ce82bf086c10a81f682bb40542ea914080073f747ed804d08de000c1fb413d8dd60afc5e9412583de4292090c0430242021403e85a3024904860808120824b010c0908b8d2102021425e81250ba204941f084bb0b2a1f342f441258952313c36585f30589048616184bd046207ec0dc801f21c6010c090861f0bcd048600f808100b20f7c3658060820b08bc0378165104a049463f9042814f01bc0b2822510b9028e13e894e80ef086441b407186420bb2030c23d07a5017620f801f814e01bc00f83c907c20f4408082bd020a03f40388077058615ac56290d900ba028c1b48375027a201403085e30b2a0c940e0800a8147017400f82c30bce028c29b856b020a03f40d9812b1875017600f82bd05862b1486c812102560172090c4cb0146040400f82c30bce112c15e8ac521b2029c1e4810501fa01c403b82e706d204840ae8595025a070497d850482bb0f8426283250bea1b348dc412185ce040416185e708c6112c15e8ac521b20f240058319061612e40e090e906fa048462a815d20561e143d5815f16a20a8c6b1867502f5057e7368c2f0cea3d8c8d48ede8243315403781210eda057671782a325e504863c587e9024220bc31d86151df209cc72741218f161fa43c287ab235246847d382731cf5028e037801f057a0b0c0808ac521b2179c2b583c907c2041407e807108d60e04090805d09920da4051815c82430b0c080801f158a15ac1e483e10bce11ac1c082bd0bb601c408280fd00ee) (ReplayFast.packedGroup 6 0x8344fc8a5304e60ab2031c03f0d821c4c2c486c3069a0bf433b827518b2167c35c86ff101e018c1368aa28413457c15f86c10152095c1048295013217443b4908d001a00943ba872b0ede1c4c1828564852b001c36185410402083435e89270e2e2c8a104d15f04ae02a400386c30a8214f4100820d0d7a0a542f38467090e0824492871716410a5615f915e8413290c3558257217614ac85241a3a19e03420b8c14f09a5023e10490cf069a0af408082c301e22b142f390d9034605fc0b8846d014600e41f2853706290056046808f0029089e1138c4c84f306dc1dd81f884eb19dc8f787a8836b003c00c8884820b20940da810483c301040f082d684a30104468406982de08bc034833b0f2d08b614f8808840f081c00182f3019d081e17a886c826704cc02441ab83464c5a0bfc17f0f7d028e4a780a31281068e137827d1cf105fe137827d1ac1058e15b92fe81c3010c651801f2101035e03782c481171aec1bb80d7011603841e0408b84721b9c0b6907506e21b440458bce81c308e4373883d06e20b4409d82b721b213cc49b40d784721b9c0b6883d20ea0dc41c488ab021e04ec16c408b916e26ea044cfaf0586475203dc09d11d501a61178734809b10d451b4049809201346848e1b00d2009414a40699c3601246a6845b1c4101260248d4d00d201ec70d838501124b4c97d829f01c21ef203dc0691c5209f41c28e0880d3013468480491a9a00dc714858d00d209f41398e091bc6015c04080112482386c6f783eb053e1e3c387817f01e2021412d807a80d301a40248d4d1c5203c412b92d51bdd022670d80491a9a00dc71486071c421df49698adf0b3a0a7c6f18e1d01ea37ba034c0690092353493f82fe80d301a47048385046101a670d8e2904fa01246a692d325f60a7c6368def0ba22d8a024c04d1a1238a402080251c42012423481ab0dee0bb404481dd1c12387c6f785c9043e388413e80691c36389401f84b113d211b42cb859f11f2127c6f140699c42387c70e848508de28ca024c04d1a12009470f8101008238a42c68e1b007e0fac3c2875f1fba01a40248def1d4211bc9908e1c8093013468481011c52290c04c85f122be321c6f182a708ea09cc0248fd680d338a40268d090b1a386c01f83eb0f0e3f343c787410f0a3f743af802500820e14704827d0d8a0b9c63682e90b2a37e431180690be2457c42d8de3054e165c948830680d3387c1f08def237a3a8427b8bd908de3f9c9348e1d080a100c34981a2809b019405681631a9a388470d8e29009a378c03483e3054e457c6f78065181e0e1404589f3089a0a1470f8a1b24b6474a026c06502c635346078e291c36162c2f88111070a081c51280d708ce3ffc3d3804d1c39081e4f98def1c42112c2268e1f0b9e2c448e98b6324b6286c1428a85140220fc79a916482c738a413f858d0152019470d8e2101e60f7422d8fff1bc62c1402680f51c3903864618dee81af342413f80d71bc609d470483850115035e68480d71a9a03cc71040d79a121db43c787410e5e09fc07887871f9a1e147ee8593145e17c46f780e10b7e1ec490485971c3a018c06b84671c3e3a84236841f081d035e2f88def05ce034490f816308da3a8470f85cf23a6035c23d925b0c2210945b1883e82c7018c2079087022a081c704835f189e263a070cdef01e2181c06b8e1f1d42124471040d785ce0b7c23391d300262194070925b04a1022e6848be10f1e1d041988a2f0f0e3f3438487851fba1d7c2c58bb11766012c13c8bef07c60c1c47682f10dc219540b182a701ae08c40458479045a3534233915f1c3e3a846f7422d81e60a7c3aa408b845a1b843c28fdb236248e48a284ed01150e1602e8114852b387c2268e20846f007c08a4077855e0a541e583cd00ee24da093c127046d0d9e5a28c008483162c0c840d5820203c498b87bf0482095c13980d4848304043df80f104ae4c5c4a7845b00723a5c14d824123d10d763e38de0867f44cc60442cb80ae32ec00f804e853318b43e4427984f22b7a0fac109111907ae6d881cb1e8d077637b81bb8202133a03ec01f00f906ae3f1871b03d5041e1e781ab00a9031e19c88ae813f31a4422405580ba0154041d01914550156214809f037603f402a80c704ae0f241e882bd047a0b0c562812b0106029441f90c10416297a04fc05d047a031c08382c3158a0b6402a83c903ea10a412b81bb166a344c0ee8a79076a046202ac05d018e0f44005805506ce0b0c8fc823d020e027c16c87f104610156005805d018e095c1e483d1058606ec02a80fd21720a6456282d883770f241e8835d06d2031c02e81bb21820b2a0ddc25707c20af411e810721a207d40238853115e06ec19f85511a250cfe500833f13e50d7602e800b06d2031c1e8835d06cf42e4165c02705950d7612b82bd047a4344457901905310b2e063825701f70f242898a72818f10a406380fb047a0d740d983d108d242cc08083c9057a0b2c02e89d5156629cc51583b11a250b2e23490b3020203ec161913304461c9420c8bc104322acc42a82cb107d0d761e8842908d242cc1ae836907a210a423490b3018e04041e482bd05862b14133857b1a3201741978c3f0aa10d7602e8a2a86b34064543406180c2255219fca311436289c44389ae80c325744c1898b126a221c4bd4055847a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b3c33a829b111d04c62f38ac50ad628fa091cc790989040e4488abd026103de5608b19260d024e05681230206024c22580f68127384403b8ded0126352c14f8103027a007c7058e1305be0a5209eca6d055a382a081c16300ee37b402b8103027a4674134866723ee0ae417381911a9602e424f419188960a7c0c8413d82c6040c30880771bda090c15a80931a9604f411685dd0e8908b614f813d089622d41738191a39e382a09ec5952382384470785b308a2064470540939c2201dc6f680250126127a081c0771bda015c116813d0205024e70782cf01261724706846f0962382a09ec8550b2a090c05482ed114e22b42e785e7027a382a176c3cd0ec2382470582e7105508b642a80570dce1cb20c8c29f032229ec3a6846f045a2bb470642b98c22126482488b4827b352c14f8e111c1e11ac0c8874d045a4104153837d04d214b409e8ac48323164c3c6819082470d7415c8e1081ef01dc6f680f70207352c012849f1c16384470782cf012617242bb8e0c80ef095c9208077055e040c5da40f7806e000c70b858d05da03dc3c281231c1503de70a829f011a015c7e98e0b01ee382409dc29f011a473c4e782e7040e071c1e0837d07160f3414482a702750bb614f808d0b1a118c7058e111c1e09048e7878510fa0b9c3de8fd3038e4a9482042959c2e000c26b82950cea01dc2868a8085bf112c22d844d1a9606bc70742cf81721d2215cc2cf1bda382c156876d25a61e143c5829f1fba1f046a5810100820b7c7078ea108de383415c8de11c26127c541817d12990b3e7058e11055a0b3c70492d30546352c2f882b91bc10b3e03b8de11c160ae670b8e11007e167c15687b125f632bc3038e130cda0b9c33a876100050ab6226845b1c1e00946a54279846609e214ac6310f7a0c9c3188e1709ae46d2149d21520710a3e12b85128517238424c4275a21202b43a28079087e1cca139d01913b9084610884d084db4c547a141df8086217c080867103be0a2a115ca2d146224244d782ff0455083636383cd073902e611c816d0e45005e037816502de1e5c82281a500b2224c00b401581e2005405c4201897e0f0c59c41f380b62a820e6c0412641063e2bc8c608247163c1f5412182421094010818f024504ee09d8268831f0ac4149401b868216ac135801b0879051e0a789d282430acc94a4005800a43fa08ac05f04d503367a082f51da1018e2e782c316c6107c0318415019a11f41fe8115176a2e3463c84b2822b105402c82c302ca01e457c82c70991033620f82c30b9e105402c806323ee05942208445082600445da816f019a141c26e8498819b43cc28840638b9e2d8c90a841500c6173c299852f132e49841fe82b880c7173c55c841f05862d8c0b283cb20322c7c63c86d302860892019c0630066496432e8659058605943a285dd243e41242e780d1009e12d462581ed0981018e01982c302ca1d142ee87a51895013e29790d6806700bc371868908fe0b0c2ca86470bd211a42a5811518a100be37182c302ca2da45f384d70586045490f883901a2183c371849905a246141e486bb06ea051c559828f059d0026052883e800b001435a40078b9e0b7c23385e4800b1c4c00280070012061c3954009800e1da401e853f250a0872002c00500b207340208769001205f455f4005800a1ae2003c76900c607cc003876e801314fc94291aa800f1c4c00381cd00c600fc017800906360c640808121206d00be003858b039a14fc0be806f019a112c94283ea8013001c0e6853f005e46ac3c587c10202013c277867d0df9001e395858b00660fa43c38fcd0f0a1eac0e680a9000e1b0c29e8201041a1af429f827f0dd2129425180090aba480438b85ba800b00143b4818f04ea3f6c3c2826d16ce205466c426d855a063c3b4827304ea3f6c3c283e90b1633945e6829516dd063e0c7800500c61ba40f9c4bb0edd063e3b4818f03e633920c7c76903e607342c991ab04da1e140be8fdb031e127c5f940058ed2150429e853f05e21294251800505d90bc62a0853f0f5a1ebc3c9878b07e60fd42aa861885db00242ac91ff07e9082630d8a7e839b018c0e6876f097a07343b7876900c614f429f820905da15bc18d84bb0dd21db43c287ab094612949138613021217b481c8fb905ee4cac7fb918b16550bb6381876904121bc429e81d10a461f443c5876c839b1c4c17686e90ed21bc429e858b05e2082438181cd16962fe2178c4b700c50bb63788769007242dc3d7878b043a1c4a059c0b3023109d6637827516dd0ab625d806283e707cc60342958a7e061c3ca82758a8214fc2924273806600f45a7426d8a8214fc27887bb0f823f6c3c5826c831f150429f83fa80c71b0403187690de200e4389818f0d6909b630c83f4831f14fc0c74235957a45c2104c6f10e06117c3b441f3a02631ba0c7c3d517b903de22f81d1139d018e10480630bce112c23386fb0dda1da42188fdd0f0a1db2031c7690e26082437d82c30d8200fc03180f70dda10c43ce8fdd0e821e143ea87a90ade1bf40f9868b0e06063c3b740f78586474c233823501a1018e30782090df60b0c2a0853d0a7e018c4938911125224ac14e856f03e612ac8e18671098d018e3b487130c22082437d86070152001c100820d01ee1c443f082bf04da0a742b783c90dfa09f4031426d8d86) (ReplayFast.packedGroup 6 0x1fe32d85ae803b00745f5402b80e20212014c87f00521bd47f0401d803a007c5f4802b00aa17dc30182c480ab007c0b2840100fa066c50e401d97d200ac02a80e300fe007402c811080ff00ac040405582ca0154075857d00fd01560b2805500b2244c03f84d7175e066c32280da80ab05940884053892a009a024c161019900368a08127249d002e80c8a7300de002c15e80550bb6038c44d800d21c6041a005c3c9057a0154071804900ce024408081c101220b0c005812b00de4064079400b80de02441e4804900164c44029901901f1014e5048053052a20fa048c2bd00aa038c0248067012202f414e8830817b002c04883c9017a26bc1db8a3081230af402a80e30092019c1e48d130586179c9338a2a80cf44cc2d384888093015407182bd079201bc161836906de019c08380910092304c05e869100a60ec40998998817b0b0c43c85e681230da41e483e1047a1a9c05e81b280930124530833301ae03c469c8f4f1a2639ac2c9921880930b0c037834d159e2a444b48899156a28242f786e10c161fbc3f588070fc2092c0698d391a260124752818706660a1c14285ff0a923b7c328809081a70a7469282710551019e161836f06d2015407182bd079201bc87193110202019c0698c1301bb4c0c14e82a31af1034e08080d32606035e14e83011be5034e080833f01c608f416180d3219e1d84105883f10ca2f2c11340d380de0b0c348805307620052033c36907c208f435381b301ba21040f34053941216dc8a48048807328ac0338984802b39945b08237002a010408084cf0fb6077480c81cd010a032c0298469033a067c06b869f059a06e45b2401596c208dc7178e670a6a00e422d823101a6406402c8081008601240a1878308c614dc3c7870f13aa00540be814d161a1b742534015810a052c12b8014829b14b4539806f0092072428b80af1242246c2fe849d07a21aec1b984c50cca1d842fb88b48287012429a8bb703fa1662069d019046e050c2318237029a035c06992af010905361e882c30c1e177415f889322b6245c5398297161622d43424143828628ac5b08a73099206740a5c14d0109050e0a5814302a228ac5db8e2f08be2c020a8cda90e1628aa0a6c257057a082a0a1c595028602148ad89170985050e2ca846b0b9e13f2088c4850ba6122206dc22d07063f8420884ad10b1034e0138aac80e304441f0823901a601c40a180db003208840ec86f8828704443ed80d2822308e41e986c907c2034c06d81430d961984812806f034e0b040d487b310ba05ac04c91c3155a044400380711eb63aec17c814d053a295a088d025034e1ecc35d814700e1036e008825081a705c4038c0d3204a28ac06d8ab3015a034c11c83d30d9201c4088804302ba050c120411182221ef206dc23902d205540d380b916c2036c321919d055e097c17240d381a6478403788930cc2034c11c83e10aa2083411081510c921d8a12fc23907a61b1c1cf820d82aa0842069d02501a5057635d902501a62034585407180e2010c812815c80e308e41e986c9210a1aec03781a70422224c106825f1386080c5b0906912ca01c212fc1a707c2134c02086f8848301bc7dc92b11322069a116c57d11b106f60de887a845706243e9421d85fa19dc8e8407d80fa020206bc06f0c7e035a0d7d11b0439066e369884c82bb020402b814b96c228aa0a1c6a104be436a09dc16d1f89044611c80b911b2306207ec07300f21a4a07cc08501e70da400f82bd0792438c080919d01fa015459d852701f228aa04ec47f211a02741f882b3072d02ce0aa83c90166184430780f30d7622d2079c3850a9a02cc0a783c90c22183c0ce84bf078603cc2a882bf0d4216dc0e18b39065e08b468c8223228d03ce059860f070a15340a784bf0286054c1e4806f032a066c5038607033a044419784ab1456067462a806f02ca153468980c5053243543938c6b156602245398d7d061a093c35280f3093504467a68f671a6e3dbc7b68b5d029502ce2a6819b033a01bc1c2856b02560f240598aad0d423efc4f28ab28167035c2f3854d00de121c8b290c708ce1a842fd874920ba314c11540b1832a066c1554077816202ca016c27312060462003c1111a6200b402b800705ba059416282b500ee364c0208137093e2b6411c816d078a23aa03bcf13035e0444698876d0f1e1c3c3c28fd3000e0b7416282a7005a01dc74a803f053e0a2439d91cf06fa0e9c0e382e707823c12016c00705ba3cb401682c5263a40642e0812d0625001e01681111a6204ec6c98041000e181c78981af1e761db447a87851cb63f7415c8241082a16b484388fb15b218440ae4241822204dc698413b8c0e3c4c0d78f3b0b163cb40888d3104821e1430786111fa623d472d805700ee030c74a829f011a473c17382df0102010c16788b502763c1216fcf13035e0444698802d1e76181c47a8e5b00ee3a5414f91cf05ce184402b80c30c1e2b6420a85ad0baa22d462d41af85ba3cb40888d3108962eec22d81af1b250b7679d8f2d022234c407881011b26163412b8e95053e0234789845b16a50b3e79681111a62010c7898093039621f215ccf2708da121c750915f1d290ab6080854283ef2e2c0fb429585ba315c170426982260e2c212400985ce00243de422da26634620c8c30f20b1058617e8160827b)) (q (ReplayFast.packedGroup 6 0xe1404281250a2602840c1400f8072021c0048385010a060c1c280390142003c01980fa801f0e140438009010a00e40c183c90072003c199825306d22aca007c03900121844043837b057e0f3c1e488e3016203643678385145634540508265115e29cc0078019117e032c28940d980720afc3088b750162345405fc385145502c60048087012f08dc042405f84a62aca02dcf47174a03149694039870a016c15f8087145602fc0428a730162025c23385db066e025c2ed805b0072021c05f808514e602c4233934f01b21bac5ba826508920f3c02f40d986de27840df8b14807302c404b8087017e0214539846700b60f2415f906b0d4a00e448e40bf8012016a04bc08700b618443078009017e028462887a714e60f241e782bf06d20dd406388af0446099413392d1001e15cc45f8097162902fe628808701b202c402d8b0d145629cc05f80090c1e18442ef85dd0792344c1db8165170e274c4ea853702b62af444a88e3117d03661ba8b0d145629cc05f8ab30766036205fc08700b60024042405b810e016c058c089010e18bc004809907920afc83580b1145602146898085145608c44e48a728163021c31780891456002404c82bf20d602141e48d13079e17dc058806d0912496c10d85510a5e03c2058c165242a47dc1c085cf011218bc15f906b079e0f24308847d017e0da406e925b01621d0c3fd830b22d205ca06ec165242a47dc1c088ff064a1dd40ad854f166a082205fc62f011217dc0528c47156502c692d8683073102668fb85f705b23174244408780ba002a033c85510ed016e1c2816514562ab453982c5090e03b48b290c7079e0f2423185cf08ce15ac098806700b60cbc59880f51a31019e07c8913029a0bbc452405b90c645ac2fd80dd06de1a1a004c06f04720de41b983c9029200240ca814f140e492c0a9805b01422c345398ab307662c2c319850880b700240ce815324960db4375860f108e053c11c806f032a281c1b98149057e0f241bc805b0166019c2ee80b1166a28aa033c9190a72153c0e1820280b7297c62389f28013054c004404784ca016c0334009a4960dcc1e4836d02e2011c925837302920f2437582390c1e021c86e80091565021e0a483c906e60db41bc806f04b6264404c4047a4960dcc0a482bf07920db411c806f008e034405f85d91149011e9258373008e05241e4836d047201bc0ba81430c9e025c04385a1114905d60378165142640240f084c8808f052415f83c90dd60dcc1b68379001e004c1328047033a010404c8153212605c60ff8a5e82a70de41b9815281330afc375809902a71bac0b840998c1e0a442858527107e0792023c0470132054c375837306f205c423484c882e3183c45a4099808e0dcc04c83c9008e05c40a9836d02920dcc0ff8ab282e301bc85f81a2808f054c0234167862e2b1c149409f8436085446c8544809f041c04f91850fee05c41dd80330fba1d145c490490bba173c0278a0d02ea2eac0b3417586a21a8a0b8c3c9013f041c1198791189e0afc0198171013e11c425e86e30c1e43a42e88be7108e32ca0b8c107230a313c0198385020e0b0c0b84001846609e4000905c82e302144fc890b00721a92083c107148d05ae2b485790b9e310a0b4c44b166d050e0dd915680e702b403c80ad0dce01cc0618165171e17cc15d8021042a1cca03dc2a7084601ec15d41118286467205ac04300fa076c215409b84fa074a03bc4d7159d01360268bda805b00b403b80b48007081c17e80028133179c0198292812b056c0b440558086015203fc3111189011616981ad143500060f681e303de44040ad8b9d07c207640a78045055a01fc04c809510ea21fc429800103e610740c18a2b15662ab45c38c470dd6026c0c2868c813727841bd409980fe078c0ec814f055a056c5ce81ed07c20114087809906f605e44208339067a05d419a834b0182026c088816b188e4c1c4ef416b906a232c5c385b3042d044668a89e5141902660f686e70f22078c0ec810f00fe053c04c933710c102660f686e703c60764087807f07c2011400085eb03de07b41f091fd17ce04441008b1121ad01fe0f181d9029e0ab40f681ef2202056c1f08045097605c408781870f221b9c32086450d123ee420f809902b2000402f816b00fe04aa04cc3e10032026c04c88610a1e28f463384e302ee40cc445418787c20dec42080c1052505c625d81e303b2053c15681ed03de44045ce83e1008a025443a887f10a600040f986db082e05c40a3841a82e3078c0f683e1012a000402281ef2202214c43a887f03e605ac03f82c482d70f840c6416980de05940b5822f02d221bc5e8416b80f2107a0b4c06f02ca06d2053c1e9014e04fc056401b8d92006a0aec27d1729031e10c80c68143174405040bf80de02fa0a8c101206d053600589168297002c8ad40bf842a02fa0a1c16d0fe504fe08088b8826709145d7412791262644020915705ae2cf42f94107a17e179a07ec50b068209a2067c26d04fa243a049c09304fa09bc6f340038006033c175820681f3002c04240f386120e02078c1fb03f2470c3a840e382c2222205acc83122901de0168077016a243206dc0fd2079035e80c898c81a72e6c50540cd907207743fc8d14814f030437c822f03b204fc05340bd8b160d9a048c161119d00fe01f80371b61) (ReplayFast.packedGroup 6 0x5943a2860f0c22016480c809b0e96224429d800d13c60c74356852d09822f5c054849d074618c434c83ed0042160c0e989f914961b74359881710321edc3a984d5054a251450f402180020264056841500b218443a5853b0bba0b0c0b287450c1e177c80c809b1122003429689e309822f5c020807d02fa0c74053849d09ee0e8c318869907fe019417383ed089600844d881d3121627e452586dd0d66206c38a8a9f103d008600080a3062a024c01e87830f1e1e2c39087c10fa204e427a84f10a42042c95584db0dba1ff43da400d93c60032009c2610b064bea006c16506460c9c1c5843d002600845c6809f0019026e0b280010cc60d241b583452282084c63c83d311e60ea204ccc5d0829025e14d86750e510236000874481170a046804087a26606aa01dc9d3000d00de000805e8063046c0a28066805f0404379400d879623aa002cf8500023c3c043800d000a3aac0008245005e3e1c2ca805e805f000408e4005800200bc26b802f0cda00047878f8504fa00147a3803109760c6c7bf84bd0c822e3c824803700763b9412381910116197c42f9259026100ee17486be806f00147a3831b097a4cac7c184bb1efe16540008f0f05060ca47dc8ee505d20cac1e68e7102262e0c121886b01e60f5c7bb8a5f09f22ac456581ed03a900c60028f4700023c3c7c2827d02f638b401b8ee5062200ec19492b1021200c201dc0011e1e3e1471687710e7a1dcc17d802f0cda09f404c8364806f38b408680011e1e3e1413e817b006308ac7c0402f80023c3c7c2827d03a6000478780871f0900360008f0f01363e12002c0051b6200347c380011e1e0be414e83a3119a00c422585e7058600bc5478acf0d5e0c9c0928f828063000478782f91f0a09f414e824d0e7a1fa400688cd000a36c47c3803108d2083c7c140318bce00bc5404005801a3e1c2c880011e1e0be414e8c7b006e1ddc39b873f0e7a1ce47e9870d0fd21dcc7e6803120a64104144855b0ac217142e38f85119a09f431b85b90dbe1abc002860d0fea1fac3cf87e108c247a4407832d06c500c61be8031001a3e1c3bb873f0e1a023401b829d074600042f3844b0176071c8128446806300347c387770e723f340008f0f0c0e3e14466827d0b7d00360008f0f05f20a747c2817b04fa093439b87391fa63f340068db10062414c2ad803b0c0e16e4043c67d1f0100ee14e800d1b6200c40008f0f05f23e1413e824d0e6e3f4c82985c3051a3ddc01f873f0e1a16542f0871d08962ffc7c14031801a36c414e80011e1e0be47c2827d049a1cfc386837d06fe3b945a48e2d074607ac01f85950232313c043400d80023c3c17c800d1a7600c40008f0f1f0a09f40bd8f810cfa062c11d400d80023c3c17c8f8504fa0a7412687371fba3f4c1d183e1020201040128f7716e24104772837d169238b4050803b1f06025c22580c1237a13dc27c8f7f237249a4334800c812f0e8c0008c4f0bcd00ee14e80011e1e0be47c2827d049a1cdc7e980251eee2dc4772904106fa2d2401d80968143046485281cf1f0500ee71687710e7e1c7c17d803b148a3e0204cc67f1f01025e25b8f7e810f04b42f38eab08960a8203ac32706460ee48dc406789ae31dc0488ace80bf17443a2812c8073064446c8bc2803300e42e040118032004403e405b81ae034c1ad8355155100e64808361125d006e7878f1d0c6a3962007c14f020900260568001a0320e14043800907920f4400780a10072000404281370596015c0a6836d0a2605c442a88a68003003c0048087058a0adc15a83c9079e0f4405080390002006c289806706f20dcc3b080748037003c0048087058a0ad423490a523f2425c3c44001801e002404382c5056a0f241e7803900b600041b4833906660f140c0805e800300e4004800f0142021c1e480970132016c16282b7056a0f3c1e885e7158a15ac225909704d604541e2818121be22fc000801b04a602940628c8a814b0a7469185651d55026675f829d1ebd025e0078009010e0b1415b82b507920f3c1e8806706f20dcc0598a7514be02945304067801e002404382c5056e0ad41e483cf07a200e43548d4114ea0dd40338075814a025a02dc00f0012021c16282b7056a0f241e780a10072144c02d80b7022e02cc3548d4100ea29d408c837506de019c14a809793ca297a03acd0503a234fa007c3850012021c0078075058a0f241e78039010a05340a5819d06da05c42eb8c131ebe0a741518ebf1ba20acc09340758012003c1c2814d0255003e1c280390305002601c8087001202fc00780971a29003e1c280390142026400783c90a25003e01c80bf0162019406c80750bbe1774065800f0c1e0024308808702ca00cc23389d30f4e1f3c11a818f07920cbc00086ac8163026401c80a1017e00240438385010a348c14e83c9018902661c28a7280eb02fc01c860f001202c468a80a1083e026406c807504460f3c24c80c709d2037203ac039017e02c404c86111a2a107c007860f010e4594078811300ea229c066801902d22c02078c039017e02c406c80991a2a107c050860f00121b3c06e91f712a5037653989d300662f9c0b3851281b334f47cf4099807202c405f8d15083e02649a740cb817e003c0048039010e3e8c13f80971a7d02de0fe80b6801f0e1453980390c1e003c1e480870012))) (q (q (ReplayFast.packedGroup 6 0x20402180b880270b0c0b2860f0c22005400b80010e8a00342ef8a7316162c3436e801308ce118c00d80090b0224744ea8883160e00a402b88a303363032009c0010586270400682c3002a2c340008165002e1d1458586dd0026183c30885df14e6109c004891d005a051c117802a805b27544418b070a5a11ac4499156805329cc4e08a2b0b0207140bf401d86ae28aa006c00d002a0224009860f09120b0c0b28001045a006e000863c802f003400982c302ca17740b58088802b000430890930c790036308800d003a004c2fb8489043e08548b282c302ca05ac5f280150bbe10cc0238001115a0d1c31588d711560f4a00ac01d002617dc006848901d645943b5400d800206ac009801d0bee122410f82c302ca05ac23680150896177c0068349000a006c97d82e70e8a0d3a00ac01d002a00040d580130bee122407580e7042a086c161816502d600a42f48595015a001401f801700860894398809125f610540188812802b17dc1618001002a02b2014ca35003a004c5f285f700da00040d584890052165400b88dd005a14bc0af402d8586000448c802d00c60c9a014c013003a0b0c0b2816b0bd100760098001001200a437192592092197c0198415003900ce09a81aa803b00a401982c302ca000400e8595006e004c33687dd0e8a17742e7803d007e181c0028ac9035e16fa01ec03f000a29bc5368a7108aa2bc458c83ef183500a600984150002002400e86110c1e00a445a402b90920692014c2c320320afc4e0802b062204440d58a2a803b0074010c0130829007600084d718ee406458540179b1e36f46e8821d1ba5004e0108012802b470c7014013803a005c006800123ee004c20980590159004e00080ad002e003400e860f2032004c1618165000200a42b485950e8a0b0c0688055064e132458f8661002900a600b800d0c22004c00085e90b9e16cc10a83d2803b007400b8013058631e40008660803b005c006801d2032008429c81730982165426e828a8043004c0008c4e803b005c20180010fba003400982c3224612ac90a901902ca000426284c10b2a0a4c1c0852f248a238458983c70639005e00982c3000219844e04013858600040568017002600744498c292641004e3088001015a0164161802113824c8402188d90b66222c92f86cf00264112010c001002e135c05682c3001a406490a82bf0796008424c802918f22e3409f804109d600f4170893f00062c72020c0ad0586154a014c02109320f2c00691f7242a406462e8017000202b402c82c302ca00a4209822d0b6500a686d80ad00f240a40b79045034a1d9c25c8191029e113c28c83150092085c64640218796000405682bf001a47dc90a801700b20b0c010802908261384275803d13c6069201ecc79171a0e6a014c00d058600841df80d10d9e485480c8c5d0002005c26b86110c1e02b40b283fd0b662e1416a887f00f203dc58b85831471008636783cb000202b400691f7242a406462e801709ae18443078059058600841fe85b3170a087c07383430dee005403c87310171005600a80f70ddd008636780ad00b2104c27084dd0246059403c81a503ae053c581401d801a018a00bc6110c1e000405680590586059400b82550b5a44cc06187ed01e6121c44f40178c22183c1848595000202b402c82c302ca181c00b866d006649643a2805f20922e0c1688bbd16da170c2ee85cf203211b424385b3003a0f2c10d8275171a008417083a10782013c0bf80a31632248c53f882d00b602ac3c2829b15363f74221842d04b2395a010c00107b5005e308860f0612165400080ad00b20b0c45a88f3002e27045da800d2032018c37b88e10042087c1a18b8507fa0afc077402185860b9c2d983bf004206ac54280048043085c190817f1632299200bc60f0c2222d418d859511e60c2400080ad00b20b0c0b2924b2106236410880170b5207c433580f30e96145426080690a71005e000831b11b2184430783090b2a02b424c847f11c200341e583b9002e1ab47e1925e802b1a8c58b80068027000426e82c3138208e400b400d882a31742ee85df05860594006808d0c22183c45a8001002609dc3a58891075231e42c39058802710542ee85df05860594006808d0c22183c45a8013157a100c08187cf0b0a18a48228c790b99004e00090190bba0b0c0b2800d011a184430788b5089600540018acf002633dc506817d112e097405181f50125005616181650bba00040068415015a0234308860f116a406402c844b18f206640a78193140e04cc00a802113f22a2c05180cf0c66473a010c021141a038c206890a8043033c2c1817f0fb219d414d401583a60814544400d882a184430785dd0bbe0b0c0b28001015a0164006857304ee0f0c1848323008631e40cc84e703260504014922e801b0b0c2ef85dd0c1e184404c8001015a059420a8745013601643a5853b001a278c01082c9002a302c1e340158bbe00042ee82c302ca105404c80ad0e8a183c30880592032026c3a588910a76003401088f30592278c93484c108d214dc15f8661002a001c58a85f8802b000446993072132024c00a817f0a4e072c4e54021858600044f1831d07720b0c20a8001013202b42ee860f0c221d2c29d89e30d5a14b412784c117ae01040108c0b0be5008600085df013202b416184150bba) (ReplayFast.packedGroup 6 0x54244840910e200ca00ac00b00060b9c009844b001a0004022800516ae4bea008c0030002004436593308023002400091410006004c15d821b042a03a40728047010204bc064804701ca03a410f804b00fe0222004c0030012005c0458017001a004c01b8ac5002a00f4008805518490056006800102aa236411c803d015a02e401c8c3b20d201e401f85950045003e0648156800701dc00f841f20320054000802f001a019c001800f00c6092402d400f802a004c99790c7090e118c00680de8007000480c8003002a00bc033841500b21744846801309ae00341ac806f265e121c21b801d0472010a001d0190026005400084d7005e00340108025082a019c02c800306b201bc99780ed086e003c00e83cb008701e402e4003a032004c010841500b200540178463004a000c0b09019001a0084012801308c60054017800100ce135c5678063011e4cbc8638603054620341e6820080070054017800100ce135c0038729027a00043948013001a000c071829b0cea019403980408043406400a800109ae00bc0068067090e014c0318fb10006077c0b080690e51003e00680150002135c0178fb1006a01440108acf001e2954151808e802b003400a8c1111860f343b088c7158a173c5c4865d003e01dc55d922e802b40640008015001a004c2ca80010ec22b142b586e714760f4c10a804d245d00be0178043006e0b82021c11b023e000401c805f015900e60008239034900be00f800d0ad600bc5c49038805f00340178001015a00e48a080130abe00d405a83a8807300bc00080ad00be00340b18b89227e00d41e680fc806f00342b5402f801a0004350816d0472069403c811b007a195c08780870ad60b8a00fd019002f000400ac0ad0017002c0388013000200540a78211003d005603d800d0ad601c400083c1079602443b0802f007200540228066802b01c403d8017002a0f0400990bd065d00be038807b001a15ac1e083cb000202e4021802f010a2dfc163805700f900be00b801500e201ec006856b078202443b083cb000201140338c77221a26ac1108083006d005e00a807100f600342b583c101221d841e683cb000229cc0468acf0092005c09d910d071600e40d2810f05b600bc021806d008a065a00ac07100f600342b583c101221d84009846908c6026400a40918796003400084d71712230c60880390362086c1fc803c80f7026c4c281550136261403d8091098901ee0488155017201ea04dc17d001502460068091008a2b142b5804f0133121c01e409185ce00340388013089600040488c7711860c44608831b000a024c0058111056a08441fc83cb0c4d024e0d592fa812300041ed8b0a80f7000403a4077801a00f2038c00100e201da00ac00d0002135c022801518ee01ea047c88f128622c2046cbed0db23eb433c8fa8803714dc00d4073a2c601ca03dc07b14ed00de27f81bc80572b640d5401f806e007c015408b803e278a044c0370251006600f8018810f00dc06d4085806e08b2041c0370335020601b81f6809b00dc026407d806e1a4a03dc01f123d01de00f89c080e700dc0ac406f803e323a01ac01f006901b601b887e80d7007c4804069803e3192032c01f20a1018e00f8c0480c3007c483405f803e2e3202ec03711d5016e00f85c080ab00dc3104053803e3242027c0370701012e01b934a808f00dc4344045803e2ab2020c01f125d00fe01b883a807b007c162403b803e24b201bc01f02c900ce135866910a1002e0058084803b220400e403182a202b2015c537219603fc4274029a5f63c5a013d00b0171007e00080ad0017007c0058027003e00a4037930d02020b0c26b8b8f0bce04c4562808a805300a401382c3171e2b14029802b0356015c5c4826a805308fc013c027085242ac2988027805201bc00f8033004e0af419f914102020b0c01b80d513e61a1c018403784c611744b940338052009c00f806f058600ec4e98033145a2c3c1b08986806701bc00f8c1d057a0cfc98c81d313e62804518804504c500a60148033057a021c0154033a2ca00ac19f81aa805300a415e919d035600aa014c01f005201bc0158b0b0b6a3cc40478361183a0af416980608063365c12b829a805b4bec002402b80ba020a014c2c306b2041c01482bd051e04045ab8d15138e002a014c2c3057a0f2408382c316ae0d4c0d54021863e203403b401da132001a00dc15b064e0c8c1de807e802f08e41c38120802b003400a8dd3002e0bf41818d8f0792368200bcdb1000237446428d8e802b005c0008d8f1ba209f400a8db1007e30442b885e721b2112c6ae8c371b99005e682801b002a005c02591331ab9005e6d880290b2600fc00b81a100d5006e68280290039005600a801b1aa236c45ca827d1ba1006e0168021003a0a9c0108dbd0056006a016c2a7004236f400d80291a0a00ae0218057082a0202014c27b0029006e6ae856d003636c2010c001015a00046c78dcd1b6201646e8827d02ba19f46a880430102074c03e801f171e1b9c0618199032601cc158807a803b36c46de803f002e34148f887090f1e46aa00dd1a304521d1a00bcdcd02fa36c40008d8f0312062c6a88d05007e03846ae80bd1ba100560008d8e8027179c006c021058605940008015002e1d1400685df0026001c585801d15aa2704056858700ae)) (q (ReplayFast.packedGroup 3 0x24876800100060f6c006856b0116004426484c50032009c03a40078026005c00490ed0002000c1ed800d0ad6001c007803d015a10540458011064e1324262805300820f2c1e6846909be1374047809d012d0046000802b011606ac9098669064e058c46b83cd0225003e009800100060f6c173844b001a00a400780411311003e003867525f63c62005c0030012004c006800100160ef40db92130ec6165400d400b801a00f400985370006002c04a8013049e0034000800f2502056c11983bf17aa07f422b80ac801f165400084d7000600341df80348017004c1278011056a0adc005800d158a000c0048001001e) (q (ReplayFast.packedGroup 2 0x1c2ca804f025a107c00a9069003211a4002806100a60104035800f06c205fc14d80af0b6a00ea002c093000900660068ac50026000400480030022001c2b5804f001600c423540159fee450425b849f08d500460aa816f0071001e009800305ce112c003802d000e003e006805a800f005c009841f000e) (ReplayFast.packedGroup 1 0x2032002400b8c150012000c00b801100260034562856b00160b9c225800107b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32185 : (runProg 6 (evenMask 217) (s32185,get4 s32185 0) p32185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h48 h84 h86 h88 h96 h98 h104 h106 h108 h116 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3849,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z730 15),(R (R Z5212 u36 36) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1798,Z6308,Z1798,Z1798⟩,⟨(R u127 Z2850 127),Z7101,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4296 u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z990,(R Z5388 u86 86),Z990,Z990⟩,⟨Z2022,(R Z6547 u98 98),Z2022,Z2022⟩,⟨Z3094,(R Z7396 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u88 Z391 88),(R Z4747 u48 48),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u18 Z1305 18),(R (R Z5757 u36 36) u48 48),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2327,(R Z6721 u98 98),Z2327,Z2327⟩,⟨Z3351,Z7629,Z3351,Z3351⟩⟩,⟨⟨Z569,Z5000,Z569,Z569⟩,⟨Z1456,Z6044,Z1456,Z1456⟩,⟨(R u113 Z2538 113),Z6962,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3613,(R (R (R Z7749 u98 98) u104 104) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z753 79),(R (R Z5254 u48 48) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1871,(R Z6411 u98 98),Z1871,Z1871⟩,⟨(R u113 Z2946 113),(R Z7121 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4400,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1084,(R Z5495 u48 48),Z1084,Z1084⟩,⟨Z2096,(R Z6591 u116 116),Z2096,Z2096⟩,⟨(R u63 Z3140 63),(R Z7439 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4867 u36 36) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,Z5829,Z1337,Z1337⟩,⟨(R (R Z2369 u42 42) u48 48),Z6785,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3420,(R Z7657 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z612,(R (R Z5053 u48 48) u126 126),Z612,Z612⟩,⟨(R Z1499 u95 95),(R Z6091 u116 116),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2607 49),(R Z6985 u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3680,(R (R Z7826 u104 104) u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4098,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z5299 u48 48) u84 84),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1918,Z6463,Z1918,Z1918⟩,⟨(R u106 Z2994 106),Z7295,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z282,(R Z4560 u36 36),Z282,Z282⟩,⟨(R u88 Z1218 88),(R Z5562 u48 48),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6631 u104 104),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u63 Z3240 63),Z7478,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z488,(R Z4924 u84 84),Z488,Z488⟩,⟨Z1382,(R Z5872 u126 126),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6866 u104 104) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3496,Z7684,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z659 79),Z5103,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z6143 u104 104),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R Z2673 u36 36),Z7008,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4198 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z941 u17 17),(R (R Z5339 u86 86) u126 126),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1945 u54 54),Z6512,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u127 Z3056 127),Z7342,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4636 u48 48),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1285,(R Z5639 u48 48),Z1285,Z1285⟩,⟨Z2235,(R Z6675 u108 108),Z2235,Z2235⟩,⟨(R u63 Z3269 63),Z7587,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z512,Z4963,Z512,Z512⟩,⟨Z1414,Z5996,Z1414,Z1414⟩,⟨(R u49 Z2518 49),(R Z6929 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3559,(R Z7717 u104 104),Z3559,Z3559⟩⟩,⟨⟨Z706,(R Z5179 u48 48),Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6256 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u118 Z2800 118) u126 126),Z7056,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z737 15),(R (R Z5225 u36 36) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,Z6320,Z1809,Z1809⟩,⟨Z2876,Z7107,Z2876,Z2876⟩⟩,⟨⟨Z194,Z4316,Z194,Z194⟩,⟨(R Z1044 u17 17),(R (R Z5413 u48 48) u86 86),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z2028 u104 104),(R Z6555 u98 98),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3101,Z7417,Z3101,Z3101⟩⟩,⟨⟨Z406,(R (R Z4774 u36 36) u84 84),Z406,Z406⟩,⟨Z1315,(R (R Z5783 u36 36) u48 48),Z1315,Z1315⟩,⟨Z2339,Z6737,Z2339,Z2339⟩,⟨Z3359,Z7642,Z3359,Z3359⟩⟩,⟨⟨Z581,(R Z5019 u36 36),Z581,Z581⟩,⟨Z1479,(R Z6063 u98 98),Z1479,Z1479⟩,⟨(R u49 Z2543 49),(R Z6972 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3635,(R (R Z7754 u98 98) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3982 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z759 15),(R (R Z5272 u36 36) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1892,(R Z6423 u104 104),Z1892,Z1892⟩,⟨(R u113 Z2955 113),(R Z7125 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,(R Z4420 u126 126),Z247,Z247⟩,⟨(R Z1151 u24 24),Z5512,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2108 u42 42),(R Z6603 u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3165 127),(R Z7445 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z455,(R Z4890 u48 48),Z455,Z455⟩,⟨Z1341,Z5835,Z1341,Z1341⟩,⟨Z2376,Z6812,Z2376,Z2376⟩,⟨Z3451,(R Z7664 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R Z616 u108 108),(R Z5058 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1507,Z6108,Z1507,Z1507⟩,⟨(R u113 Z2634 113),(R Z6989 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3694,(R (R Z7843 u108 108) u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z88,(R Z4120 u126 126),Z88,Z88⟩,⟨(R u18 Z875 18),(R (R Z5308 u48 48) u84 84),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1923,(R Z6475 u108 108),Z1923,Z1923⟩,⟨(R u106 Z3011 106),Z7320,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z291,(R (R Z4574 u36 36) u48 48),Z291,Z291⟩,⟨Z1236,(R Z5577 u48 48),Z1236,Z1236⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6639 u104 104),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u127 Z3249 127),Z7570,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4933 u48 48) u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1392 u95 95),Z5910,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6888,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3517,(R Z7691 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z676,(R Z5114 u126 126),Z676,Z676⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z6152 u108 108),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2719 49),Z7012,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3737⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4230 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z966 u84 84),(R (R Z5359 u48 48) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u118 Z1970 118),Z6520,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u127 Z3063 127),Z7349,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4684,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 Z1290 18),(R (R Z5668 u36 36) u48 48),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2240 u108 108),(R Z6687 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3298 127),(R (R Z7592 u98 98) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4969 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1421 96),Z6008,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2526 113),Z6935,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3566,(R (R Z7724 u108 108) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z711,(R (R Z5189 u48 48) u126 126),Z711,Z711⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6268 u104 104),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z7067,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z742 79),(R (R Z5234 u84 84) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1815,(R Z6332 u108 108),Z1815,Z1815⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z7111 u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4354 u48 48),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1065,(R Z5421 u36 36),Z1065,Z1065⟩,⟨Z2040,(R Z6567 u98 98),Z2040,Z2040⟩,⟨(R Z3120 u108 108),Z7426,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4795 u48 48) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1321,(R Z5792 u48 48),Z1321,Z1321⟩,⟨Z2344,Z6767,Z2344,Z2344⟩,⟨Z3392,(R Z7646 u98 98),Z3392,Z3392⟩⟩,⟨⟨Z590,Z5027,Z590,Z590⟩,⟨Z1490,Z6072,Z1490,Z1490⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6976,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3642,(R (R Z7767 u98 98) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4016,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z786 79),(R (R (R Z5276 u36 36) u84 84) u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,Z6436,Z1897,Z1897⟩,⟨Z2965,(R Z7136 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z262,(R Z4456 u48 48),Z262,Z262⟩,⟨(R u88 Z1158 88),(R Z5545 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2115 106),(R Z6611 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3198 u54 54),Z7460,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z465,(R (R Z4900 u48 48) u126 126),Z465,Z465⟩,⟨Z1366,(R Z5858 u48 48),Z1366,Z1366⟩,⟨(R u106 Z2385 106),(R Z6824 u108 108),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3462,(R (R Z7670 u104 104) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5069 u48 48) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1517,Z6125,Z1517,Z1517⟩,⟨Z2654,(R (R Z6994 u98 98) u104 104),Z2654,Z2654⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4152 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z5313 u86 86),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1928,Z6491,Z1928,Z1928⟩,⟨(R u63 Z3023 63),Z7331,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z297 u86 86),Z4600,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1261 u17 17),(R (R Z5583 u48 48) u126 126),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2193,(R Z6651 u104 104),Z2193,Z2193⟩,⟨(R u127 Z3254 127),Z7574,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z499,(R Z4938 u86 86),Z499,Z499⟩,⟨Z1397,Z5960,Z1397,Z1397⟩,⟨(R Z2504 u104 104),(R Z6894 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3528,(R Z7696 u98 98),Z3528,Z3528⟩⟩,⟨⟨Z691,Z5136,Z691,Z691⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6167,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z7019 u104 104) u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3746⟩⟩,⟨⟨⟨Z174,(R Z4242 u84 84),Z174,Z174⟩,⟨(R u18 Z973 18),(R (R Z5376 u36 36) u86 86),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1980,Z6532,Z1980,Z1980⟩,⟨Z3082,(R (R Z7355 u98 98) u104 104),Z3082,Z3082⟩⟩,⟨⟨Z353,(R Z4696 u48 48),Z353,Z353⟩,⟨Z1294,(R Z5694 u48 48),Z1294,Z1294⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),Z6699,(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨Z3318,(R Z7602 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z550 79),(R Z4978 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1430,(R Z6020 u116 116),Z1430,Z1430⟩,⟨(R u113 Z2530 113),(R Z6939 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3582,(R Z7731 u116 116),Z3582,Z3582⟩⟩,⟨⟨Z716,(R (R Z5195 u84 84) u86 86),Z716,Z716⟩,⟨Z1783,Z6280,Z1783,Z1783⟩,⟨(R u63 Z2826 63),Z7074,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z747 79),(R Z5245 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z6347,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2930 49),Z7117,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4383 u36 36),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1074 u86 86),(R Z5470 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z6576 u104 104),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z3124,Z7433,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),(R Z4859 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,(R (R Z5813 u48 48) u126 126),Z1330,Z1330⟩,⟨Z2356,Z6775,Z2356,Z2356⟩,⟨Z3412,(R Z7651 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z602,Z5045,Z602,Z602⟩,⟨(R Z1494 u95 95),(R Z6083 u108 108),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2595 49),Z6981,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3663,(R Z7799 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4054 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z5281 u48 48) u84 84),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1906,Z6452,Z1906,Z1906⟩,⟨(R Z2988 u42 42),(R Z7157 u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z270,(R Z4500 u48 48),Z270,Z270⟩,⟨(R u88 Z1165 88),Z5554,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2169 106),(R Z6619 u116 116),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3202 u54 54),Z7467,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R Z483 u42 42),Z4918,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1375,(R (R Z5865 u48 48) u126 126),Z1375,Z1375⟩,⟨(R Z2398 u126 126),(R Z6836 u116 116),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3489,(R Z7678 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z648 79),(R Z5074 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1527 96),(R Z6132 u98 98),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2669,(R (R Z6998 u98 98) u116 116),Z2669,Z2669⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4176 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z924,(R Z5331 u86 86),Z924,Z924⟩,⟨Z1935,Z6500,Z1935,Z1935⟩,⟨(R u127 Z3045 127),(R Z7336 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4616,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1267,(R Z5615 u36 36),Z1267,Z1267⟩,⟨Z2212,(R Z6663 u116 116),Z2212,Z2212⟩,⟨(R u127 Z3260 127),Z7580,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4950 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1404,Z5984,Z1404,Z1404⟩,⟨(R u49 Z2511 49),Z6921,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3542,(R Z7707 u108 108),Z3542,Z3542⟩⟩,⟨⟨Z702,(R Z5155 u36 36),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6244,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z7028 u108 108) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3767⟩⟩,⟨⟨⟨Z182,(R Z4258 u86 86),Z182,Z182⟩,⟨Z980,(R (R (R Z5381 u36 36) u86 86) u126 126),Z980,Z980⟩,⟨Z2002,(R Z6540 u98 98),Z2002,Z2002⟩,⟨Z3087,(R (R Z7380 u104 104) u116 116),Z3087,Z3087⟩⟩,⟨⟨Z380,(R Z4716 u48 48),Z380,Z380⟩,⟨(R u18 Z1299 18),(R (R Z5704 u48 48) u126 126),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2300,Z6715,Z2300,Z2300⟩,⟨Z3325,(R Z7620 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z557 79),Z4989,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1439 96),Z6032,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2534 113),(R Z6943 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3593,(R (R Z7743 u98 98) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z720,(R (R (R Z5204 u48 48) u84 84) u86 86),Z720,Z720⟩,⟨(R Z1789 u36 36),Z6292,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2841 127),Z7096,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z731 15),(R (R Z5218 u48 48) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1799,(R Z6311 u98 98),Z1799,Z1799⟩,⟨(R u127 Z2852 127),(R Z7102 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4298 u48 48) u86 86),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1023,(R (R Z5393 u48 48) u86 86),Z1023,Z1023⟩,⟨(R Z2024 u104 104),(R Z6548 u98 98),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3095,Z7411,Z3095,Z3095⟩⟩,⟨⟨(R u88 Z393 88),Z4754,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u18 Z1306 18),(R (R Z5764 u36 36) u48 48),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2330,Z6723,Z2330,Z2330⟩,⟨Z3352,(R Z7631 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z576,(R Z5013 u36 36),Z576,Z576⟩,⟨Z1470,Z6052,Z1470,Z1470⟩,⟨(R u113 Z2539 113),Z6965,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3620,(R (R Z7750 u98 98) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z755 79),(R Z5256 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1873,(R Z6412 u98 98),Z1873,Z1873⟩,⟨(R u113 Z2947 113),Z7122,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4404,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1093 18),(R Z5504 u48 48),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R Z2104 u42 42),(R Z6592 u116 116),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3162 127),Z7440,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4872 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1338 u82 82),(R Z5832 u48 48),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6786 u104 104),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3432,(R Z7660 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R Z613 u108 108),Z5054,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1500,(R Z6092 u116 116),Z1500,Z1500⟩,⟨(R u49 Z2610 49),Z6986,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3689,(R (R Z7827 u104 104) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5301 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,Z6464,Z1919,Z1919⟩,⟨(R u106 Z3001 106),Z7296,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z284,(R Z4566 u36 36),Z284,Z284⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5564,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6632 u104 104),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3244 63),Z7567,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4927 u36 36) u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1388 u95 95),Z5874,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6875 u108 108) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3498,(R Z7686 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z660 79),(R Z5105 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6144 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,(R Z7009 u104 104),Z2700,Z2700⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4202 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z961,(R (R Z5348 u48 48) u86 86),Z961,Z961⟩,⟨(R u118 Z1958 118),(R Z6515 u108 108),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z3057 127),(R Z7343 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4676,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1286,(R Z5648 u48 48),Z1286,Z1286⟩,⟨(R Z2236 u108 108),(R Z6676 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3295 127),(R Z7588 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4964,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1416 u32 32),Z6000,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R u49 Z2521 49),Z6931,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3560,(R Z7720 u116 116),Z3560,Z3560⟩⟩,⟨⟨Z708,(R Z5183 u48 48),Z708,Z708⟩,⟨(R (R Z1733 u36 36) u42 42),Z6260,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z7057,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z738 15),(R Z5226 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1812,(R Z6323 u104 104),Z1812,Z1812⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7108 u98 98),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u1 Z199 1),Z4320,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1046 u17 17),(R (R (R Z5414 u48 48) u86 86) u126 126),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2029,(R Z6556 u98 98),Z2029,Z2029⟩,⟨Z3110,Z7422,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4780 u48 48) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1317,(R (R Z5784 u36 36) u48 48),Z1317,Z1317⟩,⟨Z2341,(R Z6745 u116 116),Z2341,Z2341⟩,⟨Z3375,(R Z7643 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z585,(R (R Z5020 u36 36) u126 126),Z585,Z585⟩,⟨Z1480,(R Z6064 u98 98),Z1480,Z1480⟩,⟨(R u49 Z2544 49),Z6973,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3637,(R Z7758 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z35,Z3996,Z35,Z35⟩,⟨(R u15 Z760 15),(R (R (R Z5273 u36 36) u48 48) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1893,(R Z6424 u104 104),Z1893,Z1893⟩,⟨(R u113 Z2956 113),Z7127,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z250,Z4436,Z250,Z250⟩,⟨(R Z1153 u24 24),(R Z5517 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2110 106),(R Z6604 u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3166 127),(R (R Z7446 u98 98) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z459,(R Z4894 u48 48),Z459,Z459⟩,⟨Z1343,(R Z5853 u48 48),Z1343,Z1343⟩,⟨Z2378,Z6817,Z2378,Z2378⟩,⟨Z3456,Z7666,Z3456,Z3456⟩⟩,⟨⟨(R Z617 u108 108),(R Z5059 u84 84),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1508,Z6112,Z1508,Z1508⟩,⟨(R u113 Z2635 113),Z6991,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3697,(R Z7845 u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4122 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z877 18),(R (R (R Z5309 u48 48) u84 84) u126 126),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1924,(R Z6476 u108 108),Z1924,Z1924⟩,⟨(R Z3013 u126 126),Z7321,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4576 u36 36) u48 48),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1257 u17 17),(R Z5580 u126 126),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2189,(R Z6640 u104 104),Z2189,Z2189⟩,⟨(R u127 Z3250 127),(R Z7571 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z496,(R Z4934 u84 84),Z496,Z496⟩,⟨(R Z1393 u95 95),(R Z5942 u116 116),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6889,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3521,(R (R Z7692 u98 98) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z688,(R Z5123 u48 48),Z688,Z688⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6156,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7013 u116 116),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3739⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4232 u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z967 u84 84),(R Z5361 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z6523 u116 116),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z3068,(R Z7350 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z344 79),Z4688,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1291,(R (R Z5671 u36 36) u126 126),Z1291,Z1291⟩,⟨Z2241,(R Z6688 u108 108),Z2241,Z2241⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7594 u98 98) u116 116),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4970,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1423,(R Z6012 u108 108),Z1423,Z1423⟩,⟨(R u113 Z2527 113),(R Z6936 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3572,(R Z7726 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z712,Z5190,Z712,Z712⟩,⟨(R Z1737 u42 42),Z6272,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z7069,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z743 79),(R (R Z5237 u36 36) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,Z6336,Z1817,Z1817⟩,⟨Z2912,(R Z7113 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),(R Z4356 u48 48),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1070 u86 86),Z5441,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2046,(R Z6568 u98 98),Z2046,Z2046⟩,⟨(R (R Z3121 u108 108) u116 116),Z7428,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z424 1),Z4804,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1324,(R Z5803 u48 48),Z1324,Z1324⟩,⟨Z2345,Z6768,Z2345,Z2345⟩,⟨Z3394,(R (R Z7647 u98 98) u108 108),Z3394,Z3394⟩⟩,⟨⟨Z593,(R Z5032 u48 48),Z593,Z593⟩,⟨Z1491,(R Z6075 u104 104),Z1491,Z1491⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6977 u108 108),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3644,(R Z7769 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4028,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z5277 u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1899,(R Z6439 u116 116),Z1899,Z1899⟩,⟨Z2978,Z7144,Z2978,Z2978⟩⟩,⟨⟨Z263,Z4460,Z263,Z263⟩,⟨(R u88 Z1159 88),(R (R Z5547 u36 36) u48 48),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2116 106),(R Z6612 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3199 u54 54),(R Z7461 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z471,Z4909,Z471,Z471⟩,⟨Z1369,(R (R Z5859 u48 48) u126 126),Z1369,Z1369⟩,⟨(R u106 Z2387 106),(R Z6826 u116 116),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3465,(R Z7672 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z645 79),(R Z5070 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1518,Z6127,Z1518,Z1518⟩,⟨Z2656,(R Z6995 u98 98),Z2656,Z2656⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z5323 u48 48) u86 86),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1929,Z6492,Z1929,Z1929⟩,⟨(R u63 Z3024 63),Z7332,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z298 u86 86),Z4604,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1262,Z5596,Z1262,Z1262⟩,⟨Z2198,(R Z6652 u104 104),Z2198,Z2198⟩,⟨(R u127 Z3255 127),(R Z7575 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4939 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1398,Z5968,Z1398,Z1398⟩,⟨(R (R Z2505 u104 104) u108 108),Z6900,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3531,Z7697,Z3531,Z3531⟩⟩,⟨⟨Z692,(R Z5148 u36 36),Z692,Z692⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6168,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2738 113),(R Z7021 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3756⟩⟩,⟨⟨⟨Z176,(R Z4246 u84 84),Z176,Z176⟩,⟨(R u18 Z974 18),(R (R (R Z5378 u36 36) u48 48) u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1989,(R Z6535 u98 98),Z1989,Z1989⟩,⟨Z3083,(R (R Z7357 u98 98) u108 108),Z3083,Z3083⟩⟩,⟨⟨Z366,(R Z4710 u48 48),Z366,Z366⟩,⟨(R u18 Z1296 18),Z5696,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6700,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3320,Z7604,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z551 79),(R Z4981 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1432 96),Z6027,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u113 Z2531 113),Z6940,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3585,(R Z7735 u98 98),Z3585,Z3585⟩⟩,⟨⟨Z717,(R (R (R Z5198 u36 36) u84 84) u86 86),Z717,Z717⟩,⟨(R Z1786 u36 36),(R Z6283 u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2834 127),(R Z7079 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R (R Z5248 u36 36) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z6348,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R u49 Z2932 49),(R Z7118 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4384 u36 36),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1075,(R Z5477 u48 48),Z1075,Z1075⟩,⟨(R (R Z2056 u36 36) u48 48),Z6580,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u63 Z3127 63),(R Z7434 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4863 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,Z5814,Z1333,Z1333⟩,⟨Z2357,(R Z6776 u116 116),Z2357,Z2357⟩,⟨Z3413,Z7652,Z3413,Z3413⟩⟩,⟨⟨Z603,(R Z5047 u48 48),Z603,Z603⟩,⟨(R Z1495 u95 95),(R Z6084 u108 108),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2596 49),(R Z6982 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3666,(R (R Z7800 u104 104) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4084 u36 36),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u79 Z791 79),(R Z5283 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1911,(R Z6455 u98 98),Z1911,Z1911⟩,⟨(R Z2989 u42 42),(R Z7166 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z272,Z4506,Z272,Z272⟩,⟨(R Z1181 u95 95),(R Z5555 u48 48),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2172 106),(R Z6620 u116 116),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3233 63),(R (R Z7469 u104 104) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4920 u126 126),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1376,(R Z5869 u48 48),Z1376,Z1376⟩,⟨Z2401,(R (R Z6841 u98 98) u104 104),Z2401,Z2401⟩,⟨Z3491,(R (R Z7679 u108 108) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5078 u36 36) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1529 96),Z6136,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R Z2670 u36 36),Z7001,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4184,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z925,(R Z5332 u86 86),Z925,Z925⟩,⟨Z1937,Z6503,Z1937,Z1937⟩,⟨(R u127 Z3049 127),(R Z7338 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4620 u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,Z5620,Z1273,Z1273⟩,⟨Z2215,(R Z6664 u116 116),Z2215,Z2215⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7581 u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4952,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1408,Z5988,Z1408,Z1408⟩,⟨(R u49 Z2514 49),(R Z6922 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3553,(R (R Z7713 u104 104) u108 108),Z3553,Z3553⟩⟩,⟨⟨Z703,(R (R Z5156 u36 36) u126 126),Z703,Z703⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6248,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R Z7030 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3773⟩⟩,⟨⟨⟨Z185,(R (R Z4276 u36 36) u86 86),Z185,Z185⟩,⟨(R u18 Z984 18),(R Z5382 u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2015,(R (R Z6541 u98 98) u104 104),Z2015,Z2015⟩,⟨Z3088,Z7387,Z3088,Z3088⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4718 u48 48) u126 126),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u18 Z1302 18),Z5705,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2318,Z6716,Z2318,Z2318⟩,⟨Z3326,Z7622,Z3326,Z3326⟩⟩,⟨⟨Z562,(R Z4992 u36 36),Z562,Z562⟩,⟨(R Z1444 u84 84),Z6039,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2535 113),Z6959,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3594,(R Z7744 u98 98),Z3594,Z3594⟩⟩,⟨⟨Z721,(R (R Z5206 u84 84) u86 86),Z721,Z721⟩,⟨Z1791,Z6300,Z1791,Z1791⟩,⟨(R u127 Z2846 127),(R Z7097 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z732 15),(R Z5220 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1800,(R Z6312 u98 98),Z1800,Z1800⟩,⟨Z2855,(R Z7104 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4300 u48 48) u86 86),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1025,(R (R Z5404 u48 48) u86 86),Z1025,Z1025⟩,⟨(R Z2025 u104 104),(R (R Z6551 u98 98) u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3096,Z7412,Z3096,Z3096⟩⟩,⟨⟨(R u88 Z396 88),(R Z4758 u36 36),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u18 Z1308 18),(R (R Z5775 u36 36) u48 48),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2331,(R Z6724 u104 104),Z2331,Z2331⟩,⟨Z3355,(R Z7638 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z579,(R (R Z5017 u36 36) u48 48),Z579,Z579⟩,⟨Z1471,Z6056,Z1471,Z1471⟩,⟨(R u113 Z2540 113),(R Z6968 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3632,(R (R (R Z7751 u98 98) u104 104) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z5268 u36 36) u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1885,Z6416,Z1885,Z1885⟩,⟨(R u113 Z2952 113),(R Z7123 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4406 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5506,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2105 u42 42),Z6599,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3163 127),(R Z7441 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4878,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1339 u82 82),(R Z5833 u48 48),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2372 u48 48),(R Z6790 u116 116),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3434,Z7661,Z3434,Z3434⟩⟩,⟨⟨(R Z614 u108 108),(R Z5056 u126 126),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1505,Z6099,Z1505,Z1505⟩,⟨(R u113 Z2632 113),(R Z6987 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3690,(R (R Z7831 u104 104) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4108 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5305 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,(R Z6467 u104 104),Z1920,Z1920⟩,⟨(R u106 Z3005 106),Z7299,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z286,(R Z4568 u36 36),Z286,Z286⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5565 u126 126),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z6635 u104 104) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u63 Z3247 63),(R Z7568 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z491,(R Z4928 u84 84),Z491,Z491⟩,⟨(R Z1389 u95 95),Z5882,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6878 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3500,(R Z7688 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z669,Z5106,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6147,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2713 49),Z7010,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3732⟩⟩,⟨⟨⟨Z141,(R Z4206 u84 84),Z141,Z141⟩,⟨(R Z964 u84 84),(R Z5350 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1959,(R Z6516 u108 108),Z1959,Z1959⟩,⟨(R u127 Z3061 127),(R Z7346 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4678 u48 48),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,Z5650,Z1287,Z1287⟩,⟨(R Z2237 u108 108),(R (R Z6679 u108 108) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3296 127),(R (R Z7590 u98 98) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4966,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1418,(R Z6003 u104 104),Z1418,Z1418⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6933,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3561,Z7722,Z3561,Z3561⟩⟩,⟨⟨Z709,(R Z5187 u48 48),Z709,Z709⟩,⟨(R (R Z1734 u36 36) u42 42),Z6264,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z7058 u98 98),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3866,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z739 15),(R (R Z5231 u48 48) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1813,Z6328,Z1813,Z1813⟩,⟨(R (R Z2883 u24 24) u54 54),Z7109,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u1 Z200 1),Z4336,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1048 u17 17),(R Z5415 u86 86),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2033,(R (R Z6559 u98 98) u116 116),Z2033,Z2033⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7424 u98 98),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4785 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1318,(R (R (R Z5785 u36 36) u48 48) u126 126),Z1318,Z1318⟩,⟨Z2342,Z6747,Z2342,Z2342⟩,⟨Z3378,(R Z7644 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z586,(R Z5025 u48 48),Z586,Z586⟩,⟨Z1481,Z6068,Z1481,Z1481⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6974,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3639,(R (R (R Z7760 u98 98) u108 108) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4000,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R (R Z5274 u36 36) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1894,Z6428,Z1894,Z1894⟩,⟨(R u113 Z2958 113),(R (R Z7130 u98 98) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z255,Z4448,Z255,Z255⟩,⟨(R Z1154 u24 24),(R Z5522 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2112 106),Z6607,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3175 u126 126),(R (R Z7448 u98 98) u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z460,(R Z4898 u48 48),Z460,Z460⟩,⟨Z1350,Z5855,Z1350,Z1350⟩,⟨(R u106 Z2379 106),Z6818,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3458,(R (R Z7668 u104 104) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z621 15),(R Z5061 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1509,Z6120,Z1509,Z1509⟩,⟨(R u113 Z2636 113),(R Z6992 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3699,(R Z7850 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4136,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 (R Z886 u17 17) 18),(R Z5310 u84 84),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1925,Z6480,Z1925,Z1925⟩,⟨Z3018,Z7323,Z3018,Z3018⟩⟩,⟨⟨Z295,(R Z4584 u36 36),Z295,Z295⟩,⟨(R Z1259 u17 17),(R Z5581 u48 48),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2191,(R (R Z6643 u104 104) u116 116),Z2191,Z2191⟩,⟨(R u127 Z3251 127),Z7572,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z497,(R Z4935 u84 84),Z497,Z497⟩,⟨Z1394,Z5956,Z1394,Z1394⟩,⟨(R (R Z2502 u104 104) u108 108),Z6890,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3524,(R Z7693 u98 98),Z3524,Z3524⟩⟩,⟨⟨Z689,Z5125,Z689,Z689⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z6159 u116 116),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7017 u104 104) u108 108),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3741⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4238 u48 48) u84 84),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z969,(R (R Z5373 u36 36) u86 86),Z969,Z969⟩,⟨Z1977,(R Z6524 u116 116),Z1977,Z1977⟩,⟨Z3071,Z7352,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z346 79),(R Z4692 u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1292,(R Z5683 u48 48),Z1292,Z1292⟩,⟨Z2252,(R Z6691 u116 116),Z2252,Z2252⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7596 u98 98),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4975 u48 48),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1426 96),Z6016,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u113 Z2528 113),Z6937,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3575,(R Z7727 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z714,(R Z5192 u126 126),Z714,Z714⟩,⟨Z1765,(R Z6275 u108 108),Z1765,Z1765⟩,⟨(R u63 Z2814 63),Z7070,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z744 79),(R Z5238 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R Z6339 u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2920 49),Z7114,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4370,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1071 u86 86),Z5452,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2051 u36 36) u48 48),Z6572,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7429 u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4817,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1326,(R Z5807 u48 48),Z1326,Z1326⟩,⟨Z2347,(R Z6772 u104 104),Z2347,Z2347⟩,⟨Z3397,(R Z7648 u98 98),Z3397,Z3397⟩⟩,⟨⟨Z594,Z5033,Z594,Z594⟩,⟨Z1492,Z6079,Z1492,Z1492⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6978,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3647,Z7775,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4036 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z788 79),(R Z5279 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1900,(R Z6440 u116 116),Z1900,Z1900⟩,⟨(R Z2986 u42 42),Z7151,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z267,(R Z4468 u126 126),Z267,Z267⟩,⟨(R u88 Z1161 88),(R Z5548 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,Z6615,Z2135,Z2135⟩,⟨Z3200,(R Z7463 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R Z481 u42 42),(R Z4911 u36 36),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1370,(R Z5862 u126 126),Z1370,Z1370⟩,⟨Z2389,(R Z6832 u104 104),Z2389,Z2389⟩,⟨Z3467,(R Z7673 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z646 79),(R Z5071 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1519,Z6128,Z1519,Z1519⟩,⟨Z2665,(R (R Z6996 u98 98) u108 108),Z2665,Z2665⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4168,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z917,(R Z5328 u86 86),Z917,Z917⟩,⟨Z1931,(R Z6495 u98 98),Z1931,Z1931⟩,⟨(R u63 Z3025 63),(R Z7333 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4608 u48 48),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1264,(R (R Z5613 u36 36) u48 48),Z1264,Z1264⟩,⟨Z2210,(R Z6656 u108 108),Z2210,Z2210⟩,⟨(R u127 Z3257 127),Z7577,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4942 u36 36) u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1402,Z5972,Z1402,Z1402⟩,⟨(R u49 Z2509 49),Z6917,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3536,Z7704,Z3536,Z3536⟩⟩,⟨⟨Z694,(R (R Z5153 u36 36) u48 48),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6235,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R Z7024 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3763⟩⟩,⟨⟨⟨Z178,(R Z4247 u84 84),Z178,Z178⟩,⟨Z978,(R (R Z5379 u36 36) u86 86),Z978,Z978⟩,⟨Z1990,(R Z6536 u98 98),Z1990,Z1990⟩,⟨Z3085,(R (R Z7359 u98 98) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R Z374 u24 24),(R Z4712 u48 48),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u18 Z1297 18),Z5700,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),(R Z6707 u116 116),(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,⟨Z3322,Z7611,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z555 79),(R Z4987 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1433 96),Z6028,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2532 113),(R Z6941 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3589,(R Z7740 u98 98),Z3589,Z3589⟩⟩,⟨⟨Z718,(R (R Z5199 u84 84) u86 86),Z718,Z718⟩,⟨(R Z1787 u36 36),(R Z6284 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2837 127),Z7081,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z750 79),(R Z5249 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6404,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2940 113),Z7119,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4388,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1081 18),Z5479,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2083,(R Z6584 u108 108),Z2083,Z2083⟩,⟨(R u63 Z3128 63),Z7436,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4864 u36 36) u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1335 u82 82),(R Z5824 u48 48),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2358,Z6782,Z2358,Z2358⟩,⟨Z3417,(R Z7653 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z605,(R Z5051 u48 48),Z605,Z605⟩,⟨(R Z1496 u95 95),Z6087,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2597 49),Z6983,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3670,Z7807,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4086,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z5284 u84 84) u126 126),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1912,(R Z6456 u98 98),Z1912,Z1912⟩,⟨(R Z2990 u42 42),Z7169,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z275,Z4508,Z275,Z275⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5558 u126 126),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u106 Z2181 106),Z6627,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3235 63),(R Z7470 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4921 u84 84) u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1377,(R (R Z5870 u48 48) u126 126),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6864 u104 104) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3493,(R Z7681 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5084 u48 48) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1532,Z6139,Z1532,Z1532⟩,⟨(R Z2671 u36 36),(R Z7002 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4188 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z939 u17 17),(R Z5335 u86 86),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1939,Z6504,Z1939,Z1939⟩,⟨(R u127 Z3050 127),Z7339,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4628,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1282,(R Z5621 u48 48),Z1282,Z1282⟩,⟨Z2229,Z6671,Z2229,Z2229⟩,⟨(R u63 Z3265 63),(R Z7583 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4956 u36 36),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1409,(R Z5991 u98 98),Z1409,Z1409⟩,⟨(R u49 Z2515 49),(R Z6925 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3555,(R Z7714 u104 104),Z3555,Z3555⟩⟩,⟨⟨Z704,(R Z5161 u48 48),Z704,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6252,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 Z2782 118),(R Z7035 u116 116),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3774⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4284 u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u18 Z985 18),(R Z5384 u86 86),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2016,(R (R Z6543 u98 98) u104 104),Z2016,Z2016⟩,⟨Z3091,(R (R Z7389 u108 108) u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4720 u48 48) u126 126),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u18 Z1303 18),(R Z5707 u126 126),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2319,Z6719,Z2319,Z2319⟩,⟨Z3327,(R (R Z7624 u108 108) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z565,(R Z4998 u48 48),Z565,Z565⟩,⟨Z1447,Z6040,Z1447,Z1447⟩,⟨(R u113 Z2536 113),Z6960,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3595,(R (R Z7745 u98 98) u116 116),Z3595,Z3595⟩⟩,⟨⟨Z722,(R (R (R Z5207 u84 84) u86 86) u126 126),Z722,Z722⟩,⟨Z1796,Z6303,Z1796,Z1796⟩,⟨(R u127 Z2847 127),Z7098,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z734 15),(R Z5222 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1808,Z6316,Z1808,Z1808⟩,⟨Z2859,Z7106,Z2859,Z2859⟩⟩,⟨⟨(R Z193 u84 84),(R Z4308 u86 86),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1027,(R (R Z5412 u48 48) u86 86),Z1027,Z1027⟩,⟨(R Z2027 u104 104),(R (R Z6552 u98 98) u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3097,Z7415,Z3097,Z3097⟩⟩,⟨⟨(R Z401 u104 104),(R Z4764 u48 48),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1311,(R (R Z5779 u36 36) u48 48),Z1311,Z1311⟩,⟨Z2338,(R Z6728 u116 116),Z2338,Z2338⟩,⟨Z3357,(R Z7640 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z580,(R Z5018 u36 36),Z580,Z580⟩,⟨Z1478,Z6060,Z1478,Z1478⟩,⟨Z2541,Z6970,Z2541,Z2541⟩,⟨Z3633,(R (R Z7753 u98 98) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z758,(R (R Z5269 u36 36) u84 84),Z758,Z758⟩,⟨Z1886,Z6420,Z1886,Z1886⟩,⟨(R u113 Z2953 113),Z7124,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,(R Z4408 u48 48),Z244,Z244⟩,⟨Z1129,(R Z5511 u36 36),Z1129,Z1129⟩,⟨(R Z2107 u42 42),Z6600,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3164 127),Z7443,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4879 u48 48),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1340 u82 82),(R (R Z5834 u48 48) u126 126),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u106 Z2375 106),Z6809,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3437,(R Z7662 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z5057 u84 84) u86 86),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1506,Z6100,Z1506,Z1506⟩,⟨(R u113 Z2633 113),Z6988,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3691,(R Z7841 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z4116,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5307 u48 48) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,Z6472,Z1922,Z1922⟩,⟨(R u106 Z3007 106),(R Z7304 u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z288,(R Z4572 u36 36),Z288,Z288⟩,⟨Z1235,(R Z5573 u48 48),Z1235,Z1235⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z6636 u104 104) u108 108),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3248 127),Z7569,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4929 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1390 u95 95),Z5890,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6882 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3505,(R (R Z7690 u98 98) u104 104),Z3505,Z3505⟩⟩,⟨⟨Z671,(R Z5111 u48 48),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6148,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2718 49),(R Z7011 u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3733⟩⟩,⟨⟨⟨Z158,(R (R Z4216 u36 36) u84 84),Z158,Z158⟩,⟨(R Z965 u84 84),(R (R Z5353 u36 36) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u118 Z1960 118),Z6519,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u127 Z3062 127),(R Z7348 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4680 u48 48),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1288,(R Z5652 u126 126),Z1288,Z1288⟩,⟨(R Z2238 u108 108),(R (R Z6680 u108 108) u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7591 u98 98),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4967,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1420 u32 32),Z6007,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u113 Z2525 113),Z6934,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3564,(R Z7723 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z710,(R Z5188 u48 48),Z710,Z710⟩,⟨(R Z1735 u36 36),(R Z6267 u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),(R Z7065 u116 116),(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z741 15),(R Z5232 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1814,(R Z6331 u108 108),Z1814,Z1814⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7110,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u1 Z201 1),Z4348,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1063,(R (R Z5417 u86 86) u126 126),Z1063,Z1063⟩,⟨Z2034,(R (R Z6560 u98 98) u116 116),Z2034,Z2034⟩,⟨(R Z3119 u116 116),Z7425,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4789 u36 36) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1320,(R Z5786 u36 36),Z1320,Z1320⟩,⟨Z2343,Z6764,Z2343,Z2343⟩,⟨Z3380,(R (R Z7645 u98 98) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z588,Z5026,Z588,Z588⟩,⟨Z1482,Z6071,Z1482,Z1482⟩,⟨(R u49 Z2549 49),(R Z6975 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3641,(R (R Z7762 u98 98) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4012 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),(R (R Z5275 u36 36) u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1896,(R Z6432 u108 108),Z1896,Z1896⟩,⟨Z2961,(R (R Z7134 u98 98) u116 116),Z2961,Z2961⟩⟩,⟨⟨Z261,(R Z4454 u48 48),Z261,Z261⟩,⟨(R u88 Z1156 88),Z5523,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2113 106),Z6608,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3196,Z7453,Z3196,Z3196⟩⟩,⟨⟨Z462,(R Z4899 u48 48),Z462,Z462⟩,⟨Z1364,(R Z5857 u48 48),Z1364,Z1364⟩,⟨(R u106 Z2381 106),(R Z6822 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3460,(R Z7669 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5063 u36 36) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,Z6124,Z1510,Z1510⟩,⟨(R Z2645 u116 116),(R Z6993 u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4140,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 (R Z887 u17 17) 18),(R (R Z5312 u84 84) u126 126),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1926,(R Z6484 u116 116),Z1926,Z1926⟩,⟨(R u63 Z3019 63),Z7326,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z296 u86 86),Z4592,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1260 u17 17),(R Z5582 u48 48),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2192,(R (R Z6644 u104 104) u116 116),Z2192,Z2192⟩,⟨(R u127 Z3253 127),(R Z7573 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4936 u84 84) u126 126),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1396,Z5959,Z1396,Z1396⟩,⟨(R Z2503 u108 108),(R Z6891 u98 98),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3525,(R (R Z7694 u98 98) u116 116),Z3525,Z3525⟩⟩,⟨⟨Z690,(R Z5128 u36 36),Z690,Z690⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z6160 u116 116),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7018 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3745⟩⟩,⟨⟨⟨Z172,(R (R Z4240 u48 48) u84 84),Z172,Z172⟩,⟨(R u18 Z972 18),(R (R Z5374 u36 36) u86 86),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1978,Z6531,Z1978,Z1978⟩,⟨Z3080,(R Z7354 u98 98),Z3080,Z3080⟩⟩,⟨⟨Z349,(R Z4694 u48 48),Z349,Z349⟩,⟨(R u18 Z1293 18),Z5685,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R Z6692 u116 116),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨Z3317,Z7597,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z545 79),Z4976,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 Z1427 96),(R Z6019 u116 116),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2529 113),Z6938,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3578,Z7729,Z3578,Z3578⟩⟩,⟨⟨Z715,(R (R Z5194 u84 84) u86 86),Z715,Z715⟩,⟨Z1782,(R Z6276 u108 108),Z1782,Z1782⟩,⟨(R u63 Z2815 63),Z7071,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z746 79),(R (R Z5243 u48 48) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z6340 u116 116),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u49 Z2921 49),(R Z7115 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4374,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1072 u86 86),(R (R Z5469 u36 36) u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z6575 u104 104),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7431 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4822 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R Z5812 u48 48),Z1327,Z1327⟩,⟨Z2348,(R Z6774 u108 108),Z2348,Z2348⟩,⟨Z3399,(R (R Z7649 u98 98) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z599,(R Z5043 u48 48),Z599,Z599⟩,⟨Z1493,Z6080,Z1493,Z1493⟩,⟨Z2594,(R Z6979 u116 116),Z2594,Z2594⟩,⟨Z3661,(R (R Z7798 u104 104) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4052,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z789 79),(R Z5280 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1901,Z6448,Z1901,Z1901⟩,⟨Z2987,(R Z7154 u104 104),Z2987,Z2987⟩⟩,⟨⟨Z269,(R Z4498 u48 48),Z269,Z269⟩,⟨(R u88 Z1162 88),(R (R Z5550 u36 36) u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2168 106),Z6616,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3201 u54 54),(R Z7465 u116 116),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4917 u48 48),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1371,(R Z5864 u48 48),Z1371,Z1371⟩,⟨(R u106 Z2392 106),Z6835,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3488,(R Z7675 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5072 u84 84) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1520,(R Z6131 u98 98),Z1520,Z1520⟩,⟨(R Z2668 u36 36),(R Z6997 u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4174 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z922,(R (R Z5330 u36 36) u86 86),Z922,Z922⟩,⟨Z1933,(R Z6496 u98 98),Z1933,Z1933⟩,⟨(R u63 Z3037 63),Z7335,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4612,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1265,(R Z5614 u36 36),Z1265,Z1265⟩,⟨Z2211,Z6660,Z2211,Z2211⟩,⟨(R u127 Z3258 127),(R Z7578 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z502,(R (R Z4948 u48 48) u86 86),Z502,Z502⟩,⟨Z1403,Z5980,Z1403,Z1403⟩,⟨(R u49 Z2510 49),Z6920,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3540,Z7706,Z3540,Z3540⟩⟩,⟨⟨Z695,(R Z5154 u36 36),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6236,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),Z7026,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3765⟩⟩,⟨⟨⟨Z180,(R (R Z4250 u84 84) u126 126),Z180,Z180⟩,⟨Z979,(R (R Z5380 u36 36) u86 86),Z979,Z979⟩,⟨Z2001,(R Z6539 u98 98),Z2001,Z2001⟩,⟨Z3086,(R Z7361 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R Z377 u24 24),(R Z4715 u48 48),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1298,(R Z5703 u48 48),Z1298,Z1298⟩,⟨Z2295,(R Z6708 u116 116),Z2295,Z2295⟩,⟨Z3324,(R Z7617 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z556 79),Z4988,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1436,Z6031,Z1436,Z1436⟩,⟨(R u113 Z2533 113),Z6942,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3591,(R (R Z7741 u98 98) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z719,(R (R Z5200 u84 84) u86 86),Z719,Z719⟩,⟨(R Z1788 u36 36),Z6291,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2840 127),Z7095,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R Z5252 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),Z6408,(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2943 113),Z7120,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4392,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z1082 18),(R Z5484 u48 48),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2095,Z6588,Z2095,Z2095⟩,⟨(R u63 Z3136 63),(R Z7437 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4866 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1336 u82 82),(R Z5828 u48 48),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2368,(R Z6783 u98 98),Z2368,Z2368⟩,⟨Z3418,(R Z7655 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z608,(R Z5052 u48 48),Z608,Z608⟩,⟨(R Z1497 u95 95),Z6088,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2598 49),Z6984,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3677,(R (R (R Z7824 u104 104) u108 108) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4088,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z793 79),(R (R Z5288 u48 48) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1913,Z6460,Z1913,Z1913⟩,⟨(R Z2991 u42 42),(R Z7171 u116 116),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z277,(R Z4556 u36 36),Z277,Z277⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5561,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6628,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u63 Z3239 63),(R (R Z7471 u104 104) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z486,(R Z4923 u84 84),Z486,Z486⟩,⟨Z1381,(R (R Z5871 u48 48) u126 126),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6865 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3495,(R Z7682 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z658 79),Z5100,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 Z1538 96),Z6140,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R Z2672 u36 36),Z7003,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4190 u84 84) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z940 u17 17),(R (R Z5336 u48 48) u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1942,(R Z6507 u104 104),Z1942,Z1942⟩,⟨(R u127 Z3051 127),(R Z7340 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4634 u48 48),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1283,(R Z5628 u48 48),Z1283,Z1283⟩,⟨Z2230,Z6672,Z2230,Z2230⟩,⟨(R u63 Z3266 63),(R Z7585 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z506,(R Z4962 u48 48),Z506,Z506⟩,⟨Z1410,(R Z5992 u98 98),Z1410,Z1410⟩,⟨(R u49 Z2516 49),(R Z6927 u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3557,(R (R Z7715 u104 104) u116 116),Z3557,Z3557⟩⟩,⟨⟨Z705,(R Z5168 u48 48),Z705,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6255 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 Z2791 118),Z7055,(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3793⟩⟩,⟨⟨⟨Z189,(R Z4292 u86 86),Z189,Z189⟩,⟨(R u18 Z986 18),(R (R Z5386 u48 48) u86 86),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2019,(R (R Z6544 u98 98) u104 104),Z2019,Z2019⟩,⟨Z3093,(R Z7392 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z390,(R Z4732 u126 126),Z390,Z390⟩,⟨Z1304,(R Z5755 u36 36),Z1304,Z1304⟩,⟨Z2326,Z6720,Z2326,Z2326⟩,⟨Z3341,(R Z7626 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z568,Z4999,Z568,Z568⟩,⟨Z1452,Z6043,Z1452,Z1452⟩,⟨(R u113 Z2537 113),(R Z6961 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3596,(R (R Z7748 u98 98) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z723,(R Z5208 u84 84),Z723,Z723⟩,⟨Z1797,Z6304,Z1797,Z1797⟩,⟨(R u127 Z2849 127),(R Z7100 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32185 ok32185)
