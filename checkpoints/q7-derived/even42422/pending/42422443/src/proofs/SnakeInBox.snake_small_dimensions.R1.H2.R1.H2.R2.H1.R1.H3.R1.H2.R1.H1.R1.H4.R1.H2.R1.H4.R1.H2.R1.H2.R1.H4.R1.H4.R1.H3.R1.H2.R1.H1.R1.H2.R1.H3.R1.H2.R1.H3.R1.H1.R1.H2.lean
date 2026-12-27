import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s32324 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1958079) (lf 8117369107938839773192) (lf 90117)) (node (lf 1319063) (lf 1134996726765027356) (lf 7748542335944778924082) (lf 1319063)) (node (lf 139100906021021) (lf 864774699392434200) (lf 139100906021021) (lf 139100906021021)) (node (lf 8389369941) (lf 1135024762164019286) (lf 8389369941) (lf 8389369941))) (node (node (lf 92919001325701) (lf 3309867) (lf 108861046964236) (lf 92919001325701)) (node (lf 127005875314855) (lf 1135007172595253302) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 963856090218020892) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941733) (lf 860288693830090772) (lf 1941733) (lf 1941733))) (node (node (lf 5570256915) (lf 3318163) (lf 8707745989688981749780) (lf 5570256915)) (node (lf 131403384938639) (lf 1080987066810892384) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965201) (lf 954865381221548076) (lf 7583965201) (lf 7583965201)) (node (lf 16040943823) (lf 15839256684) (lf 16040943823) (lf 16040943823))) (node (node (lf 828750302635278484) (lf 113262784528400) (lf 134151828045866) (lf 828750302635278484)) (node (lf 9076653869361651925158) (lf 116556286296080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839052823) (lf 864793391090106426) (lf 5839052823) (lf 5839052823)) (node (lf 16980599027) (lf 1098999268176199772) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335435) (lf 17248952545) (lf 7748515291257270468616) (lf 1335435)) (node (lf 4362346525) (lf 100066497314860) (lf 8707854095871248138296) (lf 4362346525)) (node (lf 11806208975238779568160) (lf 1008889887468552216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1135030266232520860) (lf 12818907144) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 11476787339) (lf 3473719) (lf 7305757406889440149516) (lf 11476787339)) (node (lf 92919941079177) (lf 927847087293972544) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241738765) (lf 8264925063722461151272) (lf 6241738765) (lf 6241738765)) (node (lf 16040911047) (lf 1098983322371915796) (lf 16040911047) (lf 16040911047))) (node (node (lf 10182981044251920580612) (lf 3457393) (lf 101166076067876) (lf 10182981044251920580612)) (node (lf 16308986035) (lf 1008889885857349648) (lf 16308986035) (lf 16308986035)) (node (lf 120410953392339) (lf 116556286296108) (lf 120410953392339) (lf 120410953392339)) (node (lf 17248952529) (lf 909832140437930040) (lf 17248952529) (lf 17248952529))) (node (node (lf 12550627475) (lf 878287699444989976) (lf 108863999754296) (lf 12550627475)) (node (lf 11511308769138242289688) (lf 6715317487938654404632) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6510272537) (lf 8265096213702441074752) (lf 6510272537) (lf 6510272537)) (node (lf 68726792364093) (lf 9002641686692668473352) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9463472261) (lf 3490065) (lf 81373255860236) (lf 9463472261)) (node (lf 319523) (lf 13087211564) (lf 8707800059272789360708) (lf 319523)) (node (lf 1630403) (lf 927827290380140572) (lf 1630403) (lf 1630403)) (node (lf 141302345474209) (lf 1098953083654496264) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 9463480452) (lf 3506497) (lf 8707773006888699510796) (lf 9463480452)) (node (lf 90068884478223274941366282) (lf 1135014321366990912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139655) (lf 927833890268758056) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040960235) (lf 12819152934) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670533) (lf 3391869) (lf 8707709969688055742500) (lf 117108525670533)) (node (lf 16443187365) (lf 105557411594256) (lf 16443187365) (lf 16443187365)) (node (lf 51132995624981) (lf 7822257252446690033710) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 909834883244310596) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663780156267462668) (lf 981891931351760920) (lf 120959433146436) (lf 85837127663780156267462668)) (node (lf 94902964506261946789871642) (lf 9297915701458217795608) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398278219) (lf 8855392031758801862734) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653501) (lf 6789140484234552836104) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 6272640659568023879692) (lf 10134560903)) (node (lf 1026913085091496068) (lf 95668451344430) (lf 9003074072938827055186) (lf 1026913085091496068)) (node (lf 118211393151111) (lf 8264979100320919928860) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990887) (lf 909804096918732812) (lf 1990887) (lf 1990887))) (node (node (lf 13892968591) (lf 3490127) (lf 114359142055956) (lf 13892968591)) (node (lf 33538124849165) (lf 1135023667417153620) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 1080956277599633448) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 1098983323848310826) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12282159239) (lf 138549404860483) (lf 103365233573926) (lf 12282159239)) (node (lf 30239992635415) (lf 1008908577555300368) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785941) (lf 8043645207327418089526) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 1098987173548294214) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117288054694580748428) (lf 837759151358033948) (lf 129756465823826) (lf 8117288054694580748428)) (node (lf 68723839311931) (lf 7084369463003828371480) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029609626) (lf 981901275053113428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 7305676339897124077576) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 155659) (lf 8658067569) (lf 8707691939896383438856) (lf 155659)) (node (lf 1269911) (lf 819747502097350696) (lf 8117504239017405317170) (lf 1269911)) (node (lf 16980091037) (lf 8043735262827291246616) (lf 16980091037) (lf 16980091037)) (node (lf 123709890978005) (lf 1080983765390327898) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 92369178402950) (lf 3359023) (lf 120955675049996) (lf 92369178402950)) (node (lf 8486285992611741450374) (lf 927843788759089210) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 981897982089117834) (lf 1008892086491807772) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443613413) (lf 891817739512496148) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013707411) (lf 3490145) (lf 8707809040083765051412) (lf 12013707411)) (node (lf 1071961176664227982) (lf 1135030262339436640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132506252353743) (lf 954868679756480556) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040714415) (lf 860288695843356722) (lf 16040714415) (lf 16040714415))) (node (node (lf 1269787) (lf 117660831105040) (lf 8707746001783609655338) (lf 1269787)) (node (lf 1515577) (lf 117655797940240) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 9298113878533520130106) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 6272523563778688778248) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7453376393276635529224) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 113260637044780) (lf 8707746011679214305340) (lf 6509830169)) (node (lf 11806492703664705568800) (lf 756690502258327580) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 794719) (lf 882780300131205128) (lf 794719) (lf 794719))) (node (node (lf 13624500363) (lf 3359035) (lf 7453367388276404027404) (lf 13624500363)) (node (lf 11342766217) (lf 963875884313002048) (lf 11342766217) (lf 11342766217)) (node (lf 5436383245) (lf 7822239234749645635624) (lf 5436383245) (lf 5436383245)) (node (lf 15503777959) (lf 882810541331480612) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268876947) (lf 3178869) (lf 111061680865316) (lf 10268876947)) (node (lf 12416606357) (lf 85764859985936) (lf 12416606357) (lf 12416606357)) (node (lf 133605361377491) (lf 1080981565829988396) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 990896933730746424) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698373275) (lf 783715955561054232) (lf 107764756545596) (lf 14698373275)) (node (lf 106115288719529) (lf 8043483061248158040088) (lf 106115288719529) (lf 106115288719529)) (node (lf 794709) (lf 8265105220901695832128) (lf 794709) (lf 794709)) (node (lf 114852675792889672121417788) (lf 6567707497755597504520) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10000375941) (lf 3293461) (lf 7231790286609372577804) (lf 10000375941)) (node (lf 1368227) (lf 837765199141748782) (lf 8707854102468317904964) (lf 1368227)) (node (lf 696389) (lf 1008892084880769052) (lf 696389) (lf 696389)) (node (lf 9445746397716005126304) (lf 860280996711710732) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1171471) (lf 3227975) (lf 90169885884436) (lf 1171471)) (node (lf 129205167022219) (lf 1008919577168183374) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644900102929432590) (lf 954855488033030184) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 860285396771553322) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 3359103) (lf 8707745998485074772004) (lf 1237015)) (node (lf 16443220117) (lf 131948911886352) (lf 16443220117) (lf 16443220117)) (node (lf 6241820741) (lf 7822347324439237607470) (lf 6241820741) (lf 6241820741)) (node (lf 13724936103172250681428) (lf 945863680263340100) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 103914386186381) (lf 1080971123154092056) (lf 115462009143366) (lf 103914386186381)) (node (lf 138001394393259) (lf 954846689523761176) (lf 138001394393259) (lf 138001394393259)) (node (lf 104575551798932480008470554) (lf 963883578008715342) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104664395965) (lf 7453223270889304653832) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 6567806579146423091212) (lf 13355835527)) (node (lf 30239321546759) (lf 837769597188259894) (lf 30239321546759) (lf 30239321546759)) (node (lf 1035945575395639430) (lf 8265006121918684200988) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 990868890211549196) (lf 1925315) (lf 1925315))) (node (node (lf 10035172900632860393480) (lf 3277139) (lf 7231925398996240449556) (lf 10035172900632860393480)) (node (lf 11068316684945203691532) (lf 1080981569252753494) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7583965263) (lf 954858784151683116) (lf 7583965263) (lf 7583965263)) (node (lf 131957302051044) (lf 12617244732) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13745439023113) (lf 107212852920336) (lf 129753513033766) (lf 13745439023113)) (node (lf 93696104730989123407855638) (lf 105561169854480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 9298023804341949300790) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 1062960575552520266) (lf 16577880279) (lf 16577880279))) (node (node (lf 8117414157133615890572) (lf 927831143905607708) (lf 134156257230956) (lf 8117414157133615890572)) (node (lf 35738221912093) (lf 8855256894083166552088) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725987057755) (lf 9298167936022699835476) (lf 68725987057755) (lf 68725987057755)) (node (lf 909407) (lf 101164197019656) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1204357) (lf 8658034785) (lf 7674692286165279014920) (lf 1204357)) (node (lf 1237135) (lf 878307491728326696) (lf 8117414170323392626744) (lf 1237135)) (node (lf 516155) (lf 9298113859841822457880) (lf 516155) (lf 516155)) (node (lf 121510733455517) (lf 105012756471820) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 5033271307) (lf 3522863) (lf 7231925394598193938444) (lf 5033271307)) (node (lf 31338833174565) (lf 981886984287633466) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436432453) (lf 864783491727196200) (lf 5436432453) (lf 5436432453)) (node (lf 16443547813) (lf 936853735786283028) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013756563) (lf 3228003) (lf 6936723459416915230756) (lf 12013756563)) (node (lf 63225878470707) (lf 1135039058432458864) (lf 63225878470707) (lf 63225878470707)) (node (lf 131956429430990) (lf 1135012667535654956) (lf 131956429430990) (lf 131956429430990)) (node (lf 1657386792662171728) (lf 936853737799548978) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3959644179) (lf 123151745310736) (lf 103366038880306) (lf 3959644179)) (node (lf 31339772715033) (lf 119854821228560) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553853078) (lf 8265123232001670463546) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 6936606350433440595976) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483101701) (lf 3326211) (lf 8707773004689676255240) (lf 2483101701)) (node (lf 10805813401) (lf 117658683621420) (lf 7674737355146901635140) (lf 10805813401)) (node (lf 1153027620231151776) (lf 8264898035527627112476) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843423) (lf 909832137216704520) (lf 1843423) (lf 1843423))) (node (node (lf 1946263563) (lf 3506491) (lf 8707745985290935238668) (lf 1946263563)) (node (lf 828755251310133384) (lf 1008911880586788928) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7315628101) (lf 837761897721184296) (lf 7315628101) (lf 7315628101)) (node (lf 131956832239784) (lf 909832139095752740) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 14295408787) (lf 3252619) (lf 129753378816036) (lf 14295408787)) (node (lf 16443220147) (lf 1008892084880637968) (lf 16443220147) (lf 16443220147)) (node (lf 8929188018558074372242) (lf 119854821228588) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 891817742196850748) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537050976269) (lf 837759151089598488) (lf 115461338054716) (lf 33537050976269)) (node (lf 12953526425) (lf 6715371531134182948888) (lf 12953526425) (lf 12953526425)) (node (lf 696345) (lf 8265123235300205346880) (lf 696345) (lf 696345)) (node (lf 139105067245789) (lf 7453151213295266594824) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 6272631652368769122316) (lf 13221666949)) (node (lf 24741763391493) (lf 927848737299611694) (lf 8117504250012521594950) (lf 24741763391493)) (node (lf 125357547602052) (lf 7822203199355556839452) (lf 125357547602052) (lf 125357547602052)) (node (lf 942183) (lf 860285394758287372) (lf 942183) (lf 942183))) (node (node (lf 5301723147) (lf 3342667) (lf 93468420816916) (lf 5301723147)) (node (lf 1053944578863022218) (lf 113262784872526) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405666967751) (lf 9298122875837170237480) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 846770194809847850) (lf 15772246187) (lf 15772246187))) (node (node (lf 5838659591) (lf 3506559) (lf 9003074047650059616292) (lf 5838659591)) (node (lf 1098981675520901268) (lf 963865983540641808) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 5704818709) (lf 8855392014166615818286) (lf 5704818709) (lf 5704818709)) (node (lf 139104664576213) (lf 1098986074036666436) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506840682645) (lf 1135014318682636312) (lf 114362765934666) (lf 121506840682645)) (node (lf 7010609527555859234970) (lf 83570937135128) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733439131) (lf 9298140911126400680014) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345000124) (lf 6272640657369000624136) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1122313) (lf 3211559) (lf 7674611223571009454092) (lf 1122313)) (node (lf 56628540203047) (lf 954870335600754742) (lf 56628540203047) (lf 56628540203047)) (node (lf 581641) (lf 7896161312436369653788) (lf 581641) (lf 581641)) (node (lf 1597603) (lf 860277698713649172) (lf 1597603) (lf 1597603))) (node (node (lf 10035389081661512728584) (lf 3359067) (lf 7748434233061047418900) (lf 10035389081661512728584)) (node (lf 25841409253391) (lf 1135024766928781398) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192783) (lf 95665565057068) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 13557555274) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825410057) (lf 95668450738192) (lf 101166478721066) (lf 3825410057)) (node (lf 135802102669491) (lf 981897974504865808) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364932) (lf 8265105215404137693238) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 945870277333106768) (lf 16577650871) (lf 16577650871))) (node (node (lf 221207) (lf 981874339434151964) (lf 7305793456577180106802) (lf 221207)) (node (lf 11658630518499585654812) (lf 7822257240352062128152) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 6241869853) (lf 8265123247394833252438) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 111059801817096) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1204359) (lf 8657838145) (lf 9002857859474782650376) (lf 1204359)) (node (lf 8191210140627507527822) (lf 92369916461096) (lf 8707746009480191049784) (lf 8191210140627507527822)) (node (lf 1564859) (lf 8265123213309972791320) (lf 1564859) (lf 1564859)) (node (lf 139103322218653) (lf 860268901815189512) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 9597722763) (lf 3309875) (lf 7453313345080875483148) (lf 9597722763)) (node (lf 10920724715757726105608) (lf 1080966176089964602) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6241738821) (lf 1080956277062205480) (lf 6241738821) (lf 6241738821)) (node (lf 1958119) (lf 990896931314827284) (lf 1958119) (lf 1958119))) (node (node (lf 1220629) (lf 3244397) (lf 6936741473815424745508) (lf 1220629)) (node (lf 12550856883) (lf 819738698689216528) (lf 12550856883) (lf 12550856883)) (node (lf 102158438020456222141603906) (lf 1080977167783411756) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194349) (lf 1098983324385181746) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537361555) (lf 13087211536) (lf 120958225186866) (lf 10537361555)) (node (lf 66524816023593) (lf 1135030259721961488) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120885333) (lf 9298239979323086733370) (lf 8120885333) (lf 8120885333)) (node (lf 70926889492541) (lf 7674476113383164837896) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4630618117) (lf 3375377) (lf 8707854069482969071624) (lf 4630618117)) (node (lf 15100813465) (lf 123158389325868) (lf 7748542345840383574084) (lf 15100813465)) (node (lf 581699) (lf 783712100156801052) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 990896930509520904) (lf 1843297) (lf 1843297))) (node (node (lf 24740957888517) (lf 3375425) (lf 8707754992490189996044) (lf 24740957888517)) (node (lf 58827026571307) (lf 1080971125838446656) (lf 58827026571307) (lf 58827026571307)) (node (lf 12249124504285802479684) (lf 8855301938875533361192) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1925227) (lf 945846088077295652) (lf 1925227) (lf 1925227))) (node (node (lf 10268876933) (lf 3539321) (lf 7674647265562168016932) (lf 10268876933)) (node (lf 12685090981) (lf 1080956277062172688) (lf 12685090981) (lf 12685090981)) (node (lf 6241820755) (lf 131949449314348) (lf 6241820755) (lf 6241820755)) (node (lf 16577880275) (lf 990895278490615868) (lf 16577880275) (lf 16577880275))) (node (node (lf 85835946946058649289785356) (lf 927848735823216664) (lf 108864805060676) (lf 85835946946058649289785356)) (node (lf 1531963) (lf 8043537104443686584344) (lf 1531963) (lf 1531963)) (node (lf 8120967193) (lf 1135012667536113728) (lf 8120967193) (lf 8120967193)) (node (lf 139105067049149) (lf 6125057697579801018376) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 7231862344203410636812) (lf 4764803079)) (node (lf 10773348921001831055364) (lf 981891932828155950) (lf 8707809069770579001418) (lf 10773348921001831055364)) (node (lf 6912925767) (lf 7822239228152575868956) (lf 6912925767) (lf 6912925767)) (node (lf 1990885) (lf 882810539720867852) (lf 1990885) (lf 1990885))) (node (node (lf 11745222795) (lf 3539277) (lf 103364025614356) (lf 11745222795)) (node (lf 59926403964965) (lf 981901280086278228) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297862) (lf 9298140890235679752232) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930605) (lf 936853737262678058) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12282175639) (lf 95668450910254) (lf 6936741474914936373286) (lf 12282175639)) (node (lf 1499191) (lf 1008906378532012048) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 1008901982096457774) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549845) (lf 945864786217418822) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386137229) (lf 107212853051420) (lf 120960238452816) (lf 103914386137229)) (node (lf 9224227823600260169882) (lf 7822203197156533583896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407790235) (lf 8855401042256591503444) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056891) (lf 6567806576947399835656) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2751602697) (lf 3506473) (lf 97865930522636) (lf 2751602697)) (node (lf 88859811120682653817520134) (lf 1080963977066709046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 663561) (lf 954848890963263516) (lf 663561) (lf 663561)) (node (lf 7315693605) (lf 765693306889125908) (lf 7315693605) (lf 7315693605))) (node (node (lf 1812111379) (lf 3539291) (lf 7453367392674450538516) (lf 1812111379)) (node (lf 11142328850567594819598) (lf 1080983770423492698) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 925777) (lf 1008906378532012076) (lf 925777) (lf 925777)) (node (lf 16175194347) (lf 13959422032) (lf 16175194347) (lf 16175194347))) (node (node (lf 101715094446217) (lf 102265520603152) (lf 114360618450986) (lf 101715094446217)) (node (lf 135801968418983) (lf 963886874261880848) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653250196) (lf 1080963974181027894) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056315) (lf 1062964973599031378) (lf 2056315) (lf 2056315))) (node (node (lf 778263) (lf 1080953531236483100) (lf 7748524321546269409330) (lf 778263)) (node (lf 106115557187741) (lf 7896071238244798824472) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555767837) (lf 1008923972329013334) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056383) (lf 129751499767816) (lf 2056383) (lf 2056383)))))) (node (node (node (node (node (lf 155653) (lf 9445859000902036996286) (lf 8707664918298619166728) (lf 155653)) (node (lf 1319055) (lf 1135014318951071772) (lf 8117477217419641045042) (lf 1319055)) (node (lf 12953559197) (lf 9298023787849274884120) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 8855446081551400173658) (lf 6241820701) (lf 6241820701))) (node (node (lf 756688309476966532) (lf 3375405) (lf 111060070252556) (lf 756688309476966532)) (node (lf 100617059360903) (lf 1135014320695902262) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 9298122869240100470812) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007269) (lf 828743701672427540) (lf 2007269) (lf 2007269))) (node (node (lf 5570453523) (lf 3375457) (lf 8707754996888236507156) (lf 5570453523)) (node (lf 855780147877691534) (lf 1080987068958376032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223377) (lf 1008908577555300396) (lf 6510223377) (lf 6510223377)) (node (lf 16040943791) (lf 15838576735) (lf 16040943791) (lf 16040943791))) (node (node (lf 828746454143238280) (lf 116559171977232) (lf 6789203553321033809962) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 981902372551442448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 9298023806540972556346) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 1099008064269221996) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597579) (lf 17248952513) (lf 8117450172732132589576) (lf 1597579)) (node (lf 6509830173) (lf 102265520603180) (lf 7305793462074738245692) (lf 6509830173)) (node (lf 11806492703664705601592) (lf 1080947481506611224) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1135028616763703452) (lf 9127583752) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 13624270987) (lf 3506487) (lf 7748479264659274694668) (lf 13624270987)) (node (lf 11342766245) (lf 927848738507571264) (lf 11342766245) (lf 11342766245)) (node (lf 7315480589) (lf 783718702192640040) (lf 7315480589) (lf 7315480589)) (node (lf 16040911015) (lf 860280998322323492) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182981046450943836164) (lf 3482023) (lf 103365099356196) (lf 10182981046450943836164)) (node (lf 8929061901273685835922) (lf 1080947480969019408) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605092925651) (lf 1135023662652096556) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731837136) (lf 936853738202202168) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14698111123) (lf 756694357796782104) (lf 114361557975096) (lf 14698111123)) (node (lf 12953526455) (lf 6862891440528599253016) (lf 12953526455) (lf 12953526455)) (node (lf 991319) (lf 8855392024062220468288) (lf 991319) (lf 991319)) (node (lf 114852675792889672658419804) (lf 6051198663690790535176) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 6567707499954620760076) (lf 10000343173)) (node (lf 352291) (lf 138549404860460) (lf 8117513256112264724548) (lf 352291)) (node (lf 1663171) (lf 954848888547016732) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 860268902083624972) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10470137994) (lf 3522881) (lf 8117504218126684389388) (lf 10470137994)) (node (lf 90068884532266470469812234) (lf 954876383787122766) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 8043735271623384268840) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846266603) (lf 882796792805621798) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295474325) (lf 3416479) (lf 7305793448880598712356) (lf 14295474325)) (node (lf 16443187349) (lf 113254932512784) (lf 16443187349) (lf 16443187349)) (node (lf 64327135158341) (lf 9297996778346138517550) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 936856481008582724) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736230924) (lf 1008895936929988632) (lf 129755526299716) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665754) (lf 783709901133545496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978131) (lf 9298113889528636407886) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224522429) (lf 6936714436824497684488) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 91268860657676) (lf 11208302727)) (node (lf 1368103) (lf 107214061633582) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442498) (lf 837755300651417628) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892547) (lf 936825694683004940) (lf 1892547) (lf 1892547))) (node (node (lf 927837190347636870) (lf 3539279) (lf 120956211920916) (lf 927837190347636870)) (node (lf 59927477723173) (lf 981902379597906006) (lf 59927477723173) (lf 59927477723173)) (node (lf 1712209) (lf 9298239969427482083368) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 12819251250) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429642887) (lf 89620398407696) (lf 107763280150566) (lf 14429642887)) (node (lf 65424633258023) (lf 1135009369000722448) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 8265006136212335362102) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147447) (lf 936859779543466058) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414157133615939732) (lf 878304192388087836) (lf 134154512400466) (lf 8117414157133615939732)) (node (lf 33539064438813) (lf 7822239225953552613400) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956382669815962) (lf 9298140914424935563348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 7453250292487068925960) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067553) (lf 7231970428395444469768) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 878301994170105896) (lf 9002956961756329164850) (lf 1269903)) (node (lf 1135012671898730652) (lf 8265096191712208519192) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103322218715) (lf 1080987063925211232) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 92369178402948) (lf 3408175) (lf 129751768203276) (lf 92369178402948)) (node (lf 8486322021408760414342) (lf 954870335869190202) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053955576127045770) (lf 9298167905236374257692) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906676933) (lf 891794096455729172) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161191059) (lf 3514795) (lf 9003074038853966594068) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 1135030264486920288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15034097870) (lf 1008911876090232876) (lf 15034097870) (lf 15034097870)) (node (lf 8855513644349823500462) (lf 860290894866645042) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1946378251) (lf 119857706909712) (lf 8707800044979138199594) (lf 1946378251)) (node (lf 35737953558569) (lf 1135024762163740688) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 8265105217603160948794) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 76974940848136) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 3260675) (lf 7674737322161552801800) (lf 1089541)) (node (lf 4362346513) (lf 113262784528428) (lf 7453376421863937851452) (lf 4362346513)) (node (lf 869299194305118368) (lf 7822176177757792567324) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 778331) (lf 891817738707189768) (lf 778331) (lf 778331))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 7674728317161321299980) (lf 7453250302387237781643)) (node (lf 12416524453) (lf 963877535526600768) (lf 12416524453) (lf 12416524453)) (node (lf 7315628113) (lf 819747499211669544) (lf 7315628113) (lf 7315628113)) (node (lf 16175128745) (lf 882795693293994020) (lf 16175128745) (lf 16175128745))) (node (node (lf 117108257235091) (lf 3277173) (lf 114360215797796) (lf 117108257235091)) (node (lf 16443187379) (lf 864776894657298448) (lf 16443187379) (lf 16443187379)) (node (lf 120410953375891) (lf 117655797940268) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896947) (lf 1062954527768805432) (lf 7986896947) (lf 7986896947))) (node (node (lf 8043618171440365453450) (lf 878297595049787416) (lf 108864268189756) (lf 8043618171440365453450)) (node (lf 106115288719513) (lf 702645112806801432) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120967253) (lf 8855401031261475225664) (lf 8120967253) (lf 8120967253)) (node (lf 114852565098911132447113276) (lf 6936642379230459625480) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074117765) (lf 3326229) (lf 7453151215494289850380) (lf 11074117765)) (node (lf 1400995) (lf 864786796906020910) (lf 9003002007648207601732) (lf 1400995)) (node (lf 125908377182341) (lf 1080949679992438812) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564843680) (lf 765688908842614796) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 3154255887) (lf 3260743) (lf 7231862348601457147924) (lf 3154255887)) (node (lf 837765199679471754) (lf 1008919579315667022) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858300615) (lf 9298113868637915480104) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 801734198536060970) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691192343) (lf 3383707) (lf 9002893903664964468772) (lf 3691192343)) (node (lf 16443023509) (lf 8053424144) (lf 16443023509) (lf 16443023509)) (node (lf 7852499029) (lf 7896161322331974303790) (lf 7852499029) (lf 7852499029)) (node (lf 13724918087124272316500) (lf 990899676537126980) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 121506572230797) (lf 89620399194136) (lf 120959567364166) (lf 121506572230797)) (node (lf 138001260109995) (lf 963853888912719896) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961242) (lf 9298122896727891165262) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 7674584199774221926408) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 6789167508031340363788) (lf 11208417415)) (node (lf 56628540153895) (lf 864791194952532022) (lf 56628540153895) (lf 56628540153895)) (node (lf 581701) (lf 864776898415689756) (lf 581701) (lf 581701)) (node (lf 1925283) (lf 1062954524816015372) (lf 1925283) (lf 1925283))) (node (node (lf 82209907356971112272592904) (lf 3293523) (lf 7305712375291212873748) (lf 82209907356971112272592904)) (node (lf 11068532865973856059404) (lf 1080981571400237142) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436465169) (lf 963865983540641836) (lf 5436465169) (lf 5436465169)) (node (lf 138554573168874) (lf 13154902084) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 31337759285257) (lf 92369915805712) (lf 134151559610406) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 1135012667535654928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 8265096208204882935862) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 1062960569982378058) (lf 16577880247) (lf 16577880247))) (node (node (lf 270363) (lf 927848736091652124) (lf 7231970451485188653106) (lf 270363)) (node (lf 68723839311917) (lf 819738703118647320) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555816989) (lf 1080980466855444564) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 103363220307976) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1335429) (lf 8658034753) (lf 7748479262460251439112) (lf 1335429)) (node (lf 1564823) (lf 963877533915988008) (lf 8707709980683172020280) (lf 1564823)) (node (lf 516151) (lf 8265105198911463276568) (lf 516151) (lf 516151)) (node (lf 139103053766813) (lf 134153237332063) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 2885804043) (lf 3162419) (lf 7305712370893166362636) (lf 2885804043)) (node (lf 22542605918217) (lf 981891933633462330) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241787979) (lf 927833887449907240) (lf 6241787979) (lf 6241787979)) (node (lf 15369543845) (lf 936830092729516052) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161240211) (lf 3260771) (lf 93469494558756) (lf 14161240211)) (node (lf 11289668611578869858322) (lf 138549404860536) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16107962577) (lf 963883575726948396) (lf 16107962577) (lf 16107962577)) (node (lf 13577380161132323242064) (lf 945860937054306354) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3959644171) (lf 123158389325840) (lf 107764085456946) (lf 3959644171)) (node (lf 66524279136297) (lf 1135026961187029008) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 981886981401952314) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 7231754255613330292744) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3408135) (lf 8117504215927661133832) (lf 4630585349)) (node (lf 12953329821) (lf 117660831105068) (lf 8707755023276515573828) (lf 12953329821)) (node (lf 1153027620231119008) (lf 8855193845887406506012) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1827035) (lf 1004417075240370184) (lf 1827035) (lf 1827035))) (node (node (lf 24740957921293) (lf 3178813) (lf 7453376395475658784780) (lf 24740957921293)) (node (lf 1400875) (lf 1008911876090257472) (lf 1400875) (lf 1400875)) (node (lf 6241689613) (lf 9297996775047603634216) (lf 6241689613) (lf 6241689613)) (node (lf 15436906664) (lf 909817291058266148) (lf 15436906664) (lf 15436906664))) (node (node (lf 86321931657349) (lf 3375481) (lf 134151425392676) (lf 86321931657349)) (node (lf 12013838485) (lf 92361929850896) (lf 12013838485) (lf 12013838485)) (node (lf 8929206032956583854226) (lf 1080987063388209196) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846332147) (lf 909830485197799484) (lf 16846332147) (lf 16846332147))) (node (node (lf 51129237020685) (lf 878304192119652376) (lf 120958896275516) (lf 51129237020685)) (node (lf 12416524441) (lf 7084306412609045069848) (lf 12416524441) (lf 12416524441)) (node (lf 8120868889) (lf 1008911877701107776) (lf 8120868889) (lf 8120868889)) (node (lf 139105067245757) (lf 7674512142180183867400) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13221798021) (lf 3473693) (lf 90169349013516) (lf 13221798021)) (node (lf 55528357437477) (lf 954858789453594670) (lf 8707854103567829532742) (lf 55528357437477)) (node (lf 1026937276495052932) (lf 7895990175650529263644) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 106994141370981130044981282) (lf 860288693293219852) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3154239495) (lf 3375437) (lf 7231889370199221420052) (lf 3154239495)) (node (lf 8633913991695749628042) (lf 1135020366734786638) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858267791) (lf 8265123222106065813544) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023324234301610) (lf 882810541734133802) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5838921751) (lf 3539327) (lf 93469628776486) (lf 5838921751)) (node (lf 1098979476094877844) (lf 95665565057040) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 7852433429) (lf 954858786567913518) (lf 7852433429) (lf 7852433429)) (node (lf 16980549875) (lf 1098986069003329604) (lf 16980549875) (lf 16980549875))) (node (node (lf 103914654638221) (lf 756694358065217564) (lf 120959835799626) (lf 103914654638221)) (node (lf 9224227824150620029098) (lf 1134990677302935576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139083) (lf 1008919574282502222) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 91268592222216) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 22541129293829) (lf 3309863) (lf 8117333081340843999244) (lf 22541129293829)) (node (lf 56628003266567) (lf 981884785264377910) (lf 56628003266567) (lf 56628003266567)) (node (lf 663621) (lf 8043735265026314502172) (lf 663621) (lf 663621)) (node (lf 8929278100447367282850) (lf 738671709124853780) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035389081661512712200) (lf 3391835) (lf 6936804515414115024916) (lf 10035389081661512712200)) (node (lf 61026049810471) (lf 1008926174237950042) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412305) (lf 837769590141796396) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584210991) (lf 13556768842) (lf 7584210991) (lf 7584210991))) (node (node (lf 84122774184073) (lf 107214061027344) (lf 103365502009386) (lf 84122774184073)) (node (lf 101717107859607) (lf 1008919572671741968) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 963870383869182006) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1112522164304265398) (lf 990906273606893648) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 221199) (lf 981891931620196380) (lf 7748515314347014651954) (lf 221199)) (node (lf 11658900736126696767532) (lf 837753101628162072) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 68725718605853) (lf 8855419057754612645974) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 114358336749576) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1335431) (lf 17249050865) (lf 7305793433487435923464) (lf 1335431)) (node (lf 1318945) (lf 107213658980392) (lf 9002893914660080746552) (lf 1318945)) (node (lf 1564855) (lf 8855419023669752184856) (lf 1564855) (lf 1564855)) (node (lf 139103053717661) (lf 666607518017028104) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 10403029131) (lf 3326259) (lf 8117396131735627300876) (lf 10403029131)) (node (lf 1333096278779019272) (lf 102265521111098) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7315480645) (lf 92367030157352) (lf 7315480645) (lf 7315480645)) (node (lf 2023655) (lf 990873288258060308) (lf 2023655) (lf 2023655))) (node (node (lf 46731190542357) (lf 3285391) (lf 7674611236765148987428) (lf 46731190542357)) (node (lf 12282388627) (lf 864774695634010128) (lf 12282388627) (lf 12282388627)) (node (lf 102157552558725185994768402) (lf 963886874261880876) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194321) (lf 860290895269298232) (lf 16175194321) (lf 16175194321))) (node (node (lf 10537361547) (lf 138549404860432) (lf 129754318340146) (lf 10537361547)) (node (lf 66524816023577) (lf 138546787581968) (lf 66524816023577) (lf 66524816023577)) (node (lf 5839167513) (lf 1135009369001230394) (lf 5839167513) (lf 5839167513)) (node (lf 68727329366109) (lf 7748263089678137262088) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483200005) (lf 3408145) (lf 9003001974662858768392) (lf 2483200005)) (node (lf 15101075617) (lf 131952334995500) (lf 8117477227315245695044) (lf 15101075617)) (node (lf 614467) (lf 819740897712635932) (lf 614467) (lf 614467)) (node (lf 106390194929471084095471648) (lf 990866691188293640) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 3020136461) (lf 3408193) (lf 7674755338759085572108) (lf 3020136461)) (node (lf 32438613270539) (lf 105564055994432) (lf 32438613270539) (lf 32438613270539)) (node (lf 12249052440094292082700) (lf 864783495485456424) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7315742795) (lf 990882084351082532) (lf 7315742795) (lf 7315742795))) (node (node (lf 117108257235077) (lf 3187075) (lf 8707691955289546227748) (lf 117108257235077)) (node (lf 12685090965) (lf 92367030124560) (lf 12685090965) (lf 12685090965)) (node (lf 5704933445) (lf 1135039055815114796) (lf 5704933445) (lf 5704933445)) (node (lf 16577880243) (lf 1098983325056270396) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127537679366701088780) (lf 954870333587488792) (lf 111063828348996) (lf 85837127537679366701088780)) (node (lf 33539064487979) (lf 8264898033328603856920) (lf 33539064487979) (lf 33539064487979)) (node (lf 991257) (lf 7896161339924160348238) (lf 991257) (lf 991257)) (node (lf 141304224719085) (lf 6272631650169745866760) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4765048839) (lf 3408159) (lf 7453223273088327909388) (lf 4765048839)) (node (lf 10773348923200854310916) (lf 1008901984982138926) (lf 8707854105766852788298) (lf 10773348923200854310916)) (node (lf 56630687883271) (lf 819740902141902876) (lf 56630687883271) (lf 56630687883271)) (node (lf 1876163) (lf 882782499154460684) (lf 1876163) (lf 1876163))) (node (node (lf 13892706443) (lf 3359055) (lf 107762072190996) (lf 13892706443)) (node (lf 33538124898317) (lf 1008922877850550356) (lf 33538124898317) (lf 33538124898317)) (node (lf 8191291231262545068174) (lf 8855446054063609479208) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194605) (lf 936842187357421610) (lf 7584194605) (lf 7584194605))) (node (node (lf 14429659287) (lf 102265520676922) (lf 8707628905994274553894) (lf 14429659287)) (node (lf 31339772796967) (lf 100063611633680) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 1135002771931463726) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980628) (lf 945864779774967878) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 121506572181645) (lf 783715955829489692) (lf 129756331606096) (lf 121506572181645)) (node (lf 1548349) (lf 783709906099617816) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675210) (lf 963886876543598676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 6789167505832317108232) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2751668233) (lf 3162411) (lf 101164465455116) (lf 2751668233)) (node (lf 100617059377319) (lf 1080971125167358006) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 9298113862040845713436) (lf 1663051) (lf 1663051)) (node (lf 7852564549) (lf 12819005460) (lf 7852564549) (lf 7852564549))) (node (node (lf 3422724115) (lf 3178845) (lf 7674728321559367811092) (lf 3422724115)) (node (lf 96218744414351) (lf 119859854639194) (lf 96218744414351) (lf 96218744414351)) (node (lf 663569) (lf 1080963973643681836) (lf 663569) (lf 663569)) (node (lf 16175194343) (lf 14094426194) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715631349897) (lf 105564055535632) (lf 115460130095146) (lf 101715631349897)) (node (lf 135801968418967) (lf 981901273039798288) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 1135007169977974838) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 1062964968028889170) (lf 8389615707) (lf 8389615707))) (node (node (lf 778255) (lf 1080971123422527516) (lf 8117459203021131530290) (lf 778255)) (node (lf 139101174472891) (lf 8043645190834743672856) (lf 139101174472891) (lf 139101174472891)) (node (lf 8389402717) (lf 9298167937122211463254) (lf 8389402717) (lf 8389402717)) (node (lf 2023663) (lf 134149546344456) (lf 2023663) (lf 2023663)))))) (node (node (node (node (node (lf 286725) (lf 2105473) (lf 6936804508817045258248) (lf 286725)) (node (lf 1564833) (lf 92369915838504) (lf 9002920932959310135346) (lf 1564833)) (node (lf 16980123837) (lf 8043708241229526974488) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 1008926171352268890) (lf 8389369885) (lf 8389369885))) (node (node (lf 83572078723204) (lf 3391789) (lf 114358605185036) (lf 83572078723204)) (node (lf 6715398561535624495238) (lf 864793393975787578) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129206509461643) (lf 8265123215508996046876) (lf 129206509461643) (lf 129206509461643)) (node (lf 1876165) (lf 882810540257738772) (lf 1876165) (lf 1876165))) (node (node (lf 10134659219) (lf 3408225) (lf 8707773011286746021908) (lf 10134659219)) (node (lf 1071961176664260774) (lf 123156242038880) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965201) (lf 102262634922028) (lf 7583965201) (lf 7583965201)) (node (lf 16040911055) (lf 16376127604) (lf 16040911055) (lf 16040911055))) (node (node (lf 828750302635278472) (lf 116561319460880) (lf 8707691958588081111082) (lf 828750302635278472)) (node (lf 9076653869361651826838) (lf 1008923970718318608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 8855392020763685584954) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 5460866824533992112136) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335443) (lf 17248821441) (lf 8707745983091911983112) (lf 1335443)) (node (lf 2214797329) (lf 105564055535660) (lf 7748515319844572790844) (lf 2214797329)) (node (lf 96718788228421268288241696) (lf 9298239960631389061144) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135030266232471708) (lf 860288693024784392) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 11476885643) (lf 3211577) (lf 8707709956493916209164) (lf 11476885643)) (node (lf 101716168335497) (lf 954868685058244672) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241787973) (lf 9297942731852075089960) (lf 6241787973) (lf 6241787973)) (node (lf 16577781959) (lf 12819136548) (lf 16577781959) (lf 16577781959))) (node (node (lf 10182981046451145187332) (lf 3506545) (lf 107763145932836) (lf 10182981046451145187332)) (node (lf 12685090995) (lf 83570936971280) (lf 12685090995) (lf 12685090995)) (node (lf 118211795902611) (lf 981902372551442476) (lf 118211795902611) (lf 118211795902611)) (node (lf 1990771) (lf 945860937456959544) (lf 1990771) (lf 1990771))) (node (node (lf 12550627467) (lf 89620398571544) (lf 129754720993336) (lf 12550627467)) (node (lf 12416639145) (lf 7084252369413516525592) (lf 12416639145) (lf 12416639145)) (node (lf 712729) (lf 954868682172563520) (lf 712729) (lf 712729)) (node (lf 114852675792889672658419772) (lf 6272559592575707807752) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11074084997) (lf 3178773) (lf 6789068428839538032652) (lf 11074084997)) (node (lf 417827) (lf 138551552344108) (lf 8707809066472044118084) (lf 417827)) (node (lf 1728707) (lf 963856087935975452) (lf 1728707) (lf 1728707)) (node (lf 1013431976714698912) (lf 666609717040283660) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 85771370446980) (lf 3547567) (lf 8707800028486463782924) (lf 85771370446980)) (node (lf 102816082649227) (lf 963883583041880142) (lf 102816082649227) (lf 102816082649227)) (node (lf 100948774286038799349235726) (lf 8265096200508301541416) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 945847187588923430) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295408773) (lf 3473789) (lf 7453367401470543560740) (lf 14295408773)) (node (lf 12684927125) (lf 116553870049296) (lf 12684927125) (lf 12684927125)) (node (lf 46734814781461) (lf 7822284274044454305838) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867123) (lf 1004417079266902084) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86322065875085) (lf 1008913529116033048) (lf 134153572876356) (lf 86322065875085)) (node (lf 94905178124558541550600218) (lf 819738698689380376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398212635) (lf 8043744299713359953998) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104664527069) (lf 7231862342004387381256) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 6936723446222775697420) (lf 13355786375)) (node (lf 30239724216359) (lf 1135002774548742190) (lf 30239724216359) (lf 30239724216359)) (node (lf 963883583311200390) (lf 9297996768450533867548) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892515) (lf 945860934504169484) (lf 1892515) (lf 1892515))) (node (node (lf 9346855575561) (lf 3162451) (lf 129752305074196) (lf 9346855575561)) (node (lf 59926403915789) (lf 1008923975214694486) (lf 59926403915789) (lf 59926403915789)) (node (lf 663631) (lf 1134999473396580392) (lf 663631) (lf 663631)) (node (lf 1135039063399416036) (lf 12819300408) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14429905047) (lf 107212584452112) (lf 108862791794726) (lf 14429905047)) (node (lf 65424633159703) (lf 954868679756480528) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 8855301946572114755638) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 945866978798223434) (lf 7986798679) (lf 7986798679))) (node (node (lf 8117414157133615939724) (lf 864780749122306076) (lf 129757136912476) (lf 8117414157133615939724)) (node (lf 68723570860077) (lf 8043600154838469885976) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 8855446078252865290324) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 8707628889501600137224) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1106053) (lf 8658067521) (lf 7305757404690416893960) (lf 1106053)) (node (lf 1564827) (lf 837761900606865448) (lf 7231970454783723536440) (lf 1564827)) (node (lf 1564735) (lf 8855392002071987912728) (lf 1564735) (lf 1564735)) (node (lf 123709890977949) (lf 1135030259722158176) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 1138699) (lf 3457327) (lf 134149814779916) (lf 1138699)) (node (lf 8486322024707295297670) (lf 963872585778118714) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 1134992876326813724) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906676901) (lf 909832138022010900) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013723795) (lf 3539297) (lf 6272640672762163413028) (lf 12013723795)) (node (lf 1466419) (lf 131952335061104) (lf 1466419) (lf 1466419)) (node (lf 16107839694) (lf 1080969471201902636) (lf 16107839694) (lf 16107839694)) (node (lf 1974385) (lf 891817741525762098) (lf 1974385) (lf 1974385))) (node (node (lf 3959660571) (lf 119859854393360) (lf 8707854088174666743850) (lf 3959660571)) (node (lf 35737953558553) (lf 1008926169741606928) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917328870719638) (lf 963872582892437562) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 6567671468958578475016) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 872488965) (lf 3285391) (lf 8117459179931387346952) (lf 872488965)) (node (lf 6509830161) (lf 116559171977260) (lf 7748542341442337062972) (lf 6509830161)) (node (lf 1153027620231151800) (lf 7895963154052764991516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778327) (lf 891787499385962504) (lf 778327) (lf 778327))) (node (node (lf 1155085) (lf 3440955) (lf 7748515293456293724172) (lf 1155085)) (node (lf 11342749833) (lf 981890282822516800) (lf 11342749833) (lf 11342749833)) (node (lf 6241787917) (lf 7084387486198430908456) (lf 6241787917) (lf 6241787917)) (node (lf 16175112361) (lf 891817740586237988) (lf 16175112361) (lf 16175112361))) (node (node (lf 10537312403) (lf 3309941) (lf 115459727441956) (lf 10537312403)) (node (lf 12685041829) (lf 954848888546885648) (lf 12685041829) (lf 12685041829)) (node (lf 8929206034056162730178) (lf 1008926169741606956) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255332403) (lf 882810542942093372) (lf 8255332403) (lf 8255332403))) (node (node (lf 1286173) (lf 819744752580083736) (lf 111063291478076) (lf 1286173)) (node (lf 101717107875993) (lf 9297861658262689251352) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510256153) (lf 963875881427320896) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792886373586534460) (lf 7231790284410349322248) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221601413) (lf 3277083) (lf 8707529812508821061644) (lf 13221601413)) (node (lf 1466531) (lf 878307492130979886) (lf 9003074065242245660740) (lf 1466531)) (node (lf 125358554259650) (lf 85769960390684) (lf 125358554259650) (lf 125358554259650)) (node (lf 942181) (lf 12818939916) (lf 942181) (lf 942181))) (node (node (lf 5301739535) (lf 3342663) (lf 7748371182666264117268) (lf 5301739535)) (node (lf 1053944579064422562) (lf 1080977171206242382) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405666967755) (lf 8265105207707556298792) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 860288695306485802) (lf 16846250187) (lf 16846250187))) (node (node (lf 5838675991) (lf 3408255) (lf 8707800041680603316260) (lf 5838675991)) (node (lf 846777896962130068) (lf 138546786959376) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 6241820693) (lf 8043735274921919152174) (lf 6241820693) (lf 6241820693)) (node (lf 13724936101522781798484) (lf 1062957277017636932) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 121508719730843) (lf 107212585238552) (lf 129755660517446) (lf 121508719730843)) (node (lf 138001260109979) (lf 1008889885857513496) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357895706) (lf 8855419053356566134862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131228) (lf 8117306057544056471560) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355901063) (lf 3309861) (lf 6936741460621285212172) (lf 13355901063)) (node (lf 56627600613383) (lf 878307492667850806) (lf 56627600613383) (lf 56627600613383)) (node (lf 4765294601) (lf 9298023790048298139676) (lf 4765294601) (lf 4765294601)) (node (lf 1990851) (lf 1062926485121916940) (lf 1990851) (lf 1990851))) (node (node (lf 10035389073414974177288) (lf 3342675) (lf 7453286327881157722132) (lf 10035389073414974177288)) (node (lf 11068532865973856010252) (lf 117658683899990) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6510223439) (lf 1008901980485435436) (lf 6510223439) (lf 6510223439)) (node (lf 138554371817700) (lf 13154115652) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1677893641) (lf 10939105296) (lf 8707745999584586399782) (lf 1677893641)) (node (lf 101717107957927) (lf 954876376337989648) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206549) (lf 8855392018564662329398) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781975) (lf 1098989372571549770) (lf 16577781975) (lf 16577781975))) (node (node (lf 270351) (lf 954870333855924252) (lf 7748479285549995622450) (lf 270351)) (node (lf 68723839311901) (lf 9297978751853001097240) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241869909) (lf 9298239993616737894484) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 107761266884616) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1597573) (lf 8657969249) (lf 8117414143935113560072) (lf 1597573)) (node (lf 1564815) (lf 981877088682983464) (lf 7453367412465659838520) (lf 1564815)) (node (lf 516143) (lf 963853891194765336) (lf 516143) (lf 516143)) (node (lf 139103322218709) (lf 630578720997998600) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 2885902347) (lf 3227955) (lf 6936804511016068513804) (lf 2885902347)) (node (lf 31338833174537) (lf 1008908582051905594) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315529803) (lf 963862685005742120) (lf 7315529803) (lf 7315529803)) (node (lf 1892455) (lf 945860935041040404) (lf 1892455) (lf 1892455))) (node (node (lf 14161436819) (lf 3309923) (lf 6567806592340562624548) (lf 14161436819)) (node (lf 11289920813158002606098) (lf 138551552344184) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728595) (lf 981897974504865836) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723024) (lf 990896933328093234) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 6107389979) (lf 131952334995472) (lf 114361155321906) (lf 6107389979)) (node (lf 66524279136281) (lf 1080987063388209168) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510272597) (lf 1008908579166224442) (lf 6510272597) (lf 6510272597)) (node (lf 68727732019293) (lf 7305541231908302716936) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1409392645) (lf 3457287) (lf 8707800026287440527368) (lf 1409392645)) (node (lf 15100813469) (lf 119857706909740) (lf 9002902928456405270596) (lf 15100813469)) (node (lf 1597507) (lf 756690507358601244) (lf 1597507) (lf 1597507)) (node (lf 1827031) (lf 945860934235734024) (lf 1827031) (lf 1827031))) (node (node (lf 1946296333) (lf 3277117) (lf 7674737324360576057356) (lf 1946296333)) (node (lf 32438747504683) (lf 1008913531800387648) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315431437) (lf 7822284270745919422504) (lf 7315431437) (lf 7315431437)) (node (lf 16108011688) (lf 936838888822538276) (lf 16108011688) (lf 16108011688))) (node (node (lf 10537345173) (lf 3424633) (lf 7305712384087305895972) (lf 10537345173)) (node (lf 16443138213) (lf 927833887449874448) (lf 16443138213) (lf 16443138213)) (node (lf 8929206034056095482002) (lf 123153356161068) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 936852082962071612) (lf 16443662547) (lf 16443662547))) (node (node (lf 51131384569877) (lf 864780748853870616) (lf 129754989428796) (lf 51131384569877)) (node (lf 106115288604825) (lf 7822176175558769311768) (lf 106115288604825) (lf 106115288604825)) (node (lf 991329) (lf 9298167925027583557696) (lf 991329) (lf 991329)) (node (lf 139105067180253) (lf 8117233999950018412552) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 7231862348606289805445) (lf 3490077) (lf 6789140486433576091660) (lf 7231862348606289805445)) (node (lf 10773096719422698307588) (lf 963865988708352046) (lf 8117504252211544850506) (lf 10773096719422698307588)) (node (lf 1630279) (lf 783712105122873372) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 860290892316508172) (lf 1892581) (lf 1892581))) (node (node (lf 5301723143) (lf 3391821) (lf 97866467393556) (lf 5301723143)) (node (lf 33538124898341) (lf 1135020368882270286) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532717255) (lf 8855419032465845207080) (lf 131405532717255) (lf 131405532717255)) (node (lf 1941613) (lf 882798991828877354) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 10939293712) (lf 6567806593440074252326) (lf 10268893331)) (node (lf 1098981675118133396) (lf 864791188308672528) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 64327672045637) (lf 9298113871936450363438) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662549) (lf 909835982755938374) (lf 16443662549) (lf 16443662549))) (node (node (lf 121506840682637) (lf 878294296783290396) (lf 129755928952906) (lf 121506840682637)) (node (lf 9224227824150620029082) (lf 6715398552731947221016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 1135020364117508174) (lf 121510733373595) (lf 121510733373595)) (node (lf 9335178535360133824700) (lf 6567788562548890320904) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 22541666230281) (lf 3424553) (lf 8707628891700623392780) (lf 22541666230281)) (node (lf 56628540137479) (lf 1008906383028650038) (lf 56628540137479) (lf 56628540137479)) (node (lf 5436383241) (lf 8265096193911231774748) (lf 5436383241) (lf 5436383241)) (node (lf 7852630117) (lf 747678908379611156) (lf 7852630117) (lf 7852630117))) (node (node (lf 1204243) (lf 3473755) (lf 7231952420594004721684) (lf 1204243)) (node (lf 11142112669538808283150) (lf 1008926176385433690) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843434513) (lf 864791188308672556) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927727) (lf 13959299135) (lf 7449927727) (lf 7449927727))) (node (node (lf 101715094462601) (lf 100066497314832) (lf 107763548586026) (lf 101715094462601)) (node (lf 135802102669479) (lf 113257751363600) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364884) (lf 8265123229802647207990) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131065) (lf 1062963868517261392) (lf 8121131065) (lf 8121131065))) (node (node (lf 778267) (lf 1008895937198424092) (lf 9002893911361545863218) (lf 778267)) (node (lf 11658900734477227884572) (lf 9297996766251510611992) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 6510321749) (lf 981902374564741206) (lf 6510321749) (lf 6510321749)) (node (lf 2056439) (lf 115457848393736) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1597575) (lf 17249050849) (lf 7453367386077380771848) (lf 1597575)) (node (lf 2214830105) (lf 1134999476013858856) (lf 8707773031077955321912) (lf 2214830105)) (node (lf 1564847) (lf 9298140881439586730008) (lf 1564847) (lf 1564847)) (node (lf 1135030266232520916) (lf 738665112055087112) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 11476770955) (lf 3359031) (lf 8707691942095406694412) (lf 11476770955)) (node (lf 1333096278779002888) (lf 107214866939962) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 5033730061) (lf 1134999473395957800) (lf 5033730061) (lf 5033730061)) (node (lf 1892551) (lf 1062954525352886292) (lf 1892551) (lf 1892551))) (node (node (lf 10182728842672787832836) (lf 3375473) (lf 8117333094534983532580) (lf 10182728842672787832836)) (node (lf 16308953267) (lf 954846689523597328) (lf 16308953267) (lf 16308953267)) (node (lf 102158438002440724053245970) (lf 1008922871206674476) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952557) (lf 882810542673657912) (lf 17248952557) (lf 17248952557))) (node (node (lf 12550643867) (lf 138551552344080) (lf 103366441533496) (lf 12550643867)) (node (lf 66524279021593) (lf 6198808653873847435288) (lf 66524279021593) (lf 66524279021593)) (node (lf 794711) (lf 8043708263219759530048) (lf 794711) (lf 794711)) (node (lf 68727329366077) (lf 8117197971152999383048) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630683653) (lf 3440913) (lf 9003074032256896827400) (lf 4630683653)) (node (lf 1335331) (lf 131954482479148) (lf 8707773037675025088580) (lf 1335331)) (node (lf 680003) (lf 837755296490553372) (lf 680003) (lf 680003)) (node (lf 141302345474257) (lf 1062924286098661384) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 85771370446980) (lf 3440961) (lf 7748542315054057996300) (lf 85771370446980)) (node (lf 58827831877675) (lf 107215269593152) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124504285802479628) (lf 9298023796645367906344) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7315742763) (lf 1062954526426628132) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295441557) (lf 3219847) (lf 7231970443788607258660) (lf 14295441557)) (node (lf 16443220153) (lf 1134999473395925008) (lf 16443220153) (lf 16443220153)) (node (lf 7852433491) (lf 138546787581996) (lf 7852433491) (lf 7852433491)) (node (lf 16846315731) (lf 891820484734795844) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736280084) (lf 963859940656201752) (lf 114362363281476) (lf 85837127663781805736280084)) (node (lf 32439015923739) (lf 8855193843688383250456) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900407449786155032) (lf 8043735292514105196622) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 141304224719069) (lf 90169080578056) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 79187223900077411688054791) (lf 3440927) (lf 7674584201973245181964) (lf 79187223900077411688054791)) (node (lf 11342749829) (lf 1008913530592428078) (lf 8707854109065387671632) (lf 11342749829)) (node (lf 98531217821735768159698950) (lf 7084387479601361141788) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876131) (lf 891789698409218060) (lf 1876131) (lf 1876131))) (node (node (lf 11745222791) (lf 3408207) (lf 108861583835156) (lf 11745222791)) (node (lf 59927477723179) (lf 1080980471888609364) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125297806) (lf 1008898683561574440) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389500973) (lf 945860936517435434) (lf 8389500973) (lf 8389500973))) (node (node (lf 12282159251) (lf 105564055560256) (lf 97867675353126) (lf 12282159251)) (node (lf 31339772796951) (lf 864793387331960848) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510330785989) (lf 7822257256844736544822) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 990900776048754758) (lf 2023543) (lf 2023543))) (node (node (lf 121508719730829) (lf 819744752848519196) (lf 134154378182736) (lf 121508719730829)) (node (lf 35738222026797) (lf 9297942723055982067736) (lf 35738222026797) (lf 35738222026797)) (node (lf 8191345281055680184474) (lf 9298122900026426048596) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 6936741458422261956616) (lf 1056863) (lf 1056863)))) (node (node (node (lf 79790579942186610048679940) (lf 3244331) (lf 103363488743436) (lf 79790579942186610048679940)) (node (lf 96218610196615) (lf 100066497855542) (lf 96218610196615) (lf 96218610196615)) (node (lf 6107553867) (lf 8265105201110486532124) (lf 6107553867) (lf 6107553867)) (node (lf 7852564517) (lf 9932890132) (lf 7852564517) (lf 7852564517))) (node (node (lf 5570207763) (lf 3293533) (lf 7748515297854340235284) (lf 5570207763)) (node (lf 131403384971431) (lf 1135026963804553306) (lf 131403384971431) (lf 131403384971431)) (node (lf 7584096337) (lf 100063611633708) (lf 7584096337) (lf 7584096337)) (node (lf 16175194319) (lf 14765514844) (lf 16175194319) (lf 16175194319))) (node (node (lf 6789122479188201341064) (lf 107215269134352) (lf 120957688315946) (lf 6789122479188201341064)) (node (lf 135801968320663) (lf 1008922871206674448) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839151175) (lf 7822284280641524072506) (lf 5839151175) (lf 5839151175)) (node (lf 8389615675) (lf 1098993770618060882) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614215221262) (lf 89620667629596) (lf 9002902918560800620594) (lf 86441664369572614215221262)) (node (lf 12685107357) (lf 8265006119719660945432) (lf 12685107357) (lf 12685107357)) (node (lf 6510321693) (lf 1080981566367072342) (lf 6510321693) (lf 6510321693)) (node (lf 2023615) (lf 6936777487219280986120) (lf 2023615) (lf 2023615)))))) (node (node (node (node (node (lf 155655) (lf 8658067577) (lf 8117396129536604045320) (lf 155655)) (node (lf 1826977) (lf 783718705078321192) (lf 7748569357542543196210) (lf 1826977)) (node (lf 139101174472861) (lf 7896161310237346398232) (lf 139101174472861) (lf 139101174472861)) (node (lf 105181121531399715726983196) (lf 9298167939321234718810) (lf 105181121531399715726983196) (lf 105181121531399715726983196))) (node (node (lf 92368171745412) (lf 3457325) (lf 115458116829196) (lf 92368171745412)) (node (lf 8486322024707362447522) (lf 878307492936286266) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053962173398212802) (lf 9298140883638609985564) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1876133) (lf 882786897200971796) (lf 1876133) (lf 1876133))) (node (node (lf 10403094675) (lf 3473761) (lf 8117513229723985657876) (lf 10403094675)) (node (lf 1071961176664260750) (lf 123158389522528) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192721) (lf 1135009369000722476) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911023) (lf 16375513183) (lf 16040911023) (lf 16040911023))) (node (node (lf 828750302635262088) (lf 117658683621392) (lf 8707709972986590625834) (lf 828750302635262088)) (node (lf 9076653868811560468630) (lf 1080981565829988368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 954865383637680186) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980598971) (lf 6051162634893771505672) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597587) (lf 3162371) (lf 9002893888271801679880) (lf 1597587)) (node (lf 4362346521) (lf 107215269134380) (lf 8117450201319434911804) (lf 4362346521)) (node (lf 11806492703664705601568) (lf 1134990677303558168) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1826911) (lf 860290892048072712) (lf 1826911) (lf 1826911))) (node (node (lf 13624369291) (lf 3277113) (lf 7305793435686459179020) (lf 13624369291)) (node (lf 12416524455) (lf 954870336271843392) (lf 12416524455) (lf 12416524455)) (node (lf 7315529797) (lf 7084369471799921393704) (lf 7315529797) (lf 7315529797)) (node (lf 16577781927) (lf 860288694903832612) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321931657363) (lf 3539313) (lf 108862657576996) (lf 86321931657363)) (node (lf 12416606373) (lf 1134990677302771728) (lf 12416606373) (lf 12416606373)) (node (lf 133605361361107) (lf 1008923970718318636) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679251) (lf 945857083193573432) (lf 7852679251) (lf 7852679251))) (node (node (lf 14698111115) (lf 107212584615960) (lf 134152767569976) (lf 14698111115)) (node (lf 12416639129) (lf 7822122132363240767512) (lf 12416639129) (lf 12416639129)) (node (lf 8120885273) (lf 9298113881832055013440) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658288700) (lf 81372987424776) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 6936642381429482881036) (lf 13221568645)) (node (lf 1351843) (lf 819750800632234030) (lf 9002956971651933814852) (lf 1351843)) (node (lf 1613893) (lf 981870486713892892) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 860277698176778252) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10470137988) (lf 3162439) (lf 8707854071681992327180) (lf 10470137988)) (node (lf 129205167055019) (lf 981897979403911246) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929465358) (lf 8855392010868080934952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 12819185706) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822122132367603810436) (lf 3539325) (lf 7748515306650433257508) (lf 7822122132367603810436)) (node (lf 16443220133) (lf 123151745122320) (lf 16443220133) (lf 16443220133)) (node (lf 64327135158293) (lf 9298023799943902789678) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 945863686705791044) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121506572230805) (lf 1080953530968047640) (lf 114362497499206) (lf 121506572230805)) (node (lf 103916399648939) (lf 864774695634173976) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961290) (lf 8855401038958056620110) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104664527037) (lf 7305649318299359805448) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 93467883945996) (lf 11208351879)) (node (lf 56628003282983) (lf 1135014320159031342) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035941177349128326) (lf 7822284264148849655836) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990891) (lf 990896930777956364) (lf 1990891) (lf 1990891))) (node (node (lf 44531361882121) (lf 3227987) (lf 134150351650836) (lf 44531361882121)) (node (lf 59927477723149) (lf 1008923977362178134) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510223439) (lf 864786790262095916) (lf 6510223439) (lf 6510223439)) (node (lf 1135039063399416036) (lf 12819333180) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1253401) (lf 89620666875920) (lf 114360350015526) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 1008911876090232848) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319253) (lf 864791192066850870) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 990902975072010314) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414155484147122316) (lf 878307490923020316) (lf 134155183489116) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 8264961083723387158552) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321755) (lf 1008922872817385556) (lf 6510321755) (lf 6510321755)) (node (lf 974943) (lf 97865662087176) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1138821) (lf 8658034801) (lf 7453331357280361742344) (lf 1138821)) (node (lf 1826971) (lf 864783498371137576) (lf 7453331383668640809016) (lf 1826971)) (node (lf 532543) (lf 954846691940007960) (lf 532543) (lf 532543)) (node (lf 139103053766869) (lf 1135039055815180400) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 2885787659) (lf 3506479) (lf 6936777489418304241676) (lf 2885787659)) (node (lf 1384489) (lf 963877535123947578) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 837761893560320040) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443547845) (lf 909808494965243924) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161207443) (lf 3162467) (lf 91270471270436) (lf 14161207443)) (node (lf 32439284424723) (lf 131954482544752) (lf 32439284424723) (lf 32439284424723)) (node (lf 131956429430990) (lf 105561169854508) (lf 131956429430990) (lf 131956429430990)) (node (lf 1657395039200723052) (lf 909832140035276850) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 6107144219) (lf 123156241842192) (lf 101167015591986) (lf 6107144219)) (node (lf 66524816023607) (lf 1080983764853276688) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951382) (lf 9298122885732774887482) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 6789032397843495747592) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 3293443) (lf 8707754990291166740488) (lf 1409359877)) (node (lf 6510092321) (lf 116561319460908) (lf 7453376426261984362564) (lf 6510092321)) (node (lf 9445602264933595545760) (lf 8043537106642709839900) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 778319) (lf 1004411577682149384) (lf 778319) (lf 778319))) (node (node (lf 24740957888523) (lf 3473723) (lf 8117450174931155845132) (lf 24740957888523)) (node (lf 12416524425) (lf 981891934036115520) (lf 12416524425) (lf 12416524425)) (node (lf 7315529741) (lf 8264979106917989695528) (lf 7315529741) (lf 7315529741)) (node (lf 16108011748) (lf 891802892548751396) (lf 16108011748) (lf 16108011748))) (node (node (lf 117108525670547) (lf 3342709) (lf 120957285662756) (lf 117108525670547)) (node (lf 12685041813) (lf 963856087935844368) (lf 12685041813) (lf 12685041813)) (node (lf 8043744303020015894674) (lf 1080983764853276716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7718199347) (lf 882808887433527356) (lf 7718199347) (lf 7718199347))) (node (node (lf 33537319477269) (lf 878301993096364056) (lf 114361826410556) (lf 33537319477269)) (node (lf 12953526441) (lf 756688303235072024) (lf 12953526441) (lf 12953526441)) (node (lf 991317) (lf 9298122889031309770816) (lf 991317) (lf 991317)) (node (lf 139105067245805) (lf 7305577260705321746440) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11074183301) (lf 3375389) (lf 6125057699778824273932) (lf 11074183301)) (node (lf 1351717) (lf 927837191689322542) (lf 8707773038774536716358) (lf 1351717)) (node (lf 116561454579844) (lf 1134992876326191132) (lf 116561454579844) (lf 116561454579844)) (node (lf 827459) (lf 9396019212) (lf 827459) (lf 827459))) (node (node (lf 3154239499) (lf 3244363) (lf 91269397528596) (lf 3154239499)) (node (lf 1053937981793255562) (lf 1080977173353726030) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912858300559) (lf 963862687287787560) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 828755796300333098) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691175955) (lf 3473791) (lf 8707854084876131860516) (lf 3691175955)) (node (lf 1098981675520901284) (lf 954858784151683088) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 7852433477) (lf 8265096203806836424750) (lf 7852433477) (lf 7852433477)) (node (lf 13724936103172250566740) (lf 1062957271447494724) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88521223348365) (lf 1134996726496591896) (lf 134153707094086) (lf 88521223348365)) (node (lf 138001260044443) (lf 1080947480969183256) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439179) (lf 981897976518230094) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131196) (lf 8707601867903835865096) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 7453250294686092181516) (lf 13356032135)) (node (lf 30239724199943) (lf 927848737836482614) (lf 30239724199943) (lf 30239724199943)) (node (lf 663623) (lf 8043708243428550230044) (lf 663623) (lf 663623)) (node (lf 1990819) (lf 1098983321835044876) (lf 1990819) (lf 1990819))) (node (node (lf 10035389081661512728588) (lf 3293529) (lf 7674647256766074994708) (lf 10035389081661512728588)) (node (lf 1433647) (lf 117660831383638) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 1080959575597105196) (lf 5436465169) (lf 5436465169)) (node (lf 138554573168868) (lf 13288333382) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 3825410069) (lf 13086588944) (lf 97867943788586) (lf 3825410069)) (node (lf 101717107957911) (lf 963883575726948368) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 954863184614424630) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 945870283775557712) (lf 16577781943) (lf 16577781943))) (node (node (lf 778273) (lf 963877533110681628) (lf 8117414167024857743410) (lf 778273)) (node (lf 68723570745373) (lf 7084387477402337886232) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389369947) (lf 1135023662652391508) (lf 8389369947) (lf 8389369947)) (node (lf 2105591) (lf 108860778528776) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1138823) (lf 8657969217) (lf 8707709954294892953608) (lf 1138823)) (node (lf 1826959) (lf 1008898686447255592) (lf 8117450199120411656248) (lf 1826959)) (node (lf 1581247) (lf 9298122867041077215256) (lf 1581247) (lf 1581247)) (node (lf 123709890928797) (lf 666607515869544456) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 5033517067) (lf 3277107) (lf 7231952416195958210572) (lf 5033517067)) (node (lf 31338833158153) (lf 1008913531397734458) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436432397) (lf 1008898681950535720) (lf 5436432397) (lf 5436432397)) (node (lf 6912794663) (lf 945837291984273428) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 6789167521225479897124) (lf 7748434236364146507923)) (node (lf 11289920815357025861650) (lf 83565836697616) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 50033618231379) (lf 1008919572671741996) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200706640) (lf 1062954527366152242) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 85232590957988797898440714) (lf 10939727888) (lf 115460666966066) (lf 85232590957988797898440714)) (node (lf 35737953443865) (lf 123153356161040) (lf 35737953443865) (lf 35737953443865)) (node (lf 712789) (lf 9298167921729048674362) (lf 712789) (lf 712789)) (node (lf 68727732019261) (lf 7453115184498247565320) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 8707809033486695284744) (lf 2483134469)) (node (lf 12953329817) (lf 123156241842220) (lf 7674755369545411149892) (lf 12953329817)) (node (lf 565315) (lf 9297915703657241051164) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 945830694914506760) (lf 1827023) (lf 1827023))) (node (node (lf 3020038157) (lf 3350935) (lf 7748524300655548481548) (lf 3020038157)) (node (lf 25841543503883) (lf 1080969474624847936) (lf 25841543503883) (lf 25841543503883)) (node (lf 7315628045) (lf 8265006128515753967656) (lf 7315628045) (lf 7315628045)) (node (lf 16107995304) (lf 945860936114782244) (lf 16107995304) (lf 16107995304))) (node (node (lf 117108525703317) (lf 3449251) (lf 7453286336677250744356) (lf 117108525703317)) (node (lf 16443138197) (lf 1008898681950502928) (lf 16443138197) (lf 16443138197)) (node (lf 1744981) (lf 1135030259721961516) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 945860937725395004) (lf 16443662515) (lf 16443662515))) (node (node (lf 51131384569869) (lf 878307490654584856) (lf 134153036005436) (lf 51131384569869)) (node (lf 864792845495894168) (lf 7895963151853741735960) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 794649) (lf 1080969471739166784) (lf 794649) (lf 794649)) (node (lf 139105067180221) (lf 8707529810309797806088) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 6936714439023520940044) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 981880387217866798) (lf 8707800062571324244042) (lf 88255274378863047984037892)) (node (lf 5839118407) (lf 7084369465202851627036) (lf 5839118407) (lf 5839118407)) (node (lf 1925349) (lf 846753702135431180) (lf 1925349) (lf 1925349))) (node (node (lf 5301985295) (lf 3457357) (lf 101165002326036) (lf 5301985295)) (node (lf 24741897609229) (lf 963886881576763476) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813078204559) (lf 981877085797302312) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389533805) (lf 909832139498405930) (lf 8389533805) (lf 8389533805))) (node (node (lf 10268893319) (lf 89620667195420) (lf 6789167522324991524902) (lf 10268893319)) (node (lf 1098981675520786580) (lf 954863182198259728) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 51132995510293) (lf 9298122879135705120814) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 1004417079401119814) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719763613) (lf 89620667007004) (lf 115462680232016) (lf 121508719763613)) (node (lf 9224227824150619963546) (lf 7084333434206809341976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 8265105231896812109908) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872510601273245884) (lf 93467615510536) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1677860873) (lf 3457321) (lf 9002776796880513089548) (lf 1677860873)) (node (lf 88858040197222780681601030) (lf 1008913531129298998) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565257) (lf 8855392004271011168284) (lf 565257) (lf 565257)) (node (lf 7315693637) (lf 860280997248581652) (lf 7315693637) (lf 7315693637))) (node (node (lf 1543675923) (lf 3490139) (lf 9002839851673342902292) (lf 1543675923)) (node (lf 11142328850567594852366) (lf 1080983768276009050) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 794705) (lf 954863182198259756) (lf 794705) (lf 794705)) (node (lf 7449731119) (lf 13960208464) (lf 7449731119) (lf 7449731119))) (node (node (lf 88520954912905) (lf 107214597963792) (lf 108863060230186) (lf 88520954912905)) (node (lf 135802102669463) (lf 1135020364117164048) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098995421161226388) (lf 1008906380142968886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259515448) (lf 990907373118521426) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 188431) (lf 1008913529384468508) (lf 7453376416366379712562) (lf 188431)) (node (lf 12953559227) (lf 7822284261949826400280) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057749) (lf 8855446079352376918102) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 120955406614536) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1204363) (lf 17249050817) (lf 7674728314962298044424) (lf 1204363)) (node (lf 2214830097) (lf 95668450738220) (lf 9002920936257845018680) (lf 2214830097)) (node (lf 1581121) (lf 8855446045267516456984) (lf 1581121) (lf 1581121)) (node (lf 1008927827197329564) (lf 860280996443275272) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 13624254603) (lf 3424567) (lf 7231970430594467725324) (lf 13624254603)) (node (lf 101716168335525) (lf 1135009371618508858) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315628107) (lf 7822203205952626606120) (lf 7315628107) (lf 7315628107)) (node (lf 1892519) (lf 1062930883168428052) (lf 1892519) (lf 1892519))) (node (node (lf 10182981046451145187346) (lf 3408241) (lf 97867541135396) (lf 10182981046451145187346)) (node (lf 12550824083) (lf 981868287690473488) (lf 12550824083) (lf 12550824083)) (node (lf 102158438020455122562727954) (lf 1080980466318344236) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175177937) (lf 891817741928415288) (lf 16175177937) (lf 16175177937))) (node (node (lf 14698127515) (lf 734172511369134104) (lf 107764488110136) (lf 14698127515)) (node (lf 11511308765289750265880) (lf 702645107706527768) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120967255) (lf 7896161332227578953792) (lf 8120967255) (lf 8120967255)) (node (lf 68727329235005) (lf 8707493781512778776584) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630814725) (lf 3457297) (lf 6051198665889813790732) (lf 4630814725)) (node (lf 303139) (lf 10939727916) (lf 8117504248913009967172) (lf 303139)) (node (lf 1614019) (lf 864776894657429532) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 1098983321566609416) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 85771370446980) (lf 3473729) (lf 8117477196528920117260) (lf 85771370446980)) (node (lf 90068884532267570048622626) (lf 1135012670153392192) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12249124504285802430476) (lf 8265069178910537269288) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7181262891) (lf 765703202493775910) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537312389) (lf 3375485) (lf 7453331372673524531236) (lf 10537312389)) (node (lf 12416491669) (lf 100059182366736) (lf 12416491669) (lf 12416491669)) (node (lf 5704933397) (lf 7822239238048180518958) (lf 5704933397) (lf 5704933397)) (node (lf 16846315699) (lf 1004411581708681284) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127663781805736280076) (lf 963877532842246168) (lf 115461874925636) (lf 85837127663781805736280076)) (node (lf 67623924949035) (lf 756688308335345688) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 8265096221399022469198) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 6567779555349635563528) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 8117306059743079727116) (lf 9597689991)) (node (lf 15369314469) (lf 1080959579020197934) (lf 9003002015344788996178) (lf 15369314469)) (node (lf 127008023109831) (lf 7822257242551085383708) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925351) (lf 909832137485139980) (lf 1925351) (lf 1925351))) (node (node (lf 13892706439) (lf 3457359) (lf 111060607123476) (lf 13892706439)) (node (lf 59926403964941) (lf 116561319755860) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 9298167911833444024360) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630956) (lf 990885382885965866) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14429642899) (lf 119857706909763) (lf 101166210285606) (lf 14429642899)) (node (lf 31339772698647) (lf 954865381221548048) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206611) (lf 7822284278442500816950) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147495) (lf 1062958370959122502) (lf 8121147495) (lf 8121147495))) (node (node (lf 6936696433977169445004) (lf 878301993364799516) (lf 120960372670546) (lf 6936696433977169445004)) (node (lf 35738222026781) (lf 6863008534118911098904) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675162) (lf 8855419056655101018196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 7231889363602151653384) (lf 1007735) (lf 1007735)))) (node (node (node (lf 92919001325703) (lf 3260715) (lf 107761535320076) (lf 92919001325703)) (node (lf 127005338443943) (lf 107214598504502) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233317385788735498) (lf 8855401011470265925660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6778560549) (lf 860285395295158292) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422773267) (lf 3342685) (lf 8117450179329202356244) (lf 3422773267)) (node (lf 131403384971407) (lf 1135026965952036954) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223377) (lf 864793387331960876) (lf 6510223377) (lf 6510223377)) (node (lf 16175194287) (lf 14764728412) (lf 16175194287) (lf 16175194287))) (node (node (lf 720660063086346376) (lf 113260637044752) (lf 129753781469226) (lf 720660063086346376)) (node (lf 7010591510958326464662) (lf 1080980466318344208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667591) (lf 8265006138411358617658) (lf 7986667591) (lf 7986667591)) (node (lf 8255135803) (lf 1062970465587028060) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319067) (lf 107212853674012) (lf 7674755359649806499890) (lf 1319067)) (node (lf 16980091067) (lf 8855301930079440338968) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057693) (lf 9298239994716249522262) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 7748434226463977652232) (lf 1958111) (lf 1958111)))))))
set_option maxRecDepth 524288 in
private def p32324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9343c3878106454e7e06e80d900514e7600a865b018d4e6e30a8646a733438c8d981b121114e5e29e85530a9e43f29cac7850c261f429c9c655018d4e46123869f262e0034145538f84420f7c0c681bca71b1a043594857844624340de85cb918a215a28bc1950efe145c2e5538b8f0e0f4a9c4c69f0d654e162d985ab0b32304a653c6fb0df219ca5d9c41b02b20dfa49ac93712692ec69c28ca717660e3c5d84ca787360e546535385873a0e4c1cc8be09f6b4e147da81b5036e3e127dacfb503623e729c3c69f0d614e167d58f910366405299ac69326694dc63f787f50f9932ae6559370a707111421f8576a70318d493f936b0eda16428f1d1c521ce15148f1537f847206029beccc9181e01d45c04bf398022fcc1ee8bd0a6f736b41ef8d8ca08f428c8238545213d4de622186d10ce54dde331801d05154dd63188239103a191a1eac41907a94dce0ff820902f9359e11c86469957359c1cb838d1955359e65d83911acd4dc65f58bbf071630029b7d367046208240f1536d821614ca9b5c06305154da635386a310050c561228314a6cf08c40be536598f2361c1ef8da4a6c70b9c8294531888a042c29853618f0e0f52970c81b25c14d7e2228530a6bb092434f8286918f105c11b8405085d22264638888a6b7032c17c43d788320f5a9acc4190f0e0f5a9abc6d101520b429aac6190a250c2620e8308a6a7105c119842aa6a3419c83e82dd21154d3e18287078e0e1c0c339534d8486023c161534b97562c940598bd0a08b05c40b69044886720942195349a6924d2c857849b218d4d2e9a4934b093242c29a5c49f2693430485f84b121514d1e25684a9092e48ea9a2d0d702da3fa29a1c15b0b1d4d06250849d24914cfe0ff820902fd4cf6121809705854cee0ff820903094ce607e803b0a8e4ac4474d2ab02412126480884884b319f411f88e911ca246c49d886b1252096499bc39d0e95212e45b884aa66b014c0635333896212cc7cf527f8d5249fa998c417104a08ec217532f904a08ec218532d8de6105406582f6a65725044a1891ea653101c40f8430884f202c207822f07d6109a993c6f30db21c4a992c80d08494c8e31488150a0e18ea96cc67500624b62990c6790d7a090c04792c105824c7e43d8864a63b1ca42a980fb02420c5498dc8931089192e412864aa29705b42a98120912724ec449464b8c6208ec3255149a29219f433c924ca293452433a914a830f449414991628307060c1008186a63304f42bc436988260da298bc687018d4ba620792e8a62b0db493f53138d0e4c4602580c6a61f027c244530d929622220ddc6290c7606ec985c90510a3250c428530982b60612983c715118e236a982c7830f0219ca130d12b22ce0a4c7f940c7848e0982061c0c3001e031a144c24905114c0e04f848aa4ff092493f5301a3b64be624d91d0a4af495c92092f9246d495e92b849d0936431292bd257096a42ea97fc41708654bf60f980eea5f7063c2e652f98946126c85544dd8c6e038426e52f7813e12327ccd01f206a12d47cc52f58d9a19ca979d2f3248212cc86252f3896212dc85552f1a186497425a923ea5df1a0436286e8a5db18a411792e90c764bae460890992162422974c22f08514b9e024810500514b963bf819507854b8e20c878f25c31be440152df8c62185c32352dd8c6610643c8880288a3014422841e9847610ca0f3c1e703fe07a296dc55b01f6048a41bc867127a20da96cc23f05c6096a96bc78710054b5640d87cca5a708fc12c52d18f960582967c79b0ab21d32960c23f006e4b02966c23f05aa096a965c23703014b261188180a58f02f40e281cf043124664988918a58b074c05e52c38f3a1d32960c2e504b54afe3b8816507054af6011800f08a14aee00b800f0132021495cc17702e6086295bc66d0cb2114a95ac71d0e32200a959c54701fa048a958c67d04b54abe3b881650b1d4ab609192ab90d6211e48d8846a55307f4479894310b54a9e0268450a54b1bf439152a38406080418487fb07094a8637f8308a53f1e142ef408b813a02f2044c08b001a022294ec6310c95041e2218106a5371a7c153837300d60a2a083c6d10152122a082c107020a086294cc43f0d16114226ec70909b94a5e21f84cb08a2195c2454307883a0c1a3ebc6370e1213823eac7d50fda1f5a948c63709b9231e4a5891c905320a44634005800a000c94848d79246235a947c43f251d21ee49d887aa52b127c8e0529382b60862416c82d11d14a461dd8729062d225e416889690e324f4438528f8d1e15bc229528d887e1a142284303883a0c0a945c43f08a1225644a887d926221f2944c0f3107f241c377c923107d1bae0af81630051058637786570dd505760b0815d00514a1e0ab8155005110c620b8430a50b1e140cf85dea507032c07852818d021c8a93fc06f051549f6454894b127d49ee2078426a4f302cc0745277a0ce0b948bf5275a0a644c416f9112a4e70b9484652718b5a16ac2ca8c14a4df080410481e4a43b066c0cf848ca42b49bc90e84b5242949be251849d2431095e11f8256a4db1fcc3f6819d07a92dce27b84fb09ca2dca935c06700d60862934c04d08a5441e29d8549220d499e9339269005a00c481f5269a4ce3e8c01b8f84a4cf00bc01a803b1f0d499617382dd20cd498e16e82e32225) (ReplayFast.packedGroup 6 0x172c4a3542785ca41c2a12c1950efe0f12a11c29301d150860df941fa77e03baa0ec203042205faa0dc159070950660318288a82f202c2fd86dd282b4ee431d52fda5fa06faa09c69f05115046345844ca81f4fc493d540d846a1864324540b846a4a72a04c4e30c95501e0cf85e0a80b1bc4263540380f203c2a00c6a908d14ffe0c785f327fb1dec2e653fb846204dc0f053d585ae0f1248ec77d25621bcc15a891d261a22a49ea82f6a7f3249438a53f783521e442f04717878a0acc18347118e2e1f6c38853f584424fce40b927aa7e3210446053ef8c6a148494253ed8c324f5a9f5c81924f54bae40c927b25d618ea9f4c0cd098d4f9e4908714a7cb47042549088a7c701049f0c09f01894f7e253907ea61706fc985863aa7bb1f6493d53db9186249a9ecc39708414f5e11a8646a7ab07cc1e253d3a6c6021a9e8c90912494f3e46d8838a79b1bfc18353cb8e120c1a9e4c6f705f14f1e34e86b2a3c74e5c8f153c59fda153c7fd53c38d0a11329e0c0f1264e1c529dfc6ef10a54ef648b882aa6574cac3d453bb842206129dcc7a9123624129dbc83f01e110ce20b8432a76b04ac0c0539b80ea02cc079538184664bfa9b1c05f00c2086242ec82f10b94d6e34086b0a69f08dc97f52898a0e4a24991534183fa244299cc0ef0e264c9e4218926a64b005c04153218ef624ea98ec0cd01e14bee7c58ff905be3f5a979c0d906054bc64908712a5db1bfc18252e185660f1296dc91b0f590c0620e8300a58f012496352cf84924e02966c41d269d4b16122931c8377088c0dd52bb81364aea8a5c02f22954ac64049326a54719d496752798cfa4b0a207c40f25d932ae97992f09763087c93c49538c624e6a28bc62b0a2d25462519340929f1e0c970494d85c64d8a4a5c41526b525265d88caa9287103c9924941847e4ce249ec2e5264124ee31592fa9263081495141e9904207a2495c03b2561248e33e92cc921701049624901807a4b6a47bc041010d0c4e122831284ab08fc12a4429881e10a217bc41505ed0afe12182be8587090c16142c184860b0223fc43b08fd231611592828c7718a431d436b88260daa13cc24104f109de120827685f3105417c42f5882a0bd21b3c41306cd096e11f825a862f091418b4425881e1092211c40f0845108620784208a3b10f428e445d8872117228cc43d0a31146e21e851a8b9318ac2e445cd8c561732263c62f098d171e31585c6909b231442648c3918a230a448c8c51121210e462884283fb242c0fe485592162152470c90b11c122de48588f69083242c420400b916e002a437c8b710dd226e45b889a905f240441748fd920223f2477c90111dd23ae48088ea9063248c41849219246248246fc92311bd2236491888c910f248c4434877924621da48dc943128123ce4a188f291ab250c46a48ab928622aa442c9431109243e4a5890e9067252c41948f1929623c246dc94b11b522a64a588a8913b252c44e41979236065a48bc91b125522d648d88b4914f246c45348cf9262233a452c93d1149218649d8860904f24ec41348e5927623923f5c94f0fd524564a987ea922725343f5491192a21faa487c9490fd5194e489865290c724443294861921e194a42fc9170ca5217648a865283fb21840fe485990be07f2426c86303f920d642e81fc906721640fe4197909a065a02ec83300b920c641a805c801720c4005482f905e002a415c82b0015209e413800aa74b01442b58452878310441e043c388220f0a1e2c4110789131631784c4899318bc264451f887a147a883c551220d4e4621f93a4a53f18cc94f538b85464e429bcc419271510ce11d84329acf18c46b3536b84924daa934c43f24d14d0e31a9342a6ef092c9bc536188324d829b6c44526d9231e1d888c6a62b1aa498a5323845a4c8a974c81925d14cf635f933ca61f110c98752f788864bda960c67925814b7e11a92dea5cb1044972530388864c0a95bc04d256d114621f8450a54f10fc95352a1883a4a82942c61325090c1620e83048617107418544e18c6e1382165c24b05950b3e12582ce859b092c16645db8c66176a227c43f089d114e21f8452889b10fc226448f8886123a244c4430911121e221848689b718dc26d44d98c6e136226fc63709bd0e0620d8380870b106c1c2438788360e1a296c4450a590f6620c83d887a710641e943d188320f42145c24905150a1e1248286851b092414642d184960b4229ac4450a6914be222852e850b09241424469888211a22c9c6350b25164631a85908b1f18d42c7437f88360dfa1c1c41b07050c8e126832285a7092c16944678882119a231c44108c5119622084648917110c245448d88861232299c4450a65162e31a858a8b1b18d42c6442d882e10b2217c417085d10ae20b842a8c8f18c432345e38c66178a2efc6330bbd177631985dc8bc318cc2f0521d88864872322c6310c89190e31886428c9318c432453118d1a4c429abc24b26ad19c63389376a65308cc99452af8c6a4aba95fc41b257d4ece026928ca537092494d528f80a24a3a9d8c0fb062a4c6c0914937856a444a42dc85b03f921d649b8874a703056c9c0817e913f24dc44f53af80ce08629d6c19d03bd4eae1198430a75308dc21853a7909224b29d2c68b08a54e8e37086e30ce54a7e0d3929e8603200c1808218a743)) (q (ReplayFast.packedGroup 6 0x570632f8017051956fe36292f6ab7b1a1422855bb8d161142a89d513010956e602481db27c156dea5581bcab6b132c08355b380a215ac22755b180a2113aad7c5cf25ed56b60328468ab571a3c22655a990da569e42495a0ab4b004400f80beab471f2c0ee840aab4305bc090559f83ba106420b87c9081549a6347926899ff0f9c67f559d82d62f5aacdc04d253156662b4844cab2f1cd43ad52698ad249a2acac74b2b27169c28e55918832106cac7c1150e820c8aac6c6c50dc9562e342956aab131dd43a5558792321b7a6dbc00100060b0c44a83169acb36dc1ca8d6497af106420e841717de2f5c15a8bc6ab0b106420e9576ab07014c3498452ab03014c9464cfd9a1e0e3467e557f85564c4aabec419083a518aabdc72901f64cdc18a889911262124494812107361d2a99bc38f071a55ea1c8c72901f60e4418a889911262124494933702410e461c883932af704849d3874aaaf30eec35e934caaef0274165557580760484ab9d2ab25a555c634e8468aadf1cbc081851caadb1d2c48b886aaad7011c94555698e6a4db2ab3c13d030155963798712aac71424a52556188221df4487555f902e50be115942eaabb092c1248304aab7208ca1d473b8e7e1cea3d4c77d0f51095601d8254aab302d410f81beaaaf08e40ad86472aab1fbc2c8554f8de6141438a554daa9e3174aa68d7f0c2a360c1f78cfeaaa708242f1548d81ae5232aa8c15b02fd553e30b8d7f2a9b16d46c0554b921222dc31d81eb0b9920de41b92d2aa9306a43c885de83174fc421440b18162062c0df5547831a55163be83c2a99b08eca6655438ede0e1aaa0c80b0bd218eaa9fc5e708fa139c92a54a9845a13cca5447678ece054c1b5546987de0ad4a34542987ce50a2a9ec69f051554ee0ae802906360e0a973c09d04964b9aa9cc6570d5d54de2dd8c18aa6b41ec1729120aa67169c2d98dd6aa6354c461085a3182554c62d285bb1bf154be69a85bb179954b62da85a9181d54ae2db85b5175554a69ab824b0bc602940d182d10cd200a2a92c5b72a49549e0b28592a82b1deca0a55258b6a167460a55238332077a91dd34912a248ec25a925aaa43044c0878218aa3f1b6c36b8d3caa3b17ec2fe85e7190d546e290858aaa33050c0ef55178bf617f42fa8c7aa64b003c9925515801a544e00b80c4aa230a9c359550f833a0ff40ef550d846a185c322550b88360ea40f45509901a1dec2f7945eaa0f10640ce8218aa0b06741eb5503826e05fa9f5c22f11724faaa80c70901c2137aa7fc2d71d4953f6891907d05ae45caa68c15329a153ee1ee94f9856a5092a7bc2b507ba1dfc0ca93eb078a22ac45d535988024d62443c22f27d5220e15a83dd05d6220c443930d117e0bdc3ed927aa9eb02cc82954f38efe530a35bc21f101202d4a5346b58d6a195435b52fd843e210442a92fca9e302d410f84ff027553be066821f09e604eea36883f01dd04ae095813b0051216642c80eea9db010405e54eb8a42163aa6ac70929a953a61088386a9cf209432354e58d9e0b42a71c77b0f5153860218084a9bf237c48354dd829a07f2a6dc1650b2150564059414a9b34e7c18454d7888a110c2ee54d581c20c22a61c2b5265a530c1e254d3833a078aa68c76706d1533e26e935727954ed69da8185030604ec94353b580fe020494393b50051238e42688e2a99b209432454cb8fda1fc4a64c5e104164a42a5fc3a925fe1fbc3f894bea98f172c0df54c590aa22c2a61c8ab111550a60c6877d285206fa9dcc6d90a0e202c99193b9120e1f8497854c18092022aa5fc27b061208441c253cb81c24f2aa5ec7f90fa5519611a9464a72301349c8548b8832522aa5dc04326c600a2a5cd363010552de023844ea96b0fa4a5754b38d4a11a20f2c19f0c1a0792975c22f25d54c0698091bca96323cc48254afa4f652b60df94ab90aa2302a54c0cd01dd529e36b9474a81b2074a0654a590424a729f6c81d27d923660c688d8a94706640cd8028a8cf056c2c848d987ce519a421c84311b1528603c8711264e03ca42cc6ef10b1237647988dca93f01e49e05359833a4d62a4ec7ef0fea1f4aa4dc80d07d6516aa4cd08920fe1264841549791b6131aa4ac2b522e5524e24e91c2a9231da4401548f88fa523637b84c6a9171e2c1ea873b8e76200aa44c233290f208c21854858dee0bdaa41c7f1061152060328084a8ff51fc25984a1237551fe8e0849d23a551f63c783d6a8f708c40c254798a42177c3fa858ea8ef1e1430587d2a8eb032c3799338a8e706341ef81bea8e30fb4406927aa873087ca3683e7287151be06580eea8db17fc405863aa8d71fdc1eb5469831a519e3be83c4a8cb208432454638d8e0b32949c63525255186406945fa4f61ea4a2ec91b1175516e11580b7285d516609981270051515e15a83c4a8ab2094a1d545380ee03c2a28c52126854ee640a93b92645513e026844ea857205ca15470386060c2438182d0a89b07cca17544b81960ad4077932d28934c3441c54478c16191aa22c77f08fa1732a21c15d0709510606b84c8a87f138c321543d8f22178aa1dc237076a4bfaa1cc18d0bfe088c4828851016a06faa1bc50725d550d60ac8382a7d31bc49f45433819650baa18c049017d50be93d93f101dd50b6379942ba7ea4f6c389485b90a2216aa14c7a90b97) (ReplayFast.packedGroup 6 0x9ac42e4725906622e20d7c1af0a9206bc2a88e992b3e153c75043f3844252ba0d7ce85035e3b8a1f8cf3b1c7d06be73d83f1035e3c121f8c0fb0cfe00fc21b8ec10482106420e872904e224ac96983f104d209ac1328d4105760af442e42718e5203ec436886b1092245c09085bb0e9506be0d78ec10832105c24d827107e20d6c19e8f2b0f8e102c0ee84991e510fc620c841b083a357469f82b519ed0c4e79d8e3884e3106420b8f170f8e102c0ee84991e2906be0d7867f007e3c3c74680fb04e23da416c825b10da212419e812302423c840d6816702d63cec71842718cfe00fc7608419082e1f1c205833d035a09c479041af835e065c780427182460a44ab941978f8e065a0d7c2d904e239fc189886511ca12c474c81dd0f92188c2df85cf1d2a040c0d743138cfe00fc12d427185b219fc01f82130fe608143fe833d04b6219443688e5109212c477e81dd0f92188c312846b0b7e173c94e858f04e23c34169c69d17a909c607d8121035e09be0b78f24835f1cbc28f40ff9dce3a9415b81af1cb23944721803f0cfe03ec15f825b10ca21b4435886910de224c42488b512320d341aa826f062e1c9407f8e6b0d12574c3ad8e670f2606d41fa40ff912621ec70880ff0936397a137c0fb011a1544091408d8776397c72480fb086e106c20e8417036a0f9c1ef8e67093639ac3e28d691a8e0c44760824108321074138826f10be209c35c808d05a50afe16a82e31c9255f473541af9d4a0adc1f88eea81ff22d41c480fb1d8210341dd86bd035e0c5c18982bf05861e643cb872b06c2099417982f1012a244475381fd043a03fa0d7c0fb1d8210341dd86bd057e0b0c18b83f307ea0c4c36f82f305e20254395872d102e06bc1b0934087e30fc47714e8185aa561476443f19d02154473d400980120c5a0cbc6890d8a1bb207fc3bb116a0fc4113880d0852230445c81fd121e03fc04a877b032d3a9e20c8417023a0fb465683b317dd3a8e12d82d51d093a0673d8e811d0b56147634e8181f619fc01f841905aa0eec12d886d109204842dd8d869ce3230c49c4e478d061d6a70fc8931165341e409842897af0fb46834bd58996118a327c651062911d63ac840a856f11d415b8ea48a8b564c09042b7856e0ccc2a295911d82090419683270c9e2f5478e8e811e4a394c78d84370ab61c9c07e95851ec23b3449486bd11ca218428e86950d2e15ec78f84a70936118c79184cb1e412f56327832d056e0ccc2a295911dd639ec77d8ee701fa156c01e8f612b4e24b2327c3351e090ade19a8f051dd63c042a28e4d2afa56449888333064e0adc73b8edd1d9a00f42ad80fd0c9e04840b582ad1c3d193e07e87270ab6211442488e5125a147c3a685bf0f2656fc0b08ed70e3e124476c42b79dca4c4421b8e7b1df600f42ad872701fa0ab473d8ec10482084c102841b083a05f4710805702d604845eb8845266e209c5e282b717a915162a2867b1dd5151623a95910832106c7428f050e6e0c8c19a833701ea3adc7388545007a19dc326864f1d82090420c841b0e6e0cac1918019066a391c75e8ea72ba23a8cad0884511ca147428f857b0b7e56fc7588097104e016cab88eac9d0b3aa419a8f5088eb564476084750cfe19f433c8e591e8e3d447a6832b06620cdcae88f1d1e5a3a14769829100764d9416a825510da2124737c53f2b4111d67758e6f1c9a11d473d4f37807e3cdc969447588ea15142ad95e71c6b007c00880c088eb00fcac884751e6e3d64969886d1092030c0d692b3024a3c940b3816b1c6a3de602080851edf005c0604f599e6e00fc1278ec104c6106420d936525a621b442481210246059c0d695a50646198432c95ed1e770104a894f379e763b0223ac32b1e0a564423a87271df511d601f95910836105c23a83b702ce0c9477d80fd0242211cac2886b1d8e248c7734475807e564414782af25a63e044358e35122e11d42368f6f1eb21a747be8f7924f20c9479b5589810a0ac2a40c2912b524b4a9b2c0f52bd14b0e3e586ec9f033db49694f7d8d02578a7b6c7270a8e03f4432886d10d6239442489170a3a04842d3874a9ec3151c39392c29cdf3bac1948ec1007e39bc497886f25a63cee1488ee49cdf0ca4aec8725066e564479d8e651cde394c2a195889e770ca419b95ef1e763c143ba8ee49e77564419b8f7d065e576433387250ff208343a58f3b1ec2177c7c092f709323db27b0c04903b64d9409e846b29023d829b2c419082e4d927bec54f0a763df2af7c3292bb2196433095eeabe31b5c99c55ef9d82098c12795ed85621acaae8c419083a1b1cae855eb85ca095aae3c2d91d8d36de1dd8db69cbf3924ae78e5e9d833b04ae38e2aabd303f4af3c4190836564419187371ef938ae7158eeaabcb1b14ae2c6810e3e1ba2715c41b083a4d7415495c508ee11ac71555e38e3e1aba67ac395073633d29c9c41b083a0a14006841b083a4e4c14355e18cbe1bb2ae0c4190836107416695c1059520d644f8834abbf197c37255dd8caa576e32f86e8abb3106420d95d782120c8aaeac38b1add574e34487c50eb5574604e82d2ab9f106420e95cd8da202a416955c78d0a571aae5c65f0915571e76095c72515572633e92d2963718bc06b81fc96332c641c78b1aab8f106c20e800d0d3e0a32ae2c41b083a570e354806f0519))) (q (q (ReplayFast.packedGroup 6 0x38e47d941018cfa0402057d3c31c7e01743938537008e014c028802b001a02bc7d18fb1047e19f4048826d10ca0402136c65f0d7210f44728861104e14742bd845b1c250406960825b1f6e0b5c3638fa4815f4f0c71f805d0cbe1c9c29b8685008e014c015843d015e09140808fc901221bd425088ed105a3f34425889b001635a409083151f8605bc7e0826d0cea3f3c3e58e39092e3f2a136c65f0d72194c13a95111f71040671f93c30e4e14dc015867d17aa38fc33e93c3015e0914393853710e2011c16b8ff9008e1b1c7eb40af8a6e011c029802b02020b04139867d18c209b443780af1256405c16b86c71fb909b6139867d00a6011c08082c10d721c9c29b843d11da24bc42f851d0e961164006865f0af611a4023902f0d8e3f8416b85a7128102be01582730cfa14dc029804702020b0435c8727087a212c43792b3024224ac96981b305ae02bc005826d0ca6245c416959484db0a3c32f8685008e0034136816f0ebe1fac363876520711fae7ec872b1fa11d966c78ff88ebf401c7ed8d8f201109ce02980470cbe1c9c29b802b1f7e1bd4476884b1ad209ca37ac537008e014c006887d0a390b0611f82431f9e1b1c7dd410180ba011c0298101047e128c7e441018cea1ae4393843d0582040443042c1805619d43cb8537008e014c422886502a23efc139cfc3064a04840b78fc082a30b9449541018056017432f87270a6e011c029800d087a239428e857b08d20404413845b1f8e169423a410181221164814405d8d721c9c29b804700a60144015800d087a1b1436887eb061a04047d18fcf1f7603f433a82df0486023c3cb88631f864d3416083251f82054402e886082a3014c02380511f4614dc01588452b41017621e88e5104e147c28e815101a609cc22d92e511560172080c7eb061a00ac02880470a6e1b4436286b90e4e10f411f867d0eca394407e810110ca21ac70d8e171f6e3e9443d8861122e0b9493c893d269a1d343a586f50efa201c3af891311560f0a3f5c04700a222043b2810301fa3ea23b2c5370cfa003401580470e4e1b143688e5110d6245c3a5874d100e08fc35c843d10ca2184472865f0a3e1474315857b0ef611a472987650afa3f823b2c765047e023c49e8827082a1bd40a880d304e6116c41887ea9ca73f94817808f08b6209a728d2c104b6390e16b8fe491030034015805100a6011c29b86d10d8a197c35c8727087a3e8c7e78fbb1f7e03f433a82df0486023c43182c105de21f428e88ed105a226c0058653062a09cc1ac828d1f7121f62bd857d1c85218e32f86b9087a220443e88eb105e218c28e857b08b6390a724c317112a1cb2721c4691f8d38fe0238ffa9c731c7c372865f1ef938c634e846698c30b846304e199c32048a712d2ad2581386628f88e51089384e2348fae9c230b8412d4daf878e0b426c7c7cb1a8d35a60d892b29abb1e142ed4871928221c44954d478d8e1bb2644c6c70dd131860d892ad04b52f56960847510e3219443588e5122e565242dc6d10919187630e819f0c491e6630e8625033e178a3cbcf61036224b442492b28e5b1af416f934c8e570db4145447591d24b02206c8ed109604821f8c2e502da2502189c7570f9d0afe05380a907ad0af63b8952684e3195c32a84cb08ce005c245426982060c5c134825a84d700ec1dd80fb058621fc43d889710ca0c5c326825a832f21c443340ff8b9e4db2049c71f0dc9023675282b701fe14dc775803f0cfe024c1aa81971ca2390c72a82bf01f6096c432886d10de224c4248123036a023473383170abe1cbc73241979dce00fc33f8ea310da21240cb834d04d611dc2358e191d120abc137c06511ed09ae29b80fb024604840d681b502ce09ac23b831284d7084c3fe855f0b1e106420b85bb0b4a4dea0cbc67f007e084c3fe84171cfe3c2c7408ea310da21ac42488b50eb2065c13581b507ce0f7c78a8db90abe163c2d18dae84d739fc29b87f3040a0834091812501fa059c789855f03c6191ca9585bb1911065e7858e7f0a6e10643f98205041a065c09183f501fa3c4c2af81e31e2a191c2fd8c60832f14dc10984190ffa105c0da8f150abe5534789858f07da03f46c780b18b4a048204ac17f055e0602049ceeb01fe3a9415b809306a619fc01f80950162567c74c826b0932065c74640b1807e09bc43688490832105c0588f0904e206b423a42718a6e05bc092426f8cfe3cda058c0fb007e14dc760886510da224c42481230242059c137835b01620c52137c1ad08ee3cec71240b18e5e1fcc102841b04de157c32385bb0b6e35da04ac5371d8239447218e5301f65202049ce4d1d4a3bac07f82b701260cf42bc8419082e568a049d5850cfe00fc21b8ec10482084c3fe833d012639fc73b8e9d1d420b6435e872904b6219443086950d2e3a24253849b1d223a3404f84cb091253ac2314093867a56141ed867f007e10dc29b8ec10482103415e80fb04e23b847098f8305b2096c432886d1092048c09081ad02ce087425883f100ae05a44138093012a216c05842719e02561433f803f04e2571c12d42bd8cfe00fc76082411d923c5c78c82d912563db478984b1094e126c78a8f111e1e173c98784cb08d63c32135ce9909623a7207fc0ff1dd509a64498864835f0af415d826881ff03fc75282b7035e3932134c24104d2) (ReplayFast.packedGroup 6 0x346c2d78d2aab4b16cc2d58bccab47148c9a14b518b462d42675c5a319d53a4605d8e90ab43067c0f04b2b84462caaacfc15b1e21565620087cea9cf1644a73858aab27028416748dd9f0223747c155878bc608242c952db8b6e561a2e5c77b031e1e9c2e581bc9287201c1f5822725b6250aac3c5bb1ab1250e1f5839b128555e627b84e51a2d485690a85b92a5d55ce3008449097d55a6309940683d30ebc0f4554d878e0b32aa3c84111614f3e9e780eaaa670c6495f552d82ca0e1aa95c4032911549e2fe80b521854d3e1d8934ea55b4ab4381485790ae18eaa89c1ff0bbd54462dd85b11bd535e61cd838d1af1540e1d28356a9cf057c29954df84120e1aa6dc14b1e3920de30585e080fb20dc03e54b58b5a16e469052dba5b622eaa57c5a51a5548562da8bcca133485484e909709364262815c46b2055526634b845ca91f16ec69c548582ca0e12a40c86f04ad51ce1d78432a8e300fc969546d80320212a2fc5bb162d5176ac38868907f20fc075544d84024a7299bd3372635511611083ed128523ce47988baa05f063ca6394e28387070c817846b2049070e23b8471246507060e081eb03850c4e3fb87f106253ff67fe863aa86f100c9d5543388ce0374181542d878e0d4aa0fcdeb1b460e3c6b6541580d60a2aa00c5a30b5e301a9f3c3f705a14f663048ea89c17027c0604c1f983e308c6f585ad1c154ebe0d483d8a74b01bc1444fc780d63f1a9cdd28927ae030a956c0d92559307e9cd8c1f0b5630329cdc5b90b6637929bdc5b72a594d963b1814b26814d365e6859f17954cde2dc85a71a4d4c6e5e88d350b4234aa8a1c1d901853f1e1b9828a9f8b450c7e2846b1f8d450e238847722854c3e04d81c901894bce11c929c9fb7003c7ed52f18b6a342a96bc5971a4132560378e30978b0e3c5e24c93992a324a959c02f1f89325622b8c94a55b0274181470b899a041c385528983ba030a942c13d06ad49e62dd8bd2a4e30ca40ef502980ca38c2804c19d07a9327636b8c9c9ffb4bc44834c8f992232741f08c8e9fc302740604fdb802e0212385c70b25e6122a7ecc04101813f3664c86dd19c532b665e83e519593f2e03284669f931ca407d83169f87029416742698e5e09a2712c0371c4911d601b84749f83087c9cd4c61806e31823cbc6750f2d3efe2f494148d6f140435b4fb3902e50b248ec3e512393ec611594329da74e147694e958bd63a527d7c0372bd509b601d92d2847f10641364151847e054258dc41516353e9616e95789f07035ca474f81832a51127bec22b28dd3db611694369ed308949ec4f6190464bfa7acc3e927e93d461f395469e9b0884a3841e5846a07927a3c22328d93cde11c930883d3105c0f4492b847e24aa76cc0451db13cb62b39568918f207c46346338c664a12795c3af08153ca60ce83d89c2f151c70b4f258b9e1232791c70305953c863b894da9e3f1a6434d88029e3b1d8c1b44f1b8c1a519278cc09d01320c1a264c63b29be132278bc01f0022075405f4f15833e177a789c2350c893c4611895029e1f082410081e09e1b0abc0444f0b90021fec31a81630b223c260348218972b13dc27d84f917293b8606684f309893b76194832503c53b6615693169daf3b041498e20937f4da41458157275d26f64de89bf0ce52bb657685a116093b4e9388c2124e2166c6fc4ecd8da202a4309848c9d931c043394ebd8fee4a4275bc223103252d2207c819081d3ac636c88090e253ab606684f50de21322754c23b29cd3a9e39b875a9d47029c2ea848c9d4302741684e9d8fe21fdc3e64e99846610ba38bc18904161c5a74ac18f044606fa748c22128e53a361c7838d18413a2611080b3019a507ca394e178076385a742c3ab03013a0639a85349cff37046f284f316fd0a8615080869cef18c431b850a9cdf0764a184e6b8812030a733c0410115399607e8e6e9cbf151c3a54e5980760482152c2a526d5395633386590dd9394e04e82ce9ca308b49444e3f8286030a71cc6c705a1238e47184c69c3716e4a994e178e4e23ac9594e13905a20aa6d7c1dd0f9d35a632a95e097df1a2c9d24bd588121f3a49ec7db0c75244e09088eba74e1d32440c383070a0c74140c2810ce521f606b948490e3205c378822b09ea212e425842890c72054283932327a21c52425d3e7117d20c6a2e87a68fd71b14243476580ca11923afc6050a0202d410f880907da5134a5746f58f2206a41eb465387da0f9c5f74545901a1deca2f445ba8fe5262160c06f280109ce1ff936084db206c96b40b181f61ca409080afa6360c5a02ec05d00a6011c7de405d9c7e4f0c057826d00ba19f4393853700562f5202ec273005602bc71f867d278614dc1368c6100ba1c9c3428047001e02c433e886d125a1d343c986ed1ca236bc80b40b18e4e14dc42488eb016109ce01580af1c7e19f49e1853704da01743938685008e0144007827305ca0b5c160874b125224b44728849016302c428e42c18cfa14dc63087270a2a15d413a886d113224b43a6879305821bb418b8e5107720b42160cffd2006363c7ec4275909223ac2a242738cfa14dc11f872710e109b602380511f4d040634f872a815f014402380fd1f4d017671f8727278614dc342804700a60144015805d015e03f47d18fb10cfa040443589170e9a1e4c2518fb7092e)) (q (ReplayFast.packedGroup 6 0x41748c590c505ae453288cd6950a9e1544873506d8ce6269c51c85a11461415e8369056a183430424b84a9247943068588491218141b617382dd05c6414282bd11920ae0b64836511985ca4462b56c68b2ad50a260318288ad5708242ef50bb893242eab54cd411a8a0f7c628504fa09e0b6c886566d895a12cc8de45578aae439c2aa90da8aaf15642ab91c4a0ab415489d518ba0ba462a654c38f19511a8e3518286a84f59b4b2851858aba560a88bc31926f13ff640a8ffca0ab445c16f9054a2373e2c23b907ea0bb417416c9426a0bb417416f911a992332445d7839b193544ee89d909d05ae4612b53d27505b249da88cc2df05ce44627e7c0fb08e93eee7e782df05ca3eeab52c57918415a8e64d8c3507d232eab36d3db2cd95a8665b8c3107d2325ab37d3f327b659ba89fc2e105aa418289ec2d51f11217689e849d227d016e02d885c86db0db41db569f852e3f4ab4ec35706db0db41aa569b8cfa47a2b4cc295221d0a263518288ad2f1ca43a65695a38a154c86d5693809215846bc56919ff23ef416c8fd6ad1f3f4c7de82911fd15a36b45847908e63fb2b45cff308ee46f2b44c5a30b5e2b5a8c3c69926b50c4e3fb87f10f9e0c4c3a98ca6999f0f7c8c34ccd999e168c2da8ccc97772eec2da96358b6e2efa5ddcbbb0b7633727e7cf8905b23e1a721cf9f1c863f3a17ec2fd2c694986930924d0a7a4912930c53b0a9e4982b15c7412c555a1e01d8facad0b19e49695683869a1f241a946778cee45228d0d19f234211b47f4567da2560b948425667acfa599ab40c495094e46eab3fd17505b244928bbd12705b245dab3ed26322fe0b54898567ba2e60b7c8da526585b649948bf5667a2e646d416c912299eb33d45e35187831a0fca8a0c24704ba00a262dc7590c3d2f1667a8bc517a12e865d08c5a915f22bc446887ca14b42948c382d722815936a90852e97430e6c5d05615856a21f2746c22f044e270a5f3ce8d2cce0e6c5f3537bac2a5932610d37b2c4e3082b3cc25f0dd1594640b8428ac2b59441cd9614acdf205c38953d1a7a21c42610d66f184159de55d85b9136959d634086e8ace7589c9bd8bfcac5358a42dd85b517f959c61cd838f135959be2d78c0a8e1f2484387566d902e1c3a879c16d21e558b66ed85a1181d4e162db8bd09c37386c9c2962d181522061d2960111010a061d2960102ca5214adf8280aba34de4ae89360acd704542bb56698b622b7a62dcc5b071a2eaab33ce8d1aed58a6b148c00ac9b59344e64c63acce0f841f68c62accf32341ef8d9a89a308e43f887fb09a157dead195f6a6931b24266848683e307c41e1530b8c1e1f32938c119030548ee116930a92a34d2491d8951096e12cc91e521fa4e2487a985c0b50bfa4c2ab32c47d2175598e3a98354a80f1834a03564f9026593a6f1c6050be2180c6f156618b72259241fc83f0c75597e7e582b0acbb4a1c0c2562b822a14caa4cc60b0f992d6e18c962b07a92d5602d9498964b01040424b19964a2c641cd839516a92c965b48b25071a2d6a264c80b0991596e30b9464acb307fc32444d1a8ce134494e563b8e3258eab2bc5770af2148431056278b76589ab2ac10b0ae1594e0098021017d561e3fb87fb2b0d2e865d2838f17415946b0a838f135d593e4038db4ac9b2af41c68a7ea4e3067493883d4ac971a243725649960a16dc4e554e7a9ce5492b23c813084935e6085814697ff12748804be997d20e3c5ff4d659af23592a00c5912a49305660a85a50b7616c46ed4c15a802303c2cb8c14ac8b3c84a9256438d0a57faa98c6a108c55496a929530abb31cdcaec5641ac7a58fc583563d8b6a58f2b1fc59d15dd58f62d18ae6ac771a04aff56398d92122a59ac09b01320862276cb3709da2cd2b1bc06908cd58d636582ce999f33742ce8cceac67029410c5631ac62168c2cb8da4ac6336b42d78d9eac5f08c409a83b326de078c040807f0332066c0148247049a0d32b16c59f180d58ae1048382a6071b2498156298b6e36caaecd5d90aed589e2db85b11bcd031602480c5003e051a9d7c24b049a2ab49d78a84ac4b05241c35623875e10b2b10c6cb0599587e00b80dd0e0558763058ea8ac37185475456198096022ab0bc3fd06424022b0ac9b7072a29b24bbc977072a2592b09c01b08cd58463e286ecac1b583469a85a91a4158362d7960cac1f092412382b0ab530e9cad4560d8b6a3472b05c403265d5826100858e9c3f387c1fa4fc39f860f52ae8c1a5059d148e291858eab4b07fc21854b5ab4a2f44a5a8d34ab4b5694ae88d1cac0f0eccaf35605826a060ab01c19d07fa0c641ea5601849209341c055fd8fee1fc4afe4bd58fee1fc45ea55ff8d321abaafec7cf0d821ba2764c7051d9157ee19083d4abf3312c1f68d3aabef33f43395109a21214ec88055f5802a008c06255f387fa0f52af7d5ef17a216c469055ef8b7616bc5e455ed833a09caaf5c3b31e6d57a6a568424abcf04f40c155e38a4657862c7858b02c6119a67ec4450882162a67accf519f9576612684450e8219caa5fc3a9297e09ec49855d3875e101421655d1ab4a52d45e449a7934a269c3394a41947e29043394a39946e28e433955c78b6a34e2a1ac3a7286956fe18e8382ab530c74a1a55a7ab4e34d42ce8d2aab4f16d42d18d26a5af569c2d192d6ab4f) (q (ReplayFast.packedGroup 6 0x119c7e58dd0a5eb3b2426c84df09020844b8d86729d7b11bc2398f3c96435d4c59084250a425cdc2268f529bc31bf4aff4b2196425d4a6e8c00d2516373623c84731c5131be10482111d7a178a590c42509c62dc459087fb0fee1354aa9858e964331bc0ad862909f62e5c2dd8b2098df138c5b884250b1e1fd426b929109c62dc4b9b858f084a120422086292eba5d1a5c7c5bb1385135e10584d70bc52dc62c6858b04221fec26f45438c5618a4702862d1be21fec9a19536884b5d945c1842509c64bd42c78201253a20843f882111b9910962a184e30c961fbc3fd864328164a742f2820304722dc4948842496e34bd427187ef253a08042c684410eda1da43fd97370c5637843628723171d1096317862b03ea07bc3ee8d9d18de2dc46028dcf1ba20e6c1f69559295610926f0d6e90ce5150e27192f52e6e390431596ef281a207494e820104722e0cb2c858f08821fec3b4876d171e11342a18c090b7637822a1c5432e924e8c3914b838c5618b427d8b82addf2074b7856598c5e18acb2c8201040608e42c887fb09be36f46e785b31809596694e87ef0fe220742c896ef2cb14bd6bb2976725ea1fc44108dcdae6e18bc31584e30d5e1a7426f84f91b994bd6bb2976709c65cdc315929d171e0814bb486fd2522137c27d86272e1e1114315862d13162e0c2c1845f25ea200abb4c62f0c5613ec5b84b8f89f613e45c7576789c6080c94e88212ecd5966317862b2cb236f2bb3c4f90c5613ec5c757658c525d8631584fb1719150e2a18f490ab63a5a2a1c5432ec15d8e10585e2aec3151c743575fae6e1132a1ec1a928795d7627d898e9b9318bc3168dc8906f207441b574396f214046ec56598c5e18acba148378c16596441b575b892a3d3abacc4a50a8612a4248855b1ece398474796171ec9561eac384d88f131e243c68672aeaf1bf4948575580a2114a6e4cdbb1b921d1c6e557538c5a18a427d8b84aea32e2c3a38b88ae9f13ec5bc574d89f2380aba5c86f1f5d5d260098025028d5d1e34d87690ce55d1640d8722ae87373c3a38dd0ae83152c7a5573f88a215d2b9ec5531d355cee3628672ae7318bc31580970d7e11fab9bc6851ea55cd600c8146a5b318347894f2fa5b23cbab93c0492e4d5cce0ed9430ae63156c001572f8ac24db207fc56101fd1466315862d0e4e1462b96c09f00513d4e2398eec9c8339042398f529c83562c23c8e408a3718ac31680fd0a355cae0858028ae532084321572783b24f822e8c5d10a6614bc3b494668dbf1e7433a86de824b035c09242a1808a018c1505725ac425734948436b8eba1fec1b582630611216e054885aae4708e4322572188121f52b8fc01300420302935d26b05195c763e58646a63f4c7c12d571b8eda1642b83d32f07ee5c1aa72c3c929c95c5637f92a12e135c24182570788661bfc1d797192e2a195434f97072e124a82b8cc65f0cae1acab8bc46b1fdd23660c688d9298a5562b8ad32f08661bfc1d183f72e260b44182830701ba0a2ab89c01701b25c4614592a0ae1f1cf439c8802ae1b1da4401873d0b255c2e2ae9410ae130364168406f9c621a74b1b806f25415c1eb818304a4fb49f41e257058e661cc44015703854e4e22b80c21f07de02cc0df56ff84565bf61f5927aa80708ac2779402adf704b409f939eadf308ac1ee927aadef37ec1f08d8aa793035c9e4554f8d021aba993c505102e2314993954e8e271bc427a8712addb08acb7656f58456033440b93c18de213d49e056f387661ad2b78c6150c855bbe10884deaddb062c07856eb89061382b74c02109195b9e2c296e580da11a2b71c56308a55b8633d89010e5223aab6fd1e70a924712b6ec6a510055b6e78f86aead975b2c35a56d9a67e0782a98c2c106121c24a98419b8266049c20e939f0432066ca2c56d7aaba00a49cf806306115b56009801b010d5b4e115966e9d0315e47408572911308ac93d42f98de60be4444880f0e29049637b948d024a0be2b68c15902f95b3e01d92d32d9b4aac08e540f8456503c07456cb85621a7c35756c98cc21abab09c6652c255b1e2cb8adead8b503c07956c38cc258da2abc5572382479c2ad90e2ad830d5c1a687370645577e32a95dead7f021c02f806509bd5af627a955ead7711a40349290ad73019404356b7843e0fbc059902ead6b1b342434e9988060ec474c41f1917a22e444f88a903e20da2b59c61b0fa95ac63fb87ed0e455abe43e948d024b2384447411f8d561ab49824003824a000c08f56938d02197c358564f84064a820dbc0fd01f647ca0d9c1b3036e436270bc67d1c2d1e5e01a8796a9ef08bca7b561783b65a4a33bc6d50ced574e408964e8a471da429148378f0a20daadfc81f2ba556a63b595bea9b70e54a6d49538472254aa20c6f728813ebe33c8faeab471dacad455698f16585aa53c7852ad1527e3b495a2a90b1dc4a4253a58d524e92471c62f11c509d607e8274a69b1414a4f52778a02529a8c3c7f70fe21a648c392770f9d4cde1a687c706a5461e38c9186a6374c6c99b934cad2b1d64a5a562da34a467c25a907aa4af495c860d0c1094e12bc24a90a8a4ef1d5c3595275ac5a379a576d27515da272a93ad2751386169c57252758b72167c4de50a5a0ae42928c5c0d70176220a8a6c4a5092646ea862d2752d4e49dc16b908aa0bb) (ReplayFast.packedGroup 6 0xe2c132915e836706cc82081b520f90906027931680b7090402d4b758c6a18dc2124b718cae4af25b7cd692719151e07e85470a3f1c9c28f41a38d16563208bc1a3022d0ed61da92ca9643067c11a860d03c524ce06588588f4f0ebc998462786624afa212c69d08c507d6313842509c63d4c0fa89330fce1a3c32281ff0f4e1cd42b1875a92673d4c212862703ea1824ad541f59ea610940fa85438ad256aa0fac62f03ea18ac27186270c963674b918c050a86373a3f3c81d0c16190a3d3c5df0fda190a0d3c1a72aa51906020972c8c4f07d45b9461d8146122a26bc15b09ab08c40bf42818f122ddc2f041f9a98e1e9a0fad73705022e5427184d50fde187467e81f916de0a040fa87f10fda109431486270a42135c9a18481171e19ca313c81b0eb5187614097528a870e6c320428183f2135440e88210fda109427182810c12532c322848103fe592c2ef8563180d0a063f384d483f307d426a87ef084a18ac271861d03f20e241408821104a24cc5c186271642150c6e6948512730aa435a493389aa0a043f3c81d03ea1094b9b875a850307e41c4862b0c5a18a46f882810fce35d422fd2bf2c564aba140c6290c56138c26a861d03f25cdc5798af50c5a37c41c487f10fde10941408c1902b6519c9a1845f08c23cb429295f70302060cb8c820301024a442428028850318a4315973715ea18b46f887ef07360e741ca8db119a635d441182810cbe1aba3f3c6290c5618740fc838f16f236c20fccb710c3a1354315862903f2381c40f86411b6107e630e87e71272230c499889d16e213543f6862b03de07e43148b791b622dd4b234b7989aa18ac31488232e991f9e21287430fce1f743bb4b7587b60fb41f08c851b2249b4b01830d1e3a35d25b8cb8309aa207441081f50fde109427197370eb62c8475e845f0d5d2c862b185691b92163a320c4250e861f9c0f787dd1bf9189e0ad82392e460604b9793428c3b187431586291c09187626a862b104213e470445438a860e6c1c78be48a872fec1ca8d6083eb13540fa88210a531964b6441f58c525d84212873509aa1fb43f7862d0c5207d42ef8f15041214a42a1858f1bae31f43018f770a7e14ec74d928f1e95150e26a84e30fda109439a81f50bbe07fc32245298eaa10920fac4250eaa135421287bd0fda1f8c0f787dd0c5a18a429481f50c4a150c6fd8dd70e86208c6fc8da92ad25bdc73889471186591c1cd838f1826568c6b844d789b2135c94845438c5a18a46fb8dfb1bae1cd432c86670c3a1b9436b85430bc507d629484d5084a1ef42f287350cb2199c3f881f50fba18b42718821104a1834372862709b219045908dab18fe2e1c1f680b507e52c86212862d0a021b5c2a18b788c8337fc5c5462789aa109432085290e6a19843f987f10fda189c27184d725221754b7282188a872c847bd928f0a7e3a7a294c4d5084a1cd432c86610fde4d0c6dd8c2089ab1094271852916ea2dec39a873109aa150c637858e8a87109439a86270a862cba26ac42516f61cd45ba862709c62cbc26a8b7096f75cdc2718b7516f64bd429486270c525d746ee4b8f971e2c1297ac44508861104ac34ddd9d922dbc97a87890ce6120494882151bba200a5bdc5292ec92dd6294975291d3080c7b0425584aa00ec07d88e88a5350fc2948b750c122e0a5bac62d16ea5d3c294c4fb287e18ac27185290c124a7411c8b910b762c7a294cb75084a18ac31384e3253a0804101820516f61a0c29456e987464cc2b2cc1a92bd31e441ea4e718c021e9a720c69d2b5937f62148e710eed37763fa858309ad371e32e866f0eb5301e6038f4b094e3dfa603c4a509563d3a5bbc4430d125cea5bac5372e6e11342248eec965f5c1439a87310426163a590cf4f0a7615247bd85cf1efd10962718e412e6e10945908dc7253a080c5ba8b2f180e37849484b2f96ea2c842718dc7253a08141018201084a190c3048b2f2e6e189c27d8529930a260c5b78b770ff63b24294858e96ef1e2440192910ed212043394b75964210942718dc70c8618243178b7509f62db25bace41084a2c842718dc70c86182c31784fb16ee1d1c5ba4dc79b8e377475e90291b993776271842516422cbc3f7975f0c1253ac6e4c2010c89371e2719737084a2cbc3f78cfd16de2c846ddc8210d5d2dbe330866508be4bd2597cb210c5a2cbc5b788211bfa14045c44b6f8c5e18b46dd84fb16dd36ee590842509c6190c304862d2e9e2c84271929d0472080c21286430c12182cb9b8e41089a374494887010dfa1b94bac975b1e812cbe59084252e6e3904317862d09c6372459787471b76190c94e860b0406372c60392909b7739045978b210c5a208440e96e8980f59646e84b2f89c62c84212862f0c5a2cbc6dd86090c8620846e3850116dd2cbe59084252e6e138c60386092dde190c78994cb1042563427d862d17162e1c59786d70c0a3dfa603c4251642138c3168c0710425d0a603c62d0c96367c0fa81ef0fba190ca05929d0bca182c5bc8c710472377405a8c0707da0e6caf44dc996421094720862d09c61fc4321860b0c12372437e97432dd31d1cba88dff8a0237fab2cc53708a601442a5973d0b9e154c29e8e96aaa7068c0144e2d8a965cf26e8c54f0a9614f47a585cf1e912c86b9b8b211d7a55ac23784791c592c8634e8b212e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x131c25e88d3816e289a263c8d311ae236c483893d098d5d7eba78639087e110ca9f972d8a16495aa9fc023002a0302a93c6392e9e2a8c285897d09d6008c00a84432a7e2abcb9689e7017e549abaec43f0882494c2369248accb0c641a752f992fa008c00a8443281a20dc4f380bf155e02d4b32471392fa5d3c5518ab909ea5d6c28692f908921c4c55388092dde2b02a02c60d2e594be621f91bc8e275d3c5518ab90de213d4066844325f21c4c49288e1280a11f424c849d155e4ce441b821f1b22279c306925ca5f3110c97c575b956a5d662da8abcaea7249442080ecae9f1c24ba75751950e1deca1e8aaeae9f110422180e109c15d36104820103c55d2622084452e87056c2c6573d8b5216bc583573b856a5c92b9bc6fd09b15cb60cf94d6ae5710fc2218950ae4b52a4a24887cadef16e456f56bd888211140a5814d2d795bc667e8ad68faf03843eb56e5846204d40f156c58b1a2b5ab5eca71057a2b5a0ccc199025a078ab4fd44f2b6207827fec4fd0dae3ff2a16d42d06ad541e1189506a5e34bc468755a184625682b25c39d0732300ab19d63319ba16bc66256338b6a16a466456238b6a16a46d256098b6e2e72afdc7bf0f6a200a9a7c823269d57deb878532abe320849eb55a3aac63f2aac3c319070d55a635287712b59559e1d58bb2aacb16d4678555387c21ea2a96c15b2acd45162da8d4ea0b754b482d8039228954b601b803f2151520e2fd85f519951b0636086c310051cd639a8354a3fb47f4218529784020844a418430a4cb076c7895209a9aa58e40838304a40f028405186d2a273036c89c419b8462066c0c0520584060602901d4d5020d442e2a8854f22154806312862123ff173c2bb51f58d8e47d28fec203061147ee18d92bea3f3100c9a94c0b8fde58225fbcc0b17ed09d629f827480130eec00482c2a3eb38e416680a1061144e62429290a26f088c2f5863aa26b558c284820325221b1495251158a025592387c70f0f4543be0ac9414975f0f6c9329350929b253489882e121152cce5d78b3300f62c5a5d7c07900ee2eba876c7712a5943ae8f4908d05be4602800c341066a4afa7d4c55f2aa52f9634880c68ba71b342e9848c8a3f132c64a451d8146133c244443d8ba65ad21f8c53d23e9090e25a9193048610f423883f0887b56f4ac58fa887e3090c25784a3096e0fc421e8271241256cc877443da1d656cc8fd43f1a40656cc876427184e2132c945800d001e572c23342438486003c9464243a78612bc25184b707e2197c5f282430aba480c90490010a3d090e1f8865f094614741219201087a47e4800d001252d10f62388be484872f941f886570cbe4f0c25184b704864a2c0068471087a119c26592030ad2481221ed1fb0ad247f2121cbe502da03f41f893c30a6e00d4251872708ea44e4ac09137226a1b4488a8243011e10f289cc6570cbe56049459137200300347ffc4cb08cd14765f293c30a6e12bc90380fd02da11d4ac09138887b10f402c857d001623b428e4be5a78612dc1f8865717ca15742b4956b1ffe01749454be5aad640021f8d3c3096e1a141f8956b17ca40042ae8ffe97cb0fc49e18be50aba12dc25184af23fe480424584cb08e247e25f2c4b7094612bc1f891ff2406122c265851e87e31a1425784a3096e0fc49019209091655ac26590010a3f11c48fd440d881a147a1f8d3c30ad203f43428537095e5604945805d07e244e40b6847487e34f0c2b495810d0a4a2c02e8471094655a41f8920517ca47f2ab4d13717ca44d28ffd20923fe3c9490355538e6a54e62e78532aa3f08ac1f480b32d894fc69f880ec906b052c41a94daa997087c05a9474a98f0f7c9fa54b1831a0f9c0df502f8be640ba230c6fd08c2137aa50c2cb01b65c92a48c1e324d2077a049c6810125506e31a9490a7a3198432c86b2a78f0fdcb1152f58e760c8a965c8092be1463e2bc8f250aed384633e8e109e5710cc79584309c3345c48c783bb2339308e6b28c2283db03f4630864d1c3103ce021972a81db03b40f680f2a57b08241ea5295901a063c2f983f2a4770334b5e4e718bce11f47384ebd8ed60c741c34e718c7652c42e647df89364a521e1c7df0785302e58e92bd181a2f2475e8ba72476302c36d85fd1ce148ee95e8c0d163a2f2491d8ebd174e02cc10f94730db652845da52bd98424af40f48bb4a57b2c7475e8ba7179202cc061828f163a022403c8f8aa477138c58e864b09fe302a884c82308593d4e3c595fa928b13fc91d470f8e1e2512176c0bb0dba0bb276ec3a308553af69948c1117923af45f883e5080608cc215952b075e303436c8dcd23693af620182330856100ca44819d08062f249948c110466303436c9437265e49b46058edd0bca2c74738c50727a24c8a704c2cb014258ca6ffc29105263fa26fed69f22bd37ee25684ab216137de362848c9bbb19ac32e86ec9b9f371c1a74b8f894e2e3a67acbc519e937363408dbb0dc93726a8f8d390dba383a6ddc65f0cae1ac26d5c6630cb61ac26cec6650cba1ac26c8c6690cb61b926bac65508d135c632f95389ad33c849d294849ac3107441086ff100531be3fb83d498331a149e34c13a946077a603c50928c92fee265902897cb132c2454bc5883e2f125c7c447195612a425290c6970744242a8853f24892dee1d3941a96f3) (ReplayFast.packedGroup 6 0x2414a1e885109922a1a075c1ad004610fc00a844306022ae407580bf24ad03ae00e8a4d09762a8c06b8605035a008c21f80150882110c22284e312fa02fc10f80b512a2104423e8aaf287a18245438aa70992112442990a70dde11c407544bb8882110c37e850909b10c0600e8a4d0d6e25f2103caa3087e11042218445089248bc22b8aab0b6216340ad89b68377182c319401d83760c04103801d100908ce05e90c4803b0d6400e866304665c1ca9589f709760a2c95085b7040626841d88f608977208c37f80230cd20ebc9e384bb1ec108ce1ac82330e565d3c378859313d6280c4fd88090e2e282c4ea4717875e10cc4fb85b913fd164e39585e5080608940b383592e9e00743318441088a4cbc9a993ab11ae0ebc3f787f105164a5c18485930192234c38b863b120e1bbc4318a130b3e286a431c22500ea03c2378c2330e561794ba788d9080628444dc89c90de24cbc43189c491b3268450189fb076208dc219842b13ee0f6c9dc89d88467231c46c93290466268246cc405103e007433184312b7e080cb8842338e561794ba78405103e10c4adf8232900b081c0dd83010e56179446c8805103e10144ce94bf2e9e0e8c4f18233085d2016220844513be0af4a5f83a313c6201457585a7161d2016ba78805158a169c5684805900a282c8fc89d4941708945054a3d8dde241c31d4805900a20249c08a0294170334378934c84670894119823b13d627544fb89fb019a01d438b8815276e18ea4f1c3a3004619a437f91091ec20fdc25dc2030975277e112974f13be29bc5418233080629fc4039353075e282c03a89e3290e29ea4f1c0cd278123660dd820713c623644ef89af1423100c1d8935293c74ca446389a091b306ec1d1820706021cac2f2974f11b226844f58a03046e3d844fd84f50de227644048eb1124a247c484891b264627dc99883db07ee28444f148d991b206ea515c3750515267699489de8ce31bb486242078376081c338496f88821114316862f13725d0c5624969888211142c646718e5619c405a974f14560334522821f0cda196c334866329de28e4b838a3d09ea1bc496546718e5606b40118015017a02cc32d8669087e110c841907f0dda126c84544bd88d63e52103c1bb060206b410395bf1b55085e9df8e94840f008c33482071ec2442410183fb05a24f32103d5bf103e008c3348443088a081c21883fb0f720b4410b97632799081e37f841d0406081c25e92a110060dd4338472b8e56264c412970712de50dc4b4496fa65e25bc202899c92df008c00a81ad017a25bc997865b0cd21e4c37383f7104a08ec01186691e560b449ce90c4944f0ce48624a118db21ea249ec1ff085d1cae395899891b308cc2018edc8e57167c4c497492cc10c060dd872b0601235e46b8b07102a2c3a46bc80f10222c0a469cb07138a169c573483f887e11140a185728e574ca432d80230cd2005406086ed2e550c060dd8023002a02fc180471789e6141c56747138fda10c2261cf91227a3e1a25ec0230cd21fdc3c384bb85a20c1a180d72b0986196c33484c70c661ba440f801d0cc612f410b83fb09764424a43872b2c9d085e013801d004619a4331971505a206ac14593cd0406085c10892ff06ea0c0225ec0230cd21e1c3db82d1097a521a319c443088a3572263c65b0cd21bb2261c43f0886254432d86692b7e1bb225ec203279912ee40f83fb2b4a4d820ddc1bb0dfe1c4a0ddd74f154625f4221844503762a1ca1e8aaf08fa54fc4698411887e110422190b308d642a20ddc1bb156a25f4ba78aa309d61c4c20884bb15824be4a9f843f08861c7c4a844bb882206ec55a897d2e9e2a8c3898023002a110c3be95f113ce02fc10f80b50c0a0f9c26490bf109e11f4454871729ae2aba208c1bb156a25f4ba78aa3087e1104221844509722b04208821f044a279c4db94050c2e2abc553847d089248bc22b9743155512e64be8023087e005422186190c1618544f380bf155e2a9c05a847d089242a2208c5e508225d3c55184eb019a18bc2208443088a1df425c89e7016a06341f388d909920acc4278853115223c441986ef1f0205240758aaf0e2e0c142f187f50b262aac0a98a6d04f601e450844b98bca1044ba78aa309d603343178441088a5014557847d1f02065447a88f9109a237c0a484c50b1a131a0ddc97d2e9e2a8c275866d0cb610fc2208443088a08b4a9385e5097a2abca1e8a87097206ec560880b0efa18ec4828851123612ec2618abd0992279c3088aa70eb61d1c3d1849b2469132605a94b08977549c2f2897d2e9e2a8c275822d03762b04405863b1206111422184bd155e50f454380cd0c5e1324ab084bb098f115c55544bb8eba33f20ddc445088612f4557943d150e549c2f2897d045a5d3c55184eb019a18cc3c2860f13ce178c55380b5031a07fc1048abd102220fc0dd80710232046c0bf89b6897312f455795270bca25f4116974f154613ac0668023002a110c22284c7097212ec49e880b11ad24f64be974f154613aca9385e5019a08b426384b9097618ec41f890311b611b477048d7958218cc30780bf154e14ec85e44b9ae9e2a8c4be80cd09d608b4a9385e5098e12f45578639087e110c05680b513ce184455384b90daa5cb225cc449097112f6a9385e512fa08b4ba78aa309d6033423e975f0daa)) (q (ReplayFast.packedGroup 6 0x8ee30a96408377104411d81bb13de284646c89ed8c2e590246cd68915dd06ee11d89d9037616542cc8b06837723640dd823b13b21bc44f68a1315be06ec11d89d90de227b446c8a13160e16844e68b15026e08c40ef8209033a06045088a9c9427169c2cf89c515b62c2c09b823103be08240ce8181152e28461d883e101d5236611d89d913da186cb9e88d893db27dc2cf89fe93b3276450893ed0b2e27b2508c5a313b21694336865b087e11144ff8adf0eb6273409a91e29417165c56c49fb8882110c22289fa93b3185c4ec49fba4b215f492749d98b4627fa11dc23b0b4627624efc3b12661276611d8411037658f44ec8af10c2a5a224ecc989113a0fbc519489d816a10fc22090a108d6427a11dc41115de277c0dd89d90476227407583e90b2e28ba44ed33115be0ec42cd89cc847727644ef81bb0c2a227400e80eb04762c545319487161e1adc4cc49d983761bc637889d9093a27ea501d2390afa48ba4fdc43f08821114912857d2445277e4ef8b0693cf15dc09e85a51389278e28094ca93bf1044b1f420793123db49758aeb09c6081a4ecc441088a42842be90a293ab56dc44449698b6e26f244ec3ed1629225627589928de311042218445245615f49164411837617942208443088a0af467e858d2e921d743f787f50ff6052410482010422178c27086f1106a0da4451889d117225a44e68afb15a227544ff821d031e2c6c531801d288a2c5444a8b0708fa139c20849d5888211142c68211088633f43fd84e115a208243fa85e315f65d244e6875d029220d41b488a3121226bc58386172cd126be2d682292dee186c58a84e72a8125a60dd8441088a5d242c68201041225a44d785b90b5626ec4db9519134126de0d680d6935f06ec4b48441088a5d242c68201041227142d98adb2a32035a4b4ccfd0eba110422282bd2e921fbc2c682010de2052441a8369114622dc10884430ff6138410487f50bc61794336865b112a25a44d7875b0c4616ec4dd89c113a226e47c0874708fa487c4d949af8c2e16ec4d048958c2a22524b4ccfd0fde1104222858d04024a74271875d057a5d243788149106a0da444e88b91146238445b821108861fec27082090fea178c2f28969138227444a389b892d3110422184e1088a178c10e899d12d226bca22932f01d526be56a8f8315fd267600e94452c8e0fa4522496994ce294452c894788fa4c8241ac441088a5d2415e89af0b7629fa378c3890de1104648488b70821035e46b8441088a1634108844319fa1fec27082090fea178c15e866d0cb619a433185b913ee29dc57a8acb043a063c20994db072a18ac41a889d01ae22e452e801d2c8e0fa451c48d7ae9227342da89c4912b5d2444a85b111a716bc4e64895ae92218e56f85bb137521661498fe6837b110c222938f037a2a3ca1e8ae2837b08840c781bc8ce3251c461944487e302d442c41bb83760cbc43141bb912a4e0c0dd835307120fc41ed865b004619a451788d313765af44b48a7111ae227445c899d003a03ac16784050ce12676113842092d3110422282bd15ae169c56f48d786d253443ae96f091a70e24220844507620e9c0758adf14e2204c3b18423117a227c1b494d102925b120ddd38307e206ec4dd88d7064a19b40138443088a25a4469497d81660fca4b4c441088a0af40ac8ad7030208e446cc59d15b5235e19285e50cda009c202840907fe28bc07589ed06462a2c0ac818d030208e44c28adb01663ada0ddc3f107b61794b7b8adb11ae10149f683ff037628bc07589ed15162b6497294c51d21235e33680270882110c2228adf0b4e2b5c15e88d3864650f41fe8622912b0cc4431c43f232611ac21f8441088647dc8f8849d21250fc622283f10a7615444318349066243c2431c3f10a9e14ec21f844523c60cbc90543f1887e111443191e3065e10fc22283f123e5218e21f844506920cc4874853f23e5083e1078802900b19fca38472b87760c5c44a933c8e2f04f42bb470f833a0f42378c42f26f518ce222843f0c3304f42b945c187be03aa2c9c2a30515145e18c838106fe1fd495e44c9868e0d2c0f344c78fea1f3a260c0ad09731b54b53441192761f6489b40eb81d62b04bac8ab50822008c00a93ed017d10464be80eb15825d6455a841109821864263441181d62b04bac8ab503762abc22184450822420c2e0908688235d6455a908901d62b040dd8aaf0c56007425c8ab9149a25f406584150bca186430a89e7154e140410f818f01de216441c883b08224c34478885115564cb40df851702a60acc1ed8a87222e29b2263c0b513cd12e6bad84c701d62b0425d84b91545131ea9f84c1887e110c22d43018c361d643ea42078882110cb9b40ebaeb603ac4f39405155e0c043c9801d149a10fc22284c10bde185c55382071572364440486f30dae49843a1870e840f03ac4f384c10c2e2a9ca028aaf09762a8c23e8206898303ac4f38793098257c455c8d910dae5cac05684e301d6279ca028aaf0bde0074526844324b611f455184bb157225f440491152eba5d4a260c0eb13ce501455785ef046a1e4c22084430c9251943f88ab91b22136436b925315464974260925a882305244b44301888611143be975081d71e4c26380eb156a088c4058605035a1e4c011843f002a110c222897d017e13fc4a8863b0c42) (q (ReplayFast.packedGroup 6 0x11f406684570456235c2628477279d09ce0058023002a09cc30b80be84e7002c0118015017e00740fc859727da364400e81f908822b7457086d7109a11ac8e6401d803a06b42e5885683f3284400ed5f50017002c00e86392c81035e11881df01ab08240c040d18cda196c334866312d1002e00e85b7088233f43fd8443088a163410884e12e92002c10087f50412178c068801d0c7227344e089b9102254644d08223136e063c273830d1ce20f543bf89b281a3007406881f92e9203542d6885c81ab5bdc4dd40d18b2a167c56f400b803a002c21f8445068e0d149c191e32dee26ecba4889515ad00760688475003a0354573865b0cd2218a068c475003a0354573843f088a03443e289e681ab11d400e800b087e1104221844519fa1634ba488350fde1fd43fd82090402084458389c5072a178c2708af51596035423e8b0b0c3627dc06b830d0eb209cc2bb8a97068a0cfc907842f0b8103563c98475003a110467e8443088a16343fa82090bc65d244e28b070bca234c310401d8c2e185400e80d508225d244ef89ef15e203ac1f6889d1311104630a801d0016111421f857d0aee0cfc06a93310b9203ac30b865b0cd211042218411057a4dec37690988afb18540058743066a0d042be85c9962a16ec4e8457d81aa4cc4075801d0c12185c2f2843f0882110c222880d08220af467e858d26f61fd410483d521321b542be86710b951046336865b0cd2198c4de89ef08222bba06ac00b087e11141a383450aed007600580d5003a10fc22283470e2d007630486150de2276406a82390cb619a406886e509761724a43801d01d60fb456a4475837611d244ac65b0cd24b0c06848638dda034223ac4752e92236223ac8630b5e11d457741bd901a5bb2005c00b037a15ecb20457d8f461df43bd8a92886b115ca20421d902e1c520dec21d001606f421a421d801606f42e486151b22034621f8441112a034446b84a3043a15f485348d7887e110422184451405034625a849b01a1225622089fb109a127423590b8909b10fc2208445248a15f491945c981aa08e4334843f0882110c25d8821253a26042cb8457130a1854304898d08fa034491784b5012627ea21ac597130906f600581bd13b10dae561861713d506f60058669087e110405a80d1037a185427d821d0afa429c24d90b5012642e210ec43f0882111485b846b215906f600581bb8b465b1a081c9f30c2e282a00ec4eb087e11040d680b501a211f4505861508ae007485390b509361c7c85c40d58882110c08184bb01aa185c30485a5134227044dc896508ae11f405a90b28207035430b86150c1236442d289c9134227444e086d713f611f44dc974f13561adc4b240d58b4a165c4dd40d18882110c22290b30afa42f200ec9f315fe2be435b875f003a2962005c441037a33f43fd8443088a163410884e104121fd42f18835082608040a487ef2e920af40dd85e506d6034494e84e308ea03544dd89c11372259430a821f001503560de8441088a163410080d108ea33f43f7929d09c606ec1b5883508260524ba482bd0bca087406a8103001618542dd8ade82071104222858d0412110c67e87f50bc616ec57d400b887e110c23e905b001503562208cfd0ff6110c222858d042213842dd8ad08017063c3158435001623d447c88df11862134a4680cd12e626644bb899c81a306ec0de836b035a110467e87fb088611142c6821109c208243fa85e3106a104c0a497490bca10d421f861f0a6e235c10e80d1160e2bec56884e708fa416c00588f511e2237c481948d0c76298c40c801c81a3052421f84430b722bd4565847d20b622540c7862b043a104c21a800b11f2213406689928017063c122893b0b921f84081956f11c623b406880d50015235e1228435087e110c4e289cd138226e44b788110446063c273847d226e416c48188f11066172406880d50206384cab7436bae92172c1b585b1138a21762d589cc86d7110467e87fb088611142c6821109c208243fa85e3106a104c0a4875d2e92179442e89c5134226ec4e689c1137225bc408861b09ce11f44e8877b2a96228c48886f7135600741c7836a90bb1104222858d061a179442e85b913ee2b6c30d8b0b11a70804104866d0cb619a433195190286100c9c18a3901d61d0c36e894290bb110467e87fb088611142c6821109c208243fa85e30bca2c1c4ff8afb15a226bc48188f11f0257cc54e485791ae16dc2dd8b068b975d2423a85cb0b76268430b89ba8b972b7c30b89fe88eb16c4ba488d2837b06f446c423b8b5e2bba0fcc5a915ad06f60de823b15de5904578880707b6179421f8443088a185c30489ef15c61dec0c78989043e02d481781f90daa1d0c3ba85770676426211dc3db0bca10fc22184450f921f2c30d86150c1e15dc4f78ae715c60464111818f2182215c40c840501d506f60de80eb15de06ec186866d0cb619a433182070b7626f2103c13d07620d320dec9ed13de2bbc11d8af108220fb41108537037617942218445037a2b8ca1e8609151e2b9c3be8207158a139ca0b8a32837b0fb41108813061a06f4a2283890eea172c08c834c837b063c1f68221087e110c46088bb10aa246c0de81bf29c603ec23a885c88230fb411088130bca16e41cd8ae7288a182446088bb15c6215445b891b031e06fc99084a329c5) (ReplayFast.packedGroup 6 0xebc1d48a8122122c4410384c28753093412483a907020dfc3f7842f840210ba261c9cf044a2c4c15d80cb049a092c1ca84c3153e0ebc70c44c3901e0aec3798415049a092c2be83d307a22bf43bc81890c564d92075cd9d265e25c407589a1023716e451f40eb92ee263441182bb0036004c07582070106046c41884c3133209944c98a1c93332a041f28a688987091c124824b1f720b547e8411b848e00841258013017a266426183e5133903ae15d824d048e0084124824b002603ac1e983d1017a1fd4104811b070e26a450e8265150126a615d899307de09944ee498d849a092c4d4896d133626ac1f783e5131926ae4d5896a93534cbc4b889a9040e268c2dc8a189353208c03a89a1135626a410389ce9357208c4c249a987de0f944d48207133d26a6126824b01d63a644d849a18cde19743358665040e269a4cec9e1016625e24ccca431336091c010824b002602f450080b3098508eeb8f8ddd0475264e126824b140a0fbc1f28a0d01d6274a4c6c97901d6259a4b8cb0912e228dc4c4c24d04960fbc1f28a9501d627d24b8c971146d261600d82470492004c9d4912322c2020c4c0c2931fd525c65848971160225de0108013291225ce05e885c92e31974335870d0db21b9c8da4207849a091c1d888c7040e373a4b7c99f0b7227f24b4c66f049a197433582490cca43b44b483a715d925a6126824921da19bc32e866b0cca2ecc57649659766272a119c2470042092c009823292b315fc4c347ff8dce431215dc2bb04960924aae87f70ffe1fc4976841d0cba5b6a4a9c3a506fd250e126824b232a0eec8bc4363877e0d841b19340927f0f6cb72493d88125b9249dc75d070d244640696fe8b432ac44da85a11551238e06696ec91bf25b42838a3691b325ec4bc83df12cd235e09a834c91a73db497584f112fd2296126824b1e5122761f08a22912b22544eb83df144522561ee83e913c108ee123824b047501ee03c807b12c5219e40e865d0026182c3c289510bb65b8c3e644e987c222221f8c4e90a0225fa1e1c62b031e087c1f842bb849a091c32e80210cd608f4124824b12b2287c43383c314be1ba436d88952ca607640ee889d035a29948f2913122fe45a48cd90e50bde180401d80fb14ae048c2be884514920aec41380571fb23fe244aca1f078619ac32e86e91129227643384092ca51e96335865d0dd2234a1e1c7a50786292c44e971f114a296c97585e50bfa17ec2fa85e713b629945298a5727de067c52a93fb0b4226a2452ca1f12e202dcb8f889d10ce229446b87cb210a116e010866b0026142494c848b08b5235e50f88d3ae3e2252452c9712e3e227450f83c31496091c1258a651bba526c82e80cd0a12293a44ed71f113a229452d84ff12e122964338ddd0f96206ca1f489d943e2256123824b2189219e3d28a1f10c75c7c42ec247049653f23d2ca1f0786292c1ee83eb1492213453247478bca57c2389c5fd25d50f0e1e1885d13510f0e12682490786559c52343c38e8e298411b83b11ec2297c40783c30e2629244638a650efa287c36c87a5127e22a432e866b0dce219c43191a490cf0934123813508060d32431c713149209244ed8f5106b645a21e1c3c30e8f1c4c5248a1f07ca0f8c532932913b50f0e3a1824d048e1d1c53283c3080a0d3c1d78a071352006c0098971010601d47f543c38e8e231c532436987860da23a3c743049a091c530874714a621744d4813d07620d4a42ec5bb14c11c4e126824b07ee0f440ff871307a5215e6ee90c48afb06a42be484d849a092c1ff93789097204cb76483f90325bb241ac2350c2e07823d6c80d08451eae3d687d90f5520c61d193808e2f1fd43f783f7127a0f52387c69f05524daa1c8c03d0cf60e42378c3d507a21b3c72946e5875e47e234bc09f286119c6495803b2d9919b68eb91dd21c225048954669ab6205fa331c047010d186640688310845172e30c85cb08e640aa32dc65b229a474c24891c08cb747448ec84992379016e34b805a8c6718cc238847924a118ce819846f205918662e5901b08de407a2e5c47108f211dc91845c98a9e14f492145c18a96152429c9246836706cc9cc45ad8446088410f8b668afb0934125879107b1139e110821f12f512ee005821101b6037c0c280f3030107b60d881ec88eb420c8dd84b523a9111640b884a888701dcb764441845a141ca3a443f917e1082208c0b306d70ad483342739bfe37f211dcfbb1c8507e6452886683d747943ef91d283771fd43e8414783d649f208dd13f209d040e40e895281d70fe438740d1a2e2448416c91a4804f45c489082d720f5008e4119380803b098c9e4401587fa534a005c441088a002c00a8cfd0b1a1fbc100864710ad005600e80150376002c319401d802a002c21f84450476186456b4015801619b432d86690cc6008c4de8015107e2bbc2d98ad6802b002c00e802315ce3aa407586690cc6196c33689bd087e110c22289ef002a15c42b98aef0eb20d0c1a4839b15e20fb4906920f0932484200ac02313de19a4331865b0cda26f40058027087e00542228ad7028e046c88390ff0a7243f2011c5a50b46273200ec02301a1002e005801d2c81008e2cf85a11399002e00e81f90b2e09cc41084bb001602b40118015017e06b40ee81d50c2e5014a05948702060dac4c284e301d6)))) (q (q (ReplayFast.packedGroup 6 0x237a075d67101d629f208dc11b05e223d44eb411b849a092c002937905e2046c44a89e482370bc44b3824d049600149bc89e102360aec12493312dd2231c1d796d513ba267c17989d285e30bc4126824b000a4de40108013075225b446c897285e3046c9978831049a092c00293790042004c05e85c305e2116c44b8831023623e40c7862b043e0934125800526f2110c012c5bf049a09240a48025144243b41bf8a31029a0e9c4d24025829219bc012814b02a626945188103047214ccab196130b19116e17888971062001408d881d0042004c42e80bd124625bc3928a21146a052c305845b11391c9644b88f9031a217415d8831043e032c20a824d0042092400980bd144202d484790651cae0d6c39248f98042004c05e896e90bb0bc444b8831043e046c126824b000a4de415d80210492004c87680bd10ba23e4221862d1da22a3415a8a3091f3001440e892312de28d4518860b113a053422dc9a508b623e24b7c21f0576032c123824b0166415c4414923800a093412593790b8523e611c864890bb0014126824b26f206342e1c85d1445110e15d80cb082a20cc0fe88b9111e22243ed881305ee2a6c15a8a3e85e30aec44b8831043e032c002811b049a092c9bc84150492110c87685c305e22a64574818d0c5a23e441988b9124523e6126824921da2ba40a4814d06fe0e9c4e342f1849a0aec10f80cb000a092c9bc84150de6205c9f988b91dd24c3499682f11066063447c8a9085e30aec379824d049243b420a8149070e1d7448782f1049a092c002937915222a34305814d26ea26c22e1c24d0492110c87682bb112e20c410f80cb000a092c9bc84150c56063c2e186f3102e4fcc46088b903fa05241c3875d121e1dfc54d85a31519170e2e189239112204c58645c3849a092c002937915320aec45c88a929f628ea221c2bb112e20c410f80cb02360934125800526f2105412484430c56063c2e18a9914f22c343bf8813071e1d8c44488c103e207f41b091608b87063c31585bf0576087c065824d049600149bc84150cde0094379881727e6230445c885503fa4c344a5892312de29a41b2814b06c2243c4d891ef0b86040c29991ec92df0aec37993f311724c344a5932d1152205c31580cb082a53ec97283631441248e0c785e52ab1110e44b811b08860aec10f883127e622e4986932d000a0934125937912462a4415a8a34924720c415d86f3000a046c47cc89d0daa50ac27187e68887087c002881d049a092c9bc8a9914f22c3457b818d10260e3c30586470472110a44ec81d28ed225e126824b000a4de45428021002602f444b8a2490630ea441883df07c62892418c24d049600149bc83a9112a2a121d4d32f02350bce132807505e60eec7ea42f385760924125826500ea3f42178c3bf0985081e542818d13c9046e418824d049600149bc82bb049223e451189d7146e0634111811b098645841df82f305e222745108207144a207c1d489851409227615d82f105e618a420a826506c6281440c889c82370934125800526f2225451288c702362692103c6290576105412682491032221c46088b903fa081c48748f99062091c010801311ea0b5416d80bd20a523d6b29885c913b56fc51248318042004c418896d017a275c12580b520cd20c6418824d049600149bc8021002602f44ce9066906300140108013017a20c444b89e513ea231c4b7489787c62172418c24d049600149bc889522e50016002824704963774b3341478efa2034aa9814728c11d8641885ff0ec120c64f885e913e91d862f98af28e4b1c9421044438576032c21488c1082a271c0a581fd03ea110a397c7790ef61df49d7436591724c344608415019608ac4a5836503f903ae1c6838f1395001607580050cde197433586650e5e0ecc4d3472f8b7628fa075c72f134a290c075824d048e28fc1cd919d069a0d3c1f68dc70286275a397c0050492091c158807101d60aec1268bb3144225b40659327147628fc1c785b5109628dc271872d90424bca35fc82125bd03ae0758a248b9b0ecc1a644c3849a46421e9c1f51e6900160758005144909ae12682490496454c1dd915c800b0aec502800501d619bc12682470cba19ac12486650496290c511826b101a4584774912322e6099417982911442108c87688b9146255843b08a4084533a34558822913690f4623e8a2884d7227451242078eba589204bc397071604d44d6400581d60aec126824b0afa0f4c1e882070ef206240ff819d09862afc50e8a8115fa28041c5822104ca001404b85f10b99025e15d88f511f2223446193c925d259445698b092ac62c42002c4c3143a081c54083b9057609940758abf049a091c124824b16f24584887915322ba4cf435f809704d621fc43d90cf112e21941a1800522d5130e126824b07a2067426189d6800b001449144c381d6130c1f68a2484d31cbc6db826889870aec39684c304ca2812396c2071441130e124824722220934125915907a206741e987790afa0ee407584c28c330884a3044c3944a281451a89d7071617cc11092950c32151401b867d263e1cb2103c24d0492092c1e983d10fea537a075c0eb048e09341a7834d1b8e050c10393312212130c32e80210cd6092c00986e7017a20c485283ef12de2622418ca3f134a16e451b40eb875e03aa261c0eb1336) (ReplayFast.packedGroup 6 0x22ec470930d1236523443e872f152a22942be8a370ef22bcc16f890f29c617141b2472faac21d8c58241ff800a0f6c0ff83c38bf64baa10dc471288107fe116800507b60aec55081ff150a15f45128aad2a823efc4818907261a1bbc43e82df295107fe55d82bb0dee1cbc4058629082a1d8c48a88912c2a28920f4c0b32e7500964ff802503d22c444ca89f9043e0aec00283db03fe2bdc2be8a990efa063451d80b328ae551ca3741ff932a27e415d80cb000a0f6c0c7877b0be607fc55b880d13ce28ea0ffc00507b60aec1fb8a3b153202cca2b92fd116107a6012899513fe27e410f8acd000a0aec51d80b328de20e4986887d056a0ffc54c402593fe07a412582470786008400980bd004a41744eb896d016a4212012c3c30042004c05e8821000a0934335824b0daa1edc3e5848b0c92533441b821b03fe0f6401282bb10ce259c4bf8979231625ea433c00507b60aec12580b720e20ad45448a8513a22a42012c2bb082a25b44eb8a35019600921e1c71f002619749458021017a219a012c0250785219e33580210916091c12590c508ea28a4433847d146907a64ff81e907a30014123865d004219ac1258013017a102c2be848f25163774862847507a228d20f4c1e9137527fe123824b2e3e27fc9f6885693ff27fc4b68a29144a23e49f68a4291f30aec00283db101a3ec444488c11176238448d8f83291a28d425184a10afa23e451149ff880600124fdc91d12f127de15d946f2896210454f8925256127ce70d8ed324e927be0368f0893db17ccb5b49eb816a4bf23a8c7510a4e15c24f3c0b3285d207e40f8759080a1f424edc9ab03c1276605486d1059d2746066822b016e516c23e89cd81de1f6ca4b8838939708c49b981de9393037c01449c78812067c30996e4938b0fa497549c1846204d40bf49bd80ca198a4ddc6650cba1aca4dcc7850f9d26de3048647040253aa350c5fb1ff9066e35096dc8017002c0cd49b580165362079c00b01e50a0600582808c83002c320478980161e224d9c00b2e8d069e00581a6935f002c60949ad80165b5a4d5c00b2945047e005811e9353002cb7d49a78016510a4d0c00b2cb90c4e00583129103002c440499f801645024ccc00b2c5d264e0058ec8931b002ca9d498980165162095c00b0255261600592e68e0f002c3834977801652ea4b9c00b276925c600593a292df002c653496980164b324b2c00b26090576005815c92bf002c94346eb80161baa014c00b005119ce005867286d322f445c889f11520da24aec4051485255e337865d0cd6199451089a71297093412483a71765151600283db05760ad4534894b07fa15f41fb89dd14e61514535494b800a29a41ff8a80928f255c4ae88f512bd151611085f311ea0b7c2a24943848e092c82a493f842204d40c0420f841a083a179c65905e524ee404927689d3203427447ad87d61eb22e4c54b0b91248e2f7894691f32034aa9421d8de6087247ac3ed2529237e2718b8e91bb18d459748d98f0a4c2a46bc0cd2805225e76b8ea488c3037c2304895806e3842431c22b2ca121763188d6090631c0489c47e583ea3a4a392c1f51df117360fa8f428b8707d47b945a183ea3b6a261c1f51d69116e0fa8e62888707d47ba43bf83ea3d8a1b3c1f51ee10d8e00582ef05764e7a179c6612bb108a620f8ba0829b09cc8879121052a3ef208dc33d0009025e2018a24800b0aec125809704525254005814d012e046c002866f0cba19ac33282f30b4228dc4b6971f09fe522451292eb0bca17d42f381e7145a28d49f7813720d90bce002811b0cd6008424594a7012e28a451a847d2359053608d800526520532135c19529e5053604b84c3029a08a415d8415049a0924125896d1476289406586f30456205c9f9917322c23ba445c83bd077e20cc1b1890f029224ec5104229849a092c00293791446053604b886281d7091c1259112812f110c22d809704d60f74075862b032a08ac15d80cb082a09341248a050452269451f8813073610a446081fd0296053451090ed146103ae221826b07ba0014075881b023600843358a35272a529c309819f091624fc3ac8c07296909ae04b82f3088603ac507826b156208a4b3b426b800a206c08d82bb004219aca06850909c6122c55094a7155a23742f692df1549025e17984430576025c1b3826b14d51686284940c86cf0d9c126824921da0e9c04b82f3023600149f685a086cf0bcc04b8367088609341258e1886cf046c126824707120d9c46b89b486cf0e7455d4097849a09241b38389072e0e644b2838902360934123809706990d9e22183dd08b60aec07585c325d222f446088b9113e210498683670b9a103c7be85e5015a1c9408d926f000a0934124871f293a0e1c51047259286110a2e6c4ff08b50d9e065826505ea252c1dd87e506cd09ae132826a8b87110c1ee811b000a4fb451b445b85e6110c4bd83dd12d9110e126824b000a4de44bc824714465c7c05b8441a0ce0b5482940eb8236001499480ea8753140405b86db26710bce002932902350bc640a844081d7046c002824d048e36749f6822905e20d541a78143074a03acb3942f19b3a08a4002811b27da1d64b3980050eb23674114800502364fb44b480ea8453046c1268247026a1732075c2bb048e092c1148c1f01d61bcca13844524c6)) (q (ReplayFast.packedGroup 6 0x130600d82470492004caad83af2b1110d60f48005086a1004201821b85761bcc00283db0f4a086c5124401800a085c1fb8400886b1adc15d44018576275c48e89e0842f1e94512821713ad0fc63c98247049625b4b8f8856827702cc09d407b8036004c502840107e2020c03d823a87e3281415d8005049a091c124824b02ce252c50483f113a60ff409a8a0d056a4344889915322de03ec1ad96cf22e219f419e918087e3252c5048401143a28144b580050576093401082490496004c0d680b3017a0fc41fb83b1141a0ad4834906106b641aa200ca0512d60aec00280210496004c4268409141a02f420889d287f720bc436968487e306b43c98005141e102c47a857d14290f4615d896b04ca25d203dc07b12d601dc4d143c3896e470a1b2c2392ac509ae27f83c2842f205c00283db0576140405a8fb083ff269403a8a0483d31e9451d40d584624fec09b80d4804b07fc0f48025042e13ac56641ff84d60aec10b80cb004a0014010801306ca213420480bd03fe27a45508a891452087c05982b511060084335824b09161254837436584d6085c012800506ca0ff41e882bb042e009427181ff15422a2451484e9117222a4a7d8ac71e3613fc56443d189d62b4a1b2c3d104d7085c01280050042004c20183f7017a13bc2008a88842f25fc0ffc4e5004907a61f88025800a0f6c15d802503d2085c0ff8887117e248410e4217902a1bcc98341ff83fe009410b81e90576205437993f9045a0aec0658005108203bc1358ad31542101c51480b313d109ae11680cb108203c42388eac842f00940f488150c520aec379800507b61054135897f042e234c443822f2cde17dc2f48795118222e44c1898b121e23843ae944108aa15fca8d8986842f0aec4bd821712ce3d1c4838921256225b2135c1e9004a0aec379822d0d41086e36b96d283d307a4012821b03fe09ac5148a4311f22892135c70d0f4907a610d802503d20014201870d048e1974010866b0496004c05e87ff13ad086e15d81ff004a07a400283db0436101c1fd89f513ae2784135961d13e1086e15d81ff01960094379800507b6091c125821b15425b4caaf84c11451086e15d81ff019600940f486f3000a0f6c1b2821b13c90d963c982bb01960094379800507b60d9410dc8172da6557c44488c111c2128c9f441ff83fe009210bc00505760fe44fd896c83ff1c343d2896c83d300940f481ff12fe263c4bc896d031a0aec00283db123a0ad44cd887d11164c3445588b9078a531c3bf897b2c3a262a0ffc1e9004a087c0ff8217016627da10bc1ff004a0aec35b8a4283ff00940f481ff043e0aec06580b501de20e4986932d042e289415a8a84842f101400241ff8576032c00283db043507a615d802503d207fc065800507b6085c52183fb144a086e05a955e842f00940f481ff043e0aec2be80b328de20e446d884d15a63e0c57e41ff835a00141ed82bb048e0084125801313360fec05e896d12f612e47d941e98afa00940f482bb0d6e00920f4c809000a0f6c15d898b12da1dec2f986d926564ac2012c2bb0436032c0f481ff004a00141ed84350bf2085c4eb89e51032516a10bc22d000a0f6c15d82170b0202cca3786ef120e22fc7a38887157e2a143c393ae842f00141ed85eb042e4bac51245f9800a0f6c5648a37152a2ac42be89d115e510d610d81e903fe009400282bb086a28dc54a89f5016615f41fd821f28de2bcc584883b031e1d842e2c8512e0110d601081ff002602f410d81e9000a0f6c123824b045a10d44eb89e10afa0fec4f88a0109723efa21ac22d000a0aec21a8581016651bc37789071e8e17142028a9e8b8b00142be83fb15f91606511857d146910d6002821707ee288a10bc22d000a0f6c15d80b3042e51ba10dc1e903fe00940028967131e25e42be898b0bd60fdc00283db25d625ea0f4c02103fe004c05e8025057610d40f48401043628dc4fa82b5115e51a210dc2bb04360ad4a1c89d684370aec43e821b111d10d60ff8025000a0f6c15d896712fe263c4b68223031a0ad4b57887d08f6223c445890911c22c6c455944128ae1f643bc877f0c76262c2f285f90b02176c4c18521130d07a60ff8025057607a45648a3713ea0ad410f80b310fa5124a3741e98576032c01081ff002602f400283db03d210d44f48aa1145220644f34435800a0f6c15d85c5086a28922e2c00507b60aec15a972510fa02cc98693eb13c907a600282bb080a100450081e91485100615d824b13d2104451441ff800a100c0ff421b857608b442088e104364c720ffc025000a0f6c15d81ff12fe263c4bd862f0dee206444392eb118222e42f288e1291a510423d8401133617dc2f489831316067c2be85dd12f214844ac95608803001415d8401294e25e44b694f7131507fe00282bb03fe0d942e28b091592100454a8a37056a5abc43e847b1116529c45594fb15e5171615d80cb000a0f6c40c85c528b628a22e2c2bb000a0f6c21ac8871182210446288e104350d9600283db05762a8455f8401150a289415a96af10fa11ec44594a7115653e455641ff83fe0d9421a8a6b049209348768aa90b3e2aea21ac00507b60f0a1b2c00507b60aec126824915622b2453a880d21da222457288c111c210d20ffc00507b60aec20a81ff15622b24406862f0dee3ec444488c11172) (q (ReplayFast.packedGroup 6 0x444c7de82b50106059c4ab40eb804a0aec13280d3045601ec147800507b6093400d824b00260a4421088c1117222a40a380831fae3f9c15a83bd01d5051e00283b9083e102c1ed82bb048e092c0b3894b026a255c54082b5097253ec0a38a730bca56820a4d16b219e0c3c33840d381a601ec4cd800507b60aec12380210496004c4b682b512f215f41fe83f71316259c05e897b0ef617cc25c861881a70094147801b048e09241258013029101ee03d8025051e001415d801b048e09241258013109a10244eb89e1056a454c88982650526034c4ee40cf9296020a03dc025000a0f6c12380210492004c0d68405109a02f4273807b031a081c4bc8a23133a033ca7a90630dde0a4421f407b804a0a3c15d801b048e09241258013109a01ec4b68979056a05268a9911307a20a4c069c94b01063f5a03dc793000a1014426807b108200840d68013017a009415d82470492032c05a80d281d70aec0658841082a093412482650526255c51080f121da07d4a6e8a3081a7414ca119062819f0aec0658021035a004c05e8025048e0924511899d29ea2ec4149906280f700840d68013017a009400283db0576091c12488c100f6032c05c94f501660fc48318a850522108205cc00507b6086c7b484210716255a03dc8c1116200141ed82bb12da25ec05c8978804b00141ed82bb03d200944cd8405109a10244bd897912ce25b4110818d00f622c446080b9a7ba515a03dc02503d2266c4268979049a092442a80b900f60c3c4ba90ed1296261c4b185a7132d02e601281e9133625b415d884d12f20ad4126824b22dd01ee11e802503d2266c002896d0812259c1258247049a0f6c4aa8021002602f4202897b04420aec4268979056a06340a480d3019e01ec0a580b9105e2264439882710ca09240c880eb2b924b4c3268315032644ec1ad915a8327009400281e9133625b415d884d12f20ad412587c7230103ae01281e9133625b415d884d12f20ad40754191848e092412586d505ca44344a1835b0c9e09e20a5d05120d206e408c803b01f64cdc413907510ca5a1203dc2bb0292033c06981f7004a00140f4899b080a25b42048967109a25e40c682b512f608840108013017a255403d83db048e08f41258389067a0e94210897511760da4442830f0622052c82881bf037241dc175803b277a4a8a0a5c02503d2266c002896d081202ec4b34149804a00140f4899b080a25b42048967109a25e40c682bb056a25ec110807b07b610541f8814907120ecc1d2842112c625d445c814b261a07f43f482f68293009400281e9133610244b3884d12f20634202896d07e20aec15a897b044210541268249049605244ba819122aa3b2c8c1835f03f9064615d84150492092c0c881fd06c20d748ab41918492092c75f835b1d9d0526012800503d2266c2048967109a25e40c6840512da0fc44bd822105761054126824921da0dfc4c381490c5a07f2012c1e90576032c03d800507b600840098191080a213420480bd046600944eb819309f6516a0c9c0050812204c4fe4169856a032c44788c10801009603d81e9000a0644202884d0812008400980bd04660f6c337865d0cd619941748025118222244098a40804b2134511818d000a101420481930042004c05e802502d2085c51d4169800a0f6c337865d0cd619940b48a39103225120b4c81b0a1202d442088550576032c00283db082a06fc0dc80e908b617940fe864902d208e44d242e980f607a40028191080a21342048021002602f41198193057602cc17483fb118221041b58f7d031e138c54884ff0fce2a521fdc00507b622244098a9a86d702cc15d80cb000a0f6c20a8855108206e45d88f7d00e207d40fe816913620eccb0742e9816600140c884090042004c05e82bb04960daa119c1930576032c20a824d0492092c10d820713ca2a1405982b507e2392c834906103fa0d840a4895314d5064e115821f13c906460f48005032208ac10f8abf080628020c8c1e9000a064454f857d07fa0fdc57e8a01031e290c0598abf000a0f6c11988c110aa064a119c00507b622244098b12832717c40df419183d2290c15d80cb00f6009400282b5046606340c981950322280457e8403157e0fec17488390dde4c3445f840185ee1f6cb7c43fb8f4a290a174c00508062afc15d82b512c2032c1ed823d08023c6c5848887117222ec986888505ea02dc44180e905d200c402b83fa88030aec27180b728dd08ce15d82b5019600141ed824b07e208cc31487e30b422c24a618509162108ce15d8415049a09240fe81490466254c54042338492092c119814b06ba0d844e783b322ad0fc615d82b5000a0f6c44788b107830bdc3f09456846700141ed82bb082a0934124824b0782455445881fd02960d7c4e783b32305086e002895d1449025e04b800483d301ec0f4821b132a1e4c15d80050cba19ac125896d0dce1b64119917f07fa0ad44bc421b87e21e4c260821b2e3e10d210dc4c112f600141ed898f0bf613dc97541e980f60fc43c9971f080215fc21a81e90a02086a21acddd000a1974010866b00264a2c92b848d0afa3c6c20544018f263774012840110464a92200c005057607a435b8501080610021f8c4e3004a0fc421a85092e3e13042bfc7931bba00141ed866f048e197433586650496431451c826b1449) (ReplayFast.packedGroup 6 0x8c40ef48eb91d6048a3c0c6ed0f0219ca49bcb5d07ca2daa3c7c4f509821bb210bc3d70f1e085a491c10724ad247604e86f105952456002820b040626a40ef490f8d4e28aa483d58f2b2e0d42481c16f1f5523e6879900491c3098c760836b06f213d43394217800a097c10b48d3803226b245dd71905a122be105820303c522ae0ea81cb0431229645283eb07d231ea452cda707de319a035c09d2862027417b81cf00d60d8244dc6892c2122461189292911f257c273488b8f761002443c17b02ea1042441c17b02ea086243ed489018521ce1d295c290cf01047f048658d02217eaed86ae90af1044060484d8d021bb241bc6c72ce920be4d58218904f1e6c3d091b6902b257c96447db8fb61ffa404d13324e647a23edc7db0fc5200e5a08b3f071e2d2a3ffd129225e128482947e3a3ca4754250908a8fb719e4172957501fa421a3ecd67d23b51e960d385de8f2b1edc1c5477fa8ce569a3bcc7890bb51d863f787fb0e451ade0b786b68ebb35945f48c228e7745dc8e6426d8cfa09b2397d53523491c5e375858c87a3029c05183d08def421489582d722f1123e366848e8dcf1acc34d8b7a8d830f3c16846b786b64b1216fd11d20be0b7c8a74631834a068401444ed89da13bc2818cbe8b131624a5940bf809205cc0bb84110c6202fc0e283148d631a04ac646a18c8a190c10095548ce3158cad5466ba0fe46f424b91ba8cd34c04b4091d50922470a332c41b02b2086232ec6f52c55194e094813906c5193e240878d2ec61382324c3a728f5025e18c83f7012d18de16281a528d60c1a31ac6850d6518c600d84110092262405f4627903a511a30cd4b70cd117e611c85f782b606022f9c3f713bd17ae0358067043116860228be48b27071410c4581814a08622bfc48b09121b342ef457d8eb6151439887330e361c841344545ad921d6a0fec1fd13dd01ee0fe807a833707f40cd44f583fa1b02279c1fd2bed139e0fe9506898307f4afd400b83fa002a25cc1fd1c1110fe0fe92f4886b07f4b26442f83fa5c3220fc1fd2db510460fe8b34880707f4b87440183fa5c121fdc1fd24d50fc60fe93d287a307f495c43bd83fa26fa1c5c1fd1e3d08fe0fe823e86d707f439d436183fa26121afc1fd2a410d760fe8976862f07f4a45431583fa4d8a17bc1fd258d0bae0fe894e85d307f49b442b983fa4ad2149c1fd25c509e60fe92ba820b07f4082426983fa200a10cc1fd0431099e1188f0f030108ee0fe89ef08cd07f611d8473047611ac0fe4249827a54920fec1fd0c6e40a473b8f56847b018c1549412824b0994092423b8476562c0fe423b8c6e18d40fe87651e7e11bc73b8f44843716746ed41fd84362dd473b81fd1c5d08ce32c86b0843718c431b847108f22dd42858f56842f3d4c33941e98d1207a2080c2a70201081e00f82d083ff1a7c2c941fd88e211bc71941f5877609a20f4c6c70f8e1b9a0c9c67d2d2d06461cc95d48107020c6df41698b46375a0a5d3b30af105260208f6f010d051e00b8086823b199c32c86e882371a2c37440eb801a3dba069c5fb081d033e0c7862b019a4aa449140bd8ca62e8c1f08ba481730cf4313409787461c5c5ad83830fda10ba041c4f309ea379203dc0412971002639486750f3a1af43a6892910f6224c004402781b6037c095402585564cd2010c323064a1bd200dc097004a034c00282470042092412580130172020c00d807b07ee100c4d889e1017a26741d894f520c60a44013401b804a0a3c00d82470492092c009915322260a4c0438fd680f702e406980b70172033c15d82b90106025c03d80eb023604740a340cf804a0aec147824d0036091c124801322ba447c1328859019e15120a3c0830172025c01282bb000a091c01082490496004c0a380bd03b20ff486789b104ca252c2a24147a0a6418c82082910676009a08dc0830172025c0128005048e0084124824b0026046c1fe80bd20a6418c8468291067a009a08dc2bb04922a144d8894b14d22de4132811b22d5047607d8025057600141238021047a09240098729062e226444d8849028e02f40ee81ad023a000c1288559225d051e829906304a6099c42f40eb800a256c4b0857d07fa251a041c0b9004a034c03d828f0036004c0b38075010608ea05cc09701a601ec0028a43144616041fe83f713ae289405a88f4812f009415d80d300f60a3c00282470042092412580130772025c0d6840b017a104405c807100ea07fc4ab83b104ca09cc88740b984960aec01280d3012e008400981ad017a1044002807b0772102c147801b049202e41328fd301060ec48af8393147d02e612582bb004a034c04b8021002606b405e8411000a01ec1dc840b051e006c123824912ae28840b383a301065a3a04bc0250576034c147801b048e09241258013028e02e404b82b522a6444c7eb82650522020c8b8894b076229aa04bc09713ad02e601280d3028e0aec065822b01d602b407486ef108222fc0b484e90171051e15d8247049601c403a814704ca0a4c49b8956828f001415d824d048e0924125915322ba443c6fe82b502360cec0a4895681d7001403d83b9083e102c01282bb051e093400d82470492092c00980eb22a645748878fd3056a020c0b3813512ae433c5bc830f023619c48b540eb804a0aec147801b048e092c009826501d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8040ef406bab8201aa4e8c3e913cd26d627589d08977080c25d49af800a26ba249c4e309251d4630787508723156c1c846f9aaba26d22e8c6f90ba10bb61f782ec92d3156cb7042f38cce0bca39fc01b12d11c0654a8ee485230a44772464f8e02193a31bc0d90c6d19260ac8648879b1cfc1e64ab98b9e157432b848d003e19642994ab78dc61b8455ac01b0ce50ba613182e893ab087c4ea497d87d225f20f6c03b03d9174641091348227044c2e8498d84625b62335d60113190c4e00283128923124433591d1093a4212558ca6f1a1d038e0718218955f44948e182e520fd2ab686490e505ca41021cec39d19211b4e00d86d2832306446af83931b492aae3878aa9a542194c4b64aa78aee15e43088534828f003c0a34aa58fb2569a52cd4cf2a02535452c927e954712c48ec4aa1800a26244a1499f89264954861849d247d124e249899e953f2a7c84593df21092a7e54f91bd096a476a54fc4af0952470a54eccc9196a0e6c5da49a7ac02269a54dc4030b1d270eb2485bb0b6a270a4a3cbe7128d2a3e5478c8b0c0231d254cccc9195232d254bc11104312a5676082951c410a4676082911d492a4e7808a91896a39320b4c1691bcd10be0ad94670ffa10ba547c6030c0a37a2546d0df09464102545d4ab03812a267fd847723892a1e05693b301192a161e583549507199c3678a1b04d11b4e4b786d295032a047cb849b1f3d2a0625a849d2061086e2d485b5043529861af84f2933f29849a3899e92e31b8c40d897112ca506a231cc950d3a52142314a2d945a52124bcc97904d129fe69e83e11a0929f613991209303448c4c0916094f755946764a79ad323ef253bc35307fe0c8a53ad60d2a5a569a525ca4b149d29ce0538488935b26b45e34a7199f209946764a6f989a0fb469e4a6d87be2f5a535c78714191f4e3fb87d294c704b409f8028935b2f4c1f68b9e8847204c21145ab8fea26b22caca630b2a34d42cc8d268b2b16ac2ca8d2a94c734845318d1c94d304e4094802894cf1824243439d873a343c1cb8bd0873b0e641ce8bc694cb48549c2952e85d33b0417445ab8b56298e2cf8d1a94c348fc9a390ae94bf1c7cb464a5d8bce17f46174a518bf629421e6c3cd02220c8a256c3552a1e0c8a249c4ad092612948544a5b8816296618c94348beb17f42fa8c2a94af204c6674a5599a617c46184a5388021d6a528c605186110be217971b0ce5069601e903e82bf057c29240ab815626ac0d2840a85131bfc1444a4fa38e11ac8de4a4da256459c14891a2830f061c7f64a4b88e611bc8dc407d806201f24cbc1d9132d0416082835f0aed29260ae895f076d265e1978996948f3f0c5174a458caa19843ad4a438dd6057450d4a1592be00a40828180941f1b3c1664439941e285462e83e518d9016e21c805a94831b3c1344a3fa33a448417191a4947746a423b8fea9473005c1424a37a10211c47c54a359c9a3c041728ea4946726e43124a31a426425425a920c945f0b341658657001e031a1e7c41b02ca1dc410c83cf04d128b664a8f20945704f4ad84a29859a2dc41654a258bca4baa511d0ed2a49288683d91a505ce467250fcbaf2cf64d4250ed67f2385286e34d877294335c4c1664a1587ba0fac6324a13817a2eb2508d5812d190b6e83f82db22e9283e1f483ef07c6360a506c81b0f9d282e76382dd1e011a4e34992a6941311b40e182e31f8911b68d58feb08da46a2503cec705aa3a92220d12b05aa45e2170d4fd08820b8416d9112940b1cfc1a749fdaafa27f2501d19d20f60b848904a018dc21b8c4b2898e929b2534891907d05ca46d24ffd71b051927f676394ff1c99124633584a90922420a4fdc143184127e633c969a93ef41e4121919a93eb05bc0b88fa693e31aac38c871f0d02006c33986c525222dca4b6c2112409259e4b6896693df084c102808d06723b640be49e984224a6c18449e580ee2cea4f0d4e925412776228818287b33b64ac583d88da71b4c33949cf939e0ac2292c5250b19275e657877d19bd1e5634097190d661e5437646778cf619fc33b915093a7027c27049cf8d3e0fea4dfc401080615da062c1d9018926ee18c840a8f171a74b8d4293883209a4149878a93631ff41098590935b1b4c4d949a5826200a24d1c9a3204a11cc81a49a388ee11e492043d9815a3f6c1ec8e6f01190f66020930f1fb60f64592499f892242fa4cdc6cf13350f66485831483430cb41ec81a50342267a4ced2bf0581266e1e482cc932f0f64205499583fa11a23e1c7b90f85263e3b5826893171074182830700ce25fa469c01711a5261e03b8b38930b19849af4983a31e30824bfc2e90515088e111821f166d25ee361878b8f1619ca469c00d11a525e6a0d876d0ce525de5b28b81071e2d5a4a3cd63128e36ca4bacda50b762fda278cb6d09e22df24b6d04502de3e124b5c04b1fc11f0e3e1826892cf41147c7496397fe44123b7d049209a126c825419b8336119a346c68d19111dae3b7876b0ce51e263c481a70bc1258633383228d9b1b34134408b809a022a4aed41b26ed256e3338772911f30342dc8de4858b0bbc15d82fb058a223a4acd1f50609255e363867292ab029471c47c1880619ca3dbc7b70f8209a24a9d6072b05253e08f87d2928f0e545fe490387de300a2c4c171120501b603685889287) (ReplayFast.packedGroup 6 0x344219808f16660e747f448a5993a326218bd377062e4d5a426c68b2b3101767c5805d1fe90e8634795991d5107e61d081f925a5118e05d80b71659023e23180d1011e1ad4410871f253a08143ca446381a2023c2318183068a21341a4818315e64cec11c8665027a04e40c281572a7a05342278a7c88c72134068843315ca023c35a97191042118c99a8685218a4e24359838b07930f24b8a899a88c75c6435a884d01a210cc3a789492d1a14242318f2108ea0f0c5338c14909b023c06886b50e6720849cd46438932475217bc5a718e1023e047818301a2090417b8ac10b331c7c396410983b6030a047c0d10212023c0f2823527da213499a87331b9a1c7ca52408f81a204240478ac10e3a1c7ca05408fa6264fb499888a52cce25247f0804906ae0d34047831925be3a844108dba82130344084881d266200142cc824105e62c0434080c314062b044a4871f0e32263c3da86428b330424068859911d2030c1ab9335262e003c560871f0dc212443f3848c91d3227447480c3266a1cce28b8a1e8b330344084881d26622b942cc87af0f8a0e2c321871f26b5166608480d12662227445289490eb21d4c4749335262640042968ae913ea16645d583e90e6523a6061894c914b28fc8ce91a526260b9c83d459995d20e6454e8599176d1cce607934b208d04265b781088a2f216c23a410982120904179d66729822532084c0d12662042404782f322324cd41ab42f3914a3fac8ce91b70eea4df2047c6831d4e1d6c1a6866704661cc4399931310ba023a084c6b50a2e03441a88357266a4c4c1798109143e23a454a45178d06030c42693890a2e287a580c6c701860b8217bd667129a2bcc17b818295ff01b4270428b82b63c84b8d828a95fb1a742704af9840a084c0c24af7826a030a53ec72f155e20243ba854f027a3322068c0d1030629f409e963285ef092c024809d2b0a257c17b4af384064eea568c69d132929f6068818304821ad40a6869f271243bc9c68685030a080c1188af915e62bec0a6872f15ee29f495f8ad105823f12579c6b501a2060c120814d0d3e43bc0c2820304622be411b93890d0a1a0c9c68af315f704f4b064af383061cbc579813d03212be6a8a806b279a504a57bc32f12992bce9e282972266153c8924ad1852e0b947fc4a7d9f160a5c82940d181a2299253cc4df01be504a517d12b1fe60a5c8d149a5891a11d24bfc9a521ea154c90d47c1871619ca14ac70901c20c2a139c9f526890346a92897f01a24c5c006824126261a1c99a86b5052a4e4c34f938b28261a9c95f827315a10a56a4287c114be1d3c50f90eb13ea0cb43ba8295177d25fe06886b511d2549228bd317001e4c4c99a8347066a1f0428b837f04223c8a474c68727124cd4474874e8f835a3438f87c091d352144748949145e0fdc88447c1868e44241c889490e0311dc7f440d18e02034434193888e0305345dd42738dfe006c38e8a790f810346a92870101a21ad45dd971904e61a7c1439389271a1a144a690c512fe54cc9ab847492ff2524b8993e691d3521495088e912911c0606886b52a4a2eecb8c870104e61a7c14386ff12fe3a8417d806b285925fe18393cb0422019cb1b897e81a303445794a798dfe1c7436186c709ea1dc44c540d197765c6453e80d10d024e22068ca3f14f2034257ad2890af12bce7f486b50e5e1c7c23c91a294f33a8404e8e6f28590e468e191a905ce41fa139c27314f10a5697d829507212bc6557847715df3fe47de82e51f1526962a7855121ed1d3e7f48477233d1d2608683228c9b1d3c3268748828b05144d246a7a55e49fc2c5858d0d4e5052143cd69050a4e9414381632e352bb636d8fcc909b253417086c710992bae4c984d8958733742838b3a8baf175c2ba4a97952e36041f38db8950b4d5c26e49e793ce2b0c6d383e71af9267e9d087d091bf32ac46f899e93cf2b0c1f683df1b11267e6fd9249095e42ba249c493133e279c5424ae995d22bac2cc85a717ed2bae600859b1b492ba66d68bf90b66367a573cd09081e347254bcc6318d50c7618e966293cf12cc85d41d78412279a0e6c1d7039a08622f1c1a70bc504360868a9695cb106c4a48ee492c7258ca578bd092c7168c2dd8bca8edf1dbc4b184a3096a43e2571c667090d2b8679286672a712b7e366848c87872b7c83f83c323812b7e56f84b10966422a56fd1e5096a422256ec10708e92b4e86283c7129911d6569847495b7467c2a890d695b347fc2bc46cd8d921b32297c5cf0a5d2a1685584a1246d0426084966a92ff5004b2287ef0fea25fa24bca8513b1125656c8495092e422a24ac4af092a420a56cd08523a2128c8ed4497892e4752566c03f15991f863f0946095af132cae58fca936326c44bc498f8836263a564d20915912b56b2c885a95a72b4ca49908a95a7126c251907e872345748b190cf072245aa568c32d143d2b3e8628a64950b540408349bb86ae26ec1a941a58d9e539454282d0807300e40d24acd806e00ec8244acb955a154c4044ac990b65964ae64a47929a2992047ca47143d016e39480fb011e1af402d4ac793b24312119c66104651de610583068a4f149c3bc4ac5adbe153c2a591c09587317c63d83e118cd2b06b499674957f264c26f4abd8e0e0c2255dc31907aa1fd4ac34a958af215dc304853493cf)) (q (ReplayFast.packedGroup 6 0x1e342ed415d8a3a29cc94940e380360574071838694e329c464b4c5987ba0fac65944a5894a470a513ca27143d315e2538f9e98472b748624c1fa07a12c481d4c1da04a40742518f92971f2e3c8de4c138186075442b4c0784f65352600c22704562c722eec573068615c22bfc57f0bb92ffe0bc808897fb08045094b8f8aa243824d8c9b3171e26c25fcc2112b512e4e174828c960314ec8664abd94a22af461b4abf82da3faa382c7052a3a322c2f78c84831708ac0c580e891c323845c685ef17312af62fe8cde81cf039c8ec48e18bf6179c5c940a381462afa16ac41b11c107d616a81f48e0b17f43824a8380362af2004c2dd001128d611c95a293fb2034b7e46cb93fa28d217fc6cb05fd255e1d28b008497092c4ab40ab802e02aa500c21f284125ee3658a8291c3206c500477f8efe29923b4c24d11c115f6341857c819f087c06742818d120a02278c76926d9020e73f808309e125664bd950482830c244ac820b26c1020e2838082825f0504097802897eb02d45a24be98d8e5744a3144adaa4612b25f3ce3501864d641914441888246ba5f2d20313b10bfe17f959289fb2f9427e84ff16912f965a385011a652f5e13d94849633251c27f8b1896db179c60e4b2ba74e1932440c22d16551dae62c8c79071e319a3a0c1590ed62202382c60516d911a694884db0e0a11a208ac741022a2f2a3ebce1723ad0a1693f87d705092f2e4e4899325212f1e2c5858d0fde5132073cff701ce4222013c02709bd2ebe64a84dd06e52eb60858716975720749794ba5802251b25d1c60909192e8601b9480971f1cf42c54b799392137a32ec5370cb92dd632a95c296d72dac23b971696d73fb423891b88a6b15c45b585348cab4f2c32a473faa62037407084648cab1cfc64a86552865157e2af95968c4f20743138785040a0e2a5b8c2050c8d2db62f88e068f77550470046538ca60c2220fc7af0f76107a5b5d6550af12d0630d8b4086c7480cae6430386c60c0a5b2cce519ba17fc61a4aa78e7e4e92082c105154d2d7e11c881d2e39194e329941c96bb0ca4b2c4b5ba9aa14325abd3cb10b61f5a019c033007a3e8a5a0c3b3184119761aa865d23c521ce43993a486e70b0495795c281c717ac1b980e28e7f4f2c64a873f2d860c0a351c6a327ca4762351d66d20fe129484241df8416080c0ef4285a74a0a14351806709c12cfe20d84f49393036c4e44a5d89be036c6fb410d821a10fa52aca5d14a906ee3f781ba966b16bc2cb8df895d33a8c5744b2f82fe07460e881c704312cb634d84c09637103cb114b1596ca2cb41ef8b5e962705741c345c98c06180461b45c18b821722588c6010c0617b46434b0996125942499c7ef12652c3e1db92af13e517262e4924b0a76497a586c00d2e6924ce3fa87fb12f1105620a8932961702d40764b09a7b61c42583c7ed0c8d0bde17b8c78960b540493f829482d3086c0b44b01874e022232ec65d2b1d1cd6b1587350a652bee09b9366827f030c09f81cf10ad2a669999025096e3e4a360cc7501662df2052c0a50d81081e36783cb040e10fa0c8c191153129de5a380b5189104ee116813a931f08e44108646929f36846b5838f1bcd008e4a796050045253e4a7898f068a29da4c7c02315f63cdc4c7894f027a4b5a57dc98f129e2bec011498f81865a344a78023025204e44c7871f143e276423a4aeb84725b424b2c9650f9d08ee0fe82190476036c0144ac990360c4c391409b9036026a4a7c1830045241e67b8d21071e34222c0c0a10b01240e27b84fb168d1cce3998ac917491cce1f489028b57355415a8d888047297c0114217a8be2d2a068c42508d2005c06f8df72521026e00d894e80470344575874f00462c0467a8b19016e446a011c0d1004629dc02580c1002e4c4c04f86690a1238c438d809b0d561a1c4b580c31042006c39993d727da085c0ed8b01120e16ac60a4b01a90a30524dccd6f071a36921cac3950736357a0d0c11f25a9034658080230a122bac410808f056203444dc92df0a120f0c23a86090c2a041c24496b5002e068450f8cf5290a258a4dcc9b92132182424480171c624682068c02310420342580cb01153d2c0e3ac92d49603008cb2d80c295d710cc0114ae9899e0862572d29115d6037c2344ac987d62eb254ed1b7236a1e6c8d94a9b8d9a4bda54bcfbd1fae0b5c7c54a05940a277254ac4b52045274e04c89d294fb02a45644a778562023a520d58514823a82114c22918ae2e941ca8c6a94cf13ec27b8b36947f2d045a5839b162d28961b5840106a126e651f89b9096612d491049b9a13a12c484d41a18342102a4aeca0d13725ad249bc93707d62dac1ee8b628a07573c4ae402394be299404780232c525494a428c210562299c1ed874f068a0d1c4a38b190af2140c5124a67ac5230843a789470b6a16dc51d83eb17e6309c3c387591419008e047802322120ac41a29525184256fc1a3965694af29dc1ab4a3fa432485c25b909694271e2c33989b31535280e05a8a5693eb100472349dd869e575c1ab498f8dfe1be2474d6bb084916ae2d5858a873b517412b40bd817a284c60183df17e909066318a9681a34b7c061408f811e1a144ee839c811f1ad4068808f2d1a14241ce8f372676060c5798af9047206143328ad10482055ca9e814d19263fbc23b91b8873b) (ReplayFast.packedGroup 6 0x23a45cf89972e52542ca0582fb08a221344dd42fba8160bea4cbcb9f16e6265c1bc82b12b16292a4cbc7712b4e124cb2286f702b22ecc06182a915f51e561d2812a8f0324cc2c544c18d861e02249c1110e5a3052095c71f0d025c64376838308de1ed49c6869d0fea1e14095871d0b96051c0a48adf092504ae38f868102565ca4a0886152e321bb2237c71d0d020e2c359437388de11e47f7412bab161c7c38c868100365604228928b06e60034007801109824e24666812b13e20982260c3830e3a1c64340801b1e425c643ca86ed12661b84260899e87071c7c4cb8ef70e3a081494e8719140e0e0c23989bd1dd5281e77b821513e3137c5b949978e3e1c74102929d04261fe410a820d082e55f47638ef713e22a9c6148ab71d4a1b2c50382d71dce023473589969853084c553959b2b021b2a553d5a70a4658321c1ce2108f23bda1b9c69d27190b0632a871d0e321a0434e8aa706e60b045ba82a72dce160c3b48382836b15340da800297fb1ad49c48022979719f4018829725a52e96154806311ed2e7eac08ab696ef38fc9c84b3f8b9e216a443c88726492cd6955800292170104987814712160fc2594c5eb2a7921fe7d283bb10fe22d41fa4863a7e2218a22fc45f13e52c0609a89fa898f1fbc26347c18f7a1ec420087c095ff5ac45064ab785563272550d3890112008a543d41503090e7633c839c936f01041f84959a9ca0bfc134494984222bfa2f0c2e103660492279c5910b1a1fbc3fa85e109e523c6021818091b714dc9af85c086f70dec086488b8ff655a42704859845a4a0a3d7cf2119e914fe29f8551160114fe8a3853f21951b8640d86830f5e1b8438c888b0f81204602282ad2d7104ae0889525025650723d4d4d500dd171e88f885922b9168628492a48a2b168404744c5854e243a23ec6450c8e208428643ab8a161afc2864125824a310c2d78c4c824b2ca41d58c4b0a02049461f89b712b22e7c59483ab18965bd4620847d102e04f40c185152dda24e406584c48a2b049461f89b716520eac62596f5188231341cc838f185230ec603932718711316a6a8c3888fb0e246268959173e2ca40928c3f04560eac6259651117e24842da8c490206313c28284578dae1c421d5c3ab129225645cf8b29024a30fc11589b70472040c4108365189e191c62085e50c12033498e8c4710721dec23e88db11e2171c262851508aa115cba18c44875720446264125989a0494408895928aa2e7a092c959173e16d462481031d524f644a48c4f0bca311c40385a3188a049462586d70e22247c48d87a913bd04966148959173e0d94b838c41187211f40928c3b075635a24dbc9b712b22e7c0388b2900f2581c61449b798862ca403c8c2900e226dc4ac8b9f188616a4af58c48936f165c622497b82ce0222475c72901f623aa4acc5bb189917464109563250217445fe494989f62ca2408c5b518911ea61ed87a907ee30f23e9c811101634f23adc4170836252201ccacd00711cc63ac88d88a8b1a0c2a24441a052292a212c7f10fa50eb6044808e85271a747ff4241855e2ffa10dc6090a4226dc32387f52a25057e60a83b302bd05a69af8531021e06020afc15f0222305439693c3193a1c7c1b28c2325ad057e0888c1502be208411c92890c8d057e0888c150e5a4f0c38f82391042006c35686ab02be19cc1208c9d043605a4056809d191602340c0815912f50906356801b0d56057c3398111182a1cb438f882105560eb410d8169013a25ec6458a8682bf30541d9815e82d3599c96b415f8036044441086ab182a1cb438f86ad02d225949e1871b06ca1094aad8c9d02bd086e4a692d682bf0d5c1a7813506d60c84120815f1dd505a60888c150e5a4f0c41082390e360d94212955b00361ab4355873108020a4c1098eeb012a1d4c09a824102bf11ac798411182d2086c59a401f8d561c7c0028b7705f61c7c65386ab156e1a243ad81430496001438f965b0e3a2ddc38c8c9d069a057c158801f02220014170844100822f2c5b941118d562adc344875b0286092c00289590e3e596c38e86730e320d340af82b1003e044459f83228223007c3fe843f290a569a00fc01f0032044471a8aa11749057e0a1834d049600144ac86731c561da427a8773087e2dd40af4ca7855e5a3264ec2a3055a008a17dc0c3092101ae17d806a96bb0cec5ae4c938dee2992648c71f10c932360088019010d28e61708a64933f267c1aa49e796ae28e42464465a67e08e40fe8509047255442324241848216bc4f34c8ba8625ccc9eb4aed8c2a57ba452caed11490b2e16782cb0d9e4022639c5ef1bc631ca635cd752515176e2ed8db907de31aa643c8f51a5d32166788d0f1a7231346e48fb298f357e46864c75ae36258a082c57911561bac08248278f3e209c8f44c71a3ca1e748f34c6d99fe3442633cf8d0486400a632c5830d4a1ce43b94a339466187a4c4c9890301318e3f887f70f9d266e4cd894c98bf287c96b4c1d8f0e20743e74955929a25541704b059c622daa540d55702265d0a2ecca811839083e27080a70bb2083a542ca85160919de33b91488bb31764246473f8e7e2d5a62ec7f3297929ceab885ca94df1204339496181f631822eac5d514e51e364af812b0301176e53783eb07d232321e3c3c712c255320fac6bd03e90e1eaa4935705a2))) (q (q (ReplayFast.packedGroup 6 0xd0419f90e7064e1ca412190428edf55fc19f86d52b021dba3f3c6d115aa3a823e8c339067e436216ec33f0672436419f82e705ba25ac82042dd86720cfc86c82dd21a11e6680582dd1fbd1e564ec84b9141e58843a882688e3b11441ab409b81361ab43e0871c8f1f19d412581508ca32ae42ae8453001e004457041f58cf207d222ec45d0ca24a8a03ec2972ae9001eaba800700f91da607d872912251cae30d86132c550f5e0d680c284eb03ec394872a849721ac48b886d00761c9c13a824a842b08541eb474192961d0209fc193027d0936330824c840f1fb4103409b803e026a13cc19304f11bde40e86f68b4320842d04515868214523a8c7fb129100e622380388e67036cb75470b888e19a22c9c1cf0326164a364c22f110102ae00780aa8cb31b24385452790362572126c6590a4d04561268114840f1fdc103471d800a259238cc73313591c161d28a2c8def1e14a4c46f183e62512375c01f0e451a9616682d113d21602051c48d0146121a095c12b1581163e2c7858d0d4a119a370c01f25491b0e59280410766021a354ca6929c119b6a6a86a92a0114ce1a9942d2b1d0d7ead785cf0cce14742998f1706bd190eb778160818f012c34393b3156e031a319c09f003601049f185ab12be22aa2f0c8d3010d17760208e0a8ba31c7c56045cb8d0258ec3578b2d2bbd16ae5928f3b00be0184455458783ce17822b3d583156d152695f8769290910b60f38124885757fc57e86ae86c310ac605842c80f701ec06142f1ab8627fa03dc1c506660d1403d86f1123a0cfc0ed834b06c25c840a1958305e113ce01481fd0dd63c2c27942f1a6a62b142aa8d891b4e348c1ee854880f7064c19f81c5039e04d403d8333068a006c15182f080f701ec0474361828604d400f816106074fb461042f1825a073c0e28193009226a417883610605155654e882718e115268b991a9236e46cc2aa85aa870712c432142f18bd6587c63786f8852317ec5b6428183b61f5205fc0bf032704242a48109015a4ecc15b8eeb05020a441788ea5007e3c147718efd0aaa57244358499122e3bc40c997270f3e3b9a178c0ad27660adc7758383050256141a287f30ff21f4420c841d1e0a3b8c77e8ec71dce15543cf83bb0012365c5b18d9905e2350a148c28f015a4ecc15b82811d821fe43f9841b05224c4419f87cd1e0a3b8c77e8f011dca0d6c3cd87751af50a46147889717fe0a422a4c7f316e10e0e024838327663bac060809f1de2126c78042818692152457b8005042620043f9820d0ffa305446e858f0f16391c7969617050231722a4c2130fe608143fe85670ada163c3238248883f1a24370841e89b7060c43380d689b315442a490e2898355e433643d7814225621bdc5e70bde337a1aec01b06ba268217fc04b06ad0bee26c82ff09b50b5633d874c858308641eb837b04d10ae662c8c8e84971c9c72f41418406084447840d1842204fc42b80412839007e15c86c70d021bb409586ab0e321c741c1824b08020dac201801f01a22fa46c782c081a304ac15c86c70d021bb41c186ab01a20a9c38c91f50e3a092c1b583ff02810ae609582b92b36034400f82af0e3e03ac53942b9803e04ac16a86ab07061c7438c868100360bec26082b90ee6100c20082c18582057a17dc01f0256034415582d50d560e0c38f871d0e321a043c787731caa1f2c170849301cf569c0818962803f04ac06882af05aa1aac1c1871f0e3a1c64340801b01ce007c201970b0ce613d463285ca803f039c38c801b02561aac1c1897101a20aac38f868105f619cc12586c50d86161c5e397372e861e645b98c932b36042400f85768b0f006c340812b0d560bec33986c501a2092c38c838305560abc38f85872b361144945800d1c621744948941d14ca1bdc23c8a968b0f04ac06882af14bd0bee38c801b02561aac1c189711ca9039e38f97290e32006c09586ab070625c406882ab055e0b5438e868105f6100c339824b0d8a13d463285872e6e2dcc07394110b95039e29085cb2b361bdc07388e10c65039e0738a651e221c1200fc33d003d0bee38f97290e3204ac355838301a20aac38e868105f60b0420083b3067a1774125959b14710bee38f812b01a20abca08968c85835cfc2b840d18d021c7c16097290e3a4a74101871901a2137c17d82012816030c16a83830f1e1d443338a1b0b1a5c2c24847518d021c7c16097290e3a1c640958b9f0d560e0c00d86730dda226c3ca42fb8d8a1fac3f386ec81a304ac38f82c12e522e7c38e929d0406080416a86ab07061c64340801b0f1e319417d86c50dda284c30580d085f75d5c5d7965e858304ac5cf82d502561aac1c1871f0e3a1c64340801b05f6130415c82c10ee623a41b58e5514961a04228933685830e0c00d868102561aac26082b905f61c7c49986c705825cdc5b98a4b2b361144ac586f703062992160c38300361a0409586ab09820ae449986c70e3225c417d82d50e3e319416082b12b1640a403292911062080c32d801b0f3225cc592849085f71a0409583830e321c7400d86ab0d8a19cc201840105f61c7c26086ed12f203443a8815e8f2b0dac3e5834e81a3034452e87ea85f71b14228928b28221bb400785750c1e123216ac79500361c6409586ab05aa0e0c38f871d0d0213043768e5505721b14363877115ca) (ReplayFast.packedGroup 6 0x6c40d82eb013500962b18569003e5ca40d99581003e00920d9ca652b4e1d849a14025a18a15a4b94801f0ec2158c35586852b02562c945800f070e216c0128667059e1374af08b73154900962b49729003e006c342896f0e46581c532801f0ac615a494786ab051e1a141618025068e06cc11442c3856e2ab48628537067a1d54397937702de1f6a114c8230fde15a4947801f055a0a8c19a83470992060c1c0822914410ade4a681b308590aae04680472ad652dc0a383f10cae1a3c2468ea30bad0a7e046890a84eb06c459a8894849741fc0d891a8848f5354abc4245811a215a000c3bb0cf21e8435e83f5116622d443d886b0586000412d4243803e1f140b0421386aa00241a8420daa02276417d42058dfa540453c4193a6921334305850a82fb01fc0be417f986602cc64c416b88c62fd40924123a5ae57bc2fc960c820b01fc0408630817b02f41ca8be3071e2fda05ec9b9181d02360828ee50012064c782816b1cf60414772808d04261064102820d082e0cf477394912b1638840bf816d017a1d64091939124d23172091c6cb1c9a064c782816b011a081410694910245064e752816b1cf619f40828ee50836105c2a9819304da21b412588491df6564477180fb2aea452c0b38e21055e0eda0c9c08d2b16225a0b5d5bd01190416046838902d6064cac58104832702347608263048905ae0c9816b1cf5064e046958b1c42064c78283891d82106c1998af91dc61dd40b8835b17d505ae0c98f050eea046420d841704260234ac58205071205f4710816b1d8210645f58bf306b63b9c1968ee283270e240468ec10832106c20b81932b160cd47108af91dc605c41ad8be117be0d1c5e283dd1dcd064e04683891d82098c0c98243048b562c15842438712023410982052b1605f43ad41938712023476082630ade52dc158810595f21d6a046c1051dce3b0413184191002090c8fa8245056e3b041098419040a106c7638e4d1dc6064c1dd808d1cf6002476c8ee502fa38841ad816b17bd0916775849d09523bc4af28ef68487106420e8245015a064cabb82b7011a282c76084190836002476382431dc509165498eea84870eec772835b19e5048e092876f1cf504160828eeb1cf600f40918e4d056e0234ac28ee3068e00247638f051db227bc772867b0ab655ecace8e2082473bac05684a915263bdc38f8122820b064c72681051e02007c091ceeb0966127477e8ef10f961ac2082ceeb03262a42057c2f70b3616cc640402f8f621ef41744009820a091413a8243001200bc15582dd053e5604919816d0aa602c409190b1015e091a14fc455048a3b6416e95810385091eac082451db20b744d1424584860aac00482750cea091c3ce88668247091c15582dd077625ac8c440af8486091c0d88275001200bc15580fb048a0b74057884d024646241ac88472b6a0a7c91e916d0876024402b882a84eb04141a095812389091e0829581067246a2082c47700133b6419c83272b020b54004900b020a12d47c887e70936403a082c2d50672002476c8fdd0d7a560480583412032090c15584b1202a0b7441384a7096a126c8088f91201e012c082901327c24064805855b086e1ca47138245035a07540e58901108a2394430956f0d2a15ec22c8995201904160258ed900120ce4ac0900b05aa0d0425890151c4e0cfc123810527c1002616a824305563b6419c83410a8e3fecac086750f3a09d42ad8969001222040d68f890096126c9f08fe284eb1e7439480fb1fbe1e641dd82751c9220c480e8f93035a21fa2a3c2d52b02090c1558ed905ba0ce41938341067e151c2df86750f3a1d344b4957f2046079c2ac474d835a58647da45bf983e409a2a3c2d52b023b641a08547204e55fc25a8fa08a8f0b5415582430e5219d43ce85471252154c3a6454785aa560476c82dd048623944b585471f261e5c44d90208a8f12d424d8f9710b62cfc2df85471f350b56ac082ab1db20b741218339068240f480b902505aa3f9446e896912021e7c422903911ca25ac2ec885b167e16fc2a3903685ab0d0416e8ed9207a090cac090250ab60aac3948339202e0eec0578fc91f3e2264449804b109224a448082d5035a0fbc13a93e1206123760d681b12c323e7a44dcb3f0bb1220601a81b111d50aae76c832711020b74155931318cd2206193958108ee464a082c1d5013e173cad7835f0a3a199c082487f80964f82433c55302da00bc3b448319c3e3f2214fc29f24fd15662ac88310f3623ac8f5909105ce0492206c0fd0819213639493b0906300d4017803d1f25194e32983b6904f19d433d922882275ae408947fd8442341a057c1b1006a03ec39483bb015e048a089c11307e11fce41186ea8fd702240bd929c8fa3007c0b0476f83623b9a121c24305bb0aac0954243867e090c16e91032b0211ac88042dd867e090c4088fb708ee56048804243848612d419f957f2081090e121833f2afe5604824424384861dbc1a0833f21ce1f4416e8339064e1facac089570e1e43a425790fb14fa1fca3f5c33f0fd656047d647eb867e1facac087fd08f243ea3fec2430ede1f4416e8341067e439c19c83270fe61fe642d965926ad1fce775879d21a612dc43f83bb001243fc0d68e490a6e4e5c07a85cf2a724d2430f8623103a100a3f5c33f064e56048744243aafe)) (q (ReplayFast.packedGroup 6 0xac9d987210e3609a4099806d0422142c2708ab70e3e0a3c1c5801b0e1a138c2f281550f26030c30d81dd0c264eac766835f0136035cb3386b902b633d45738b83073a14fa0aac0490e421c6c134806d0422142c27086ad0716006c9d981550c4a188421d8a6e82ab1c8438d826900da084428584e10d5a4ecc55b871f071608240ee83172cce58349d981330e4201b438d82110a16138430880d702b62992099c37d06ee008a093c60f05b9036ea0e84de81af4bdc32f92f712b6166a06ac03b2d9a096a055c0d5026602ac004823127da049c06d86170c1a05e40aa83b1074e0ecc06f81a7067a05d40e680c9028e0e24038911901ae22ec86240d7968a348c06b8d08834f051c004835b095a199c4d24155824e02ac0ba81790462139c068950e82674fb42cc816081bf01040e583f081af13ec0de40ab846224fc06d80df024e035c04381a701561d9430b813302be1432099c0d51495035e09380db008202ac306800f0912069c3b280d501ae1cb438f847481af03542868a4a8157049c06d80d506ca02ac0078081008218349f680d702c211d206bcdbb091902ae1b2812701b6037c0d380d527da02aca0584690fe218cc26f95ad2bbe2a7a055c0db01be049c11881330302055400d802906ca056430681a727da18f49c082670e7e02ac06b84db055654143fb957113a50aae2948322815707741fe83c701564d24086426781b6037c0938087046204cc0c08155003600a430681a70e7e0ab431e93810c1a185c9f6823100360d4c1a681dd07fa1bd405593490af9037e00d800d002e055c0e8881481b7006c06f80db001a005c1aa40db824e08c423e80df01b6191c3f8801b022604cc0c0826702aa1904ab884e08267006c09981730585036e118801b0422017c06d898881bf08c4093817901be082c02f86c303c1037e09395f10d9a037c6b8921c838f006c040807f0585037e09381752e4608c432387f108fa57c427084d101021ad206ac127046252dc02381c70c2e543496f80d508fa1fc40ba84d109ae01fc06f82ab09c1135e1188127296e185c0e3804701aa006c36189da89a3006c26980650585071e09b95b0824f049c118813509ae4cfc2ac4127824e04d44c682310c8e1fc423e941d09c2382c0268b6a824f185c30681c702b6049c2c8974309e2135a0e3c1350c2e4f0c5b5933f04621562093c15b003608c426a85eb024e04cc0e38069139208ec2c786612e5d069e09a85f881ab006c118861725be04dc2fb80d50fda1fc40c181810082055c0aa878d0c82501c740847d18d6274a089c15b04620b0c478930881e70f4407941059aa61d246a991450226354c08284d1269e1432089c1051aa6351411c81131042191c0d385a31a95069e4098b4f0456352406684ef02b618640d384292dda230403888412aa203bc05a8c51038e2dac0fe8e30834f0e641c781a6822735146a48b4f1aa2044c2d183892dea352c0388f3689a3192c3968d450226168c1cc838f1a96069e64f87051a7d04166a98b4f0b7616d45ec8d4f04720d946a8880f0a0a1d6c6a2822b020a19145d585e51aaa1b5c3af871118a2247c493860d1236230c6a684290ef61dd43d141059aa616ec5ec85b51a9e0d9435a8d530b762f642d18d4b0b6a353c3ad83651aa2203c1d987811a8a056c2688239169e0aec79b8181010201fc08c879509a608641618189020a069c62896a91a9a17c44ea479582b6163425d84e08eb7354c2dd8bd90b6a353c1b28d51101e1d6c35a478182b608e426584cf150208623b7c5090dfa2084375475b904a2d3c1d793810f4e314420283f719d2087c6aa8d4101661b6430294288a5700a429587a48b6f16dc6f2474daa2230323a4c5bb17b11ca63e38005083d0d0613f8340822735146a88d4910e22d3a046c08d0225026e046809a86bf02341af46a5811a1a9237ac08d0f291b3604688828d9702343a442c1811a0b02279c08d09e50d76046835c8c670234319441f811a107a2d5c08d0b55172e04685ca87a302341e84581811a1602068c08d01a11ac604687c08d2b02344db446f811a11ba33ac08d0f0118c60468b2888cb023423245eb811a2cba2ebc08d139d0576046815c8b7f023460940e3811a038a0e8c08d03a10436046810c8b670234574459b811a2a6a2bec08d13e915be04688aa8477023411d4207811a081a2adc08d144915660468ad0839b02340e64547811a1b3227ac08d14c1132604687b6897302344bc4459811a294a22ac08d142910fe04687c2887702344df419b811a066a21cc08d112110de04685ea886b02342be41fd811a07f2216c08d09e9107604684b88837023421f4419811a506a20bc08d086910460468410880702342014401811a10021fdc08d07f50fc604683f087eb023494943bd811a0ef21c5c08d07150dae046836a862b023418a42eb811a0baa134c08d04d108660468218872b53ac29096aa870302340e28a63039e07f21add3d11c8d0d5609a8814808b01142f04347844a514a1a0d70915050cfe0079638864f10e419342fb85f610e451d42fb824a0bec51d4339826a035a0f2c6f5113a0794193c12505f729b463642f7a36a41f425a91a885d3023444394ec85bb2d5c28542d58dfe1fca161c08d046220ba114c6852711036604688230dfe4a848fe80d912b106ce04686ab003e) (q (ReplayFast.packedGroup 6 0x324432d41ef8812084c1b7856f02565c820f6c1d9050107a62b79514834f1a0c200867283472d3403b8bd2806f49e469e402d933a2dd2009c0130346388a009c01300ca00dc016872505263bcc24c849b1dfe090c781401380263bba0d1c477006f00dc776419b803e553a0aac01b14d102fe13c80bf29da066ca7040d780361aa202cc72902c1004e02c8013174a11ac00980371d860b7446488cf01ae3f6202cc03708d611c47144037805a1a3c95380139c9e004c25a80370e4a004c016805904cd00de01b8e4f002612d424e802d04863daa01bc0131c9e12742598f66804b086c3f78154802700b4776803703461a3c317862d089a5604338928d0ad20034007801303d21b44b8c90c5004a069c240857f1a2608242c741e9805a3bb4347803703461134ac086712ad615a4946800f00264a3c7278629091a122caa485a103d24314567898d14ed07a61b1869f0eaa4dda009ceed251a004c007802d0d1e11342b486712b0200dc0d1928f0c5a18a43578d710d3a1a7c24686752412552456383631a4e0e840f786270816161a0d1d28d003e004c20f81a2806f3bb472781ed1de600b49478e7d005a07ec2a180370a6e158c2508f770a36239c46784a32e723dfc76f871f03d107ee01695ab005a15a425085c283db00b4776868f251e393c2a19581089a19c429b81fb094218ac7478f331d6607b47b241fb8c563aec74d8f3903da3dda0aac7ed072904ce341872107161aca04fc4cb00ca04ca049c2a901110246306819f046a078202cc6c50e52024a01bd5ab005b00b472793b31e0e00dc02c80912e81016602c809188ee027a02cc037005a0244783862b0c52396c7a78f4b0f36016447d815480b300b472d8f0701223d3c01b8f4b0f3618ac314805902ab0f5c30340599e0e02447a780371e96127c7a0802d1cb6027c47f88fd10de24b402c807b0d2e07640aa40599e0e20a439280911e9e00dc7a5849f1e821e6c04f862f0c5618a474380591e7a132c2bc8dbf1b7a1bdc6e140598c5e18b402c845c813f00dc0168091013e396c7a78f4b1c52127c2ee8f408337018402f8592813f07ec01b81fd1c76024401b8f7f0e4a126c7b3809f15ae066a0fec725012212c471e846b1ebe2fec24c8f6a83f700dc01680911cda12c473441559e5e3aaa06bc09f013a035a01bceed006e05520e6c4cb05261754285863f03f9055623b8e22806f00dc39280410b56055423581cd1eaa39040ad85be839b024424d8f0282ab16ac9f186330156133c28540378e4a00b40488e6d1cb6126c73084771c2a11ac5fd8e5c805b00b40488443006e12dc2e14037805a3c1c0488443006e12d42e64037806e0d9c32884a3077d00de25a85cd096e170c01b856b0fca1e3cac084c2806f12d42e6853d0a3223b443795832582130a016c02d096a00b41558eed006e096c0aa81cd04e23d74ac584711c75073625b802c82ab12dc7b341518aca56c201bceed055605540168f07006e3d9428c88ed10de12dc7b395b32b023a3c0a88eb2806f3bb41558155005a3c1c13881cd006e4f0c0fd850b0906096415295bd0ae90a9631686290c220c5a12cc50b0c9e4f0cba189c30cea112c38b41fb84e207eca8d87ef043507ee04886f7005a18bc31681fb1b961b7468941fb8c5a14240f781fb17161b5c5c341fb8c5a02d464186d718fd07be3068235160e3c5201bc62f0c5618b431480371be237142848df30db6349201bc2710c5e18ac1aa803703de5d0c60241ef8c5609c41aa84b72b0202b428481ef2b661634ba1820918122c7c41a80b5175107be3f4862b03de07ec3ee8f772aae3aec28c8c1b163e23b49a6974a806f00dc25b82a4806f5604393851911da21bc2c6858b04021fbc3b686472b660af47398e8b006e09647d782dd1d060a3c7e38e74857b1464476886f02a23abc238958b1c390a9615e8f771eb656cc16e8e970b163b140b6816f0eda38dc1528f26839b560446688cb10de20b428c84b7039a3ddc0a895b31d2d0d5631586291c0a5d0ca9b431798fa02d45c242ab894600b212dc55d278505567838537055605542a78e2d2b623d2a0aac537005a3c1c0aa854f062e56cc08584a31e82173c07f825b0a5e4d2439c873d0832519c31e8c20862f14dc2a7855327863a1a0aac3170a9e055218bc53727850b76317862d16a90aae2a58f06805b02441558f4f05ba02441558f4f062e00b42388f5e862f024478385530a963a7cad98f7e805b02441558f4f04e23dac01682dd9c7a1a1404882ab2ad63d3a016c09105563d3c0488685005a3c1c31584a1089a11447bf8e9f0aba05b42068f7a855b1594baa42ab812212747b5826788d63d7c5fd84771c79096e2658dd115c603fa0e6ceb31d76194475c40d79daa5ce47a040918122073406b8c9108b60efc24e85cc8123073406b8f070c56024412d8c91077e12842e1970b282256041b38537003e130c0f692d107a5096e648845a81230244add8e4481231a2c317862b2b0211443f28e8f1ce61c7cae285d1012219f464486b9051e39e423f82d7174223420e6c6c5003e59d20d3c62f0c5618a468a85091a59066e2358f5c82ab14f47a440d7803e058406193ed01ae4bbca5341338a1610f431e819a81af1fa431581ef03f61f743148d2d171a0ea4701409bae324f440028e470d06461c358406d8092) (ReplayFast.packedGroup 6 0x4061403180625a1a04cc2a9173e007c04c90c517ca562c23a4099ab162e7c356801f0d56006c02085dd018603ac71a8fe1018226ac592966701324a2421c87891d02057a0d9c723260619a20d5c54f1011035606a82a30d5a0aa400f81ab08a22bc20d5c1ab03661ab4b8182a902be3cdcb0641b3abde06ae35697030552007c09e8a6512c610cc2d08451192a1ebc8d041378472199206ac0c30d5a5c0c355813703b657c406a4137838a073c024801b026e06ac8fd8165047506ae5ba806b2b8504de0e781c5086e006c79081370dfe0fea09bc0491e420a3478c8bad005104a627d8347108655ca04dc01f0252060c09b8683000a0c4c0d5949d0d621a6c3fa8759296e206c2ad809b156e01fc040834d00022b240149207018625340d986d30592106ca4292d683671b440538485058208e428541ab8252060c00f81370eb21a0c189881b000a0bac35881a71ace1a742178110826f0c4c263813703663232094c01f062604d409c813d025206ec2638a0d14d62dec0d58687140906ee094813d027204d400f8313000a1a0c3a98337176606ac3fa949d0d361dcc0ad81bb08a6008c03f817714d20f442c086d2837704f404d41ab903608fc13481b30f0a114c0118177028e06ac1ae413786a2131c5068b7b274103f66d485b51b59035608881372a49034600d896e80970bbc15d87068003012c9f6875900023082033d0c921ca0b8c86c4001838e012c3a98409037608c409a8001069a034406a806709b62f9a06ac13504621024a4e974d115e00549b784110d9601043358063070903462048135000208c40e3804b0f8a5d349b7804104890006025801b083e012c19595ed074e271c09a823102ce071c3ac8409037604340d680d10f7a5d34457819908221cd40008ea11e46197c9b584d481a3012c19595ed138e04d41188167038e1d6420481bb035a0344212949d115e13d45208001acce072c06a912d236247848cb800122f50356b3381d501aa4324891911301fa447a0ead0e5236a466c8bf80fd8a820eec68040d58cf2035486a90d90002434206ac0fd01a9072e89791df23ca45f48d981f5233103460e383a7021a08c49f681bb0812012c3ac832b2bda072c3d883bd01a20fd495695772cce16520e3c04b0eb210240dd93ed038e08c409a8943275a2554b0641c7809610240868089038e1f140f38343011d071e0258409037625349f696948377043428a804a821b012c3ac810c8027004c20a41a1802620ca08fd0c503b2599a086d3ed021a308208ec54308e904362048999026a043402587c90462075c0ef811e821b04241d9810d1db2060a086c10904620ecc033804b0f7a1ec41c58683039638d400d810d0e6e2f9c19186731fc20b1c02085d6821b012c3e4834c809b01348ed84a523c9013602691bd09564702026c4a71545012e086804b026a186c181404b838e013402584090342097cafe81c7021a186c02681a12b06012c12e93ed023a1efc28986691c162a7a08ec11d009601340d0825f0812071c086861b0c264fb40dd87cf0f061d0422f41bbabba1524088411d838e043430d804d0342560c2048213009609740dd9679023a1b149aa849083774ca4086861b009a0684ac1840904261cac8f181bb0f9e106c1e68e35128602f4b1641c7809601340d0810d0c36159a0d0c40906ad0436071972080d320dc9e5404d8812013400481a1129a01a40f3861b00964fb408641a1809a01a40f3801f0b95047e0e385ea809b047c03484090426012c1d281d5009a068408e830083ab4fb40258b4100960ecc03493ed2d4906860268fe1256e2f9a08fc01f1036012c00d81a1023e36ba0ddc7872b2904361d994b481c7007c432408380c25382034c04b27da0ecc4fd4067ada2056402085be8097019c025840906720eb4033c12b00ce10240258009129a04d40a193ed2969019e00483890096102499493ed03ce084c2f2861b0e56019c034894d15924f0c27191e315cd01a600f80678812084c02581e70e5600249f68793035a019c6488b950219019e20482130096079c395800927da1e4c0d6894d09fa4d54086404b88124fb43c981ad00ce01a402680490096084c0718ac12e425acc0e581d50e56478c31882331b762f9c72994d50a1e020c08640e380ce01a400884090092084c9d0846f141901a6033840900d2038c10981bb03aa07b400f881b08122f542638a6b06d60bac3528be683db102407182130376186c03480090712019c99493ed023a17941098fe12cce2f9c27e92b70cba2b9a0ddc40901c6084c034800900ce5c840dd811d9fc204745f341bb903638d44cf410da25643843eb91dc81c701a40a181ed17fe32449c8968c80d301a409a83ac80d3019c204821306ae4c44b908bd512d607549ac8069021a1b2c40d823280d310241ab93112e4208442df40678812006c0f7820b040608440fd806900ce16fc0f14067813210240ed8a630376019c4d3406983f607bc04c82030416102400d806903b604b419489a9037627240714069874e00240fd81ef0132080c105840900364fb4109831d03c60dc418d86130c3600a403494e683f707bc101820b08124ca49f680410092012c324821303c60d5c395861b161d07be20481ef03f6012417f41fb803603ac0f783ad02b20b0a0f7c1ef03b601240f68b771c16))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c34e813080434ecc03686850d5e1a7c08d958b251a014c15880512a06084c008800f0d3a14a46b8801b059e0084051849482371a1403686af0d3a1a7c2948d712c864ecc08d95bd2b024a2c0e5850d16b6084ca81800f00220b3c010848d09c20844ac98a1f18e904c6184821118ea5c6c4a68c1500a60d0437c8131063e084a0fec01f2ccd05ee15c8cad191d05668e190db232644947e7907e81c345942359162808b01b437f88d3003e0114ac588f7153d0116005895700da4f44b8c86ff11a623dc0a38721008a002c004808902f2007ca9e8a1b06125354976971504d2085496e81a5056e123c08e4045801601b404486ff11a6562c00f80450e4223dcb8c80e128ce3c8414587f51316535456e40e18e4201b4044817b0dfe234c7188bfb0caa1ea40708285079e1a92022c00b00da022437f89e9003e1d840fe400b80da01143f7872102b2023c005815b03fb164452c902880171bfc036808f11a6061c0ac80451036208c3f7801f00362aa434f90ef0e1e002c52d81fd129a399cb3341fd808a2084ad3415980da0eb2022c6ff00da056402286872b022ff20acc06d0dfe05640ef80430bc105660ac835300da1bfc34181fd01124e244b6830883fb1a0c0c0806d17f90606ac581de82b301b40ac808f00da2aac04441598dfe01b40ef8147011217840ac9719008606041018931279a0de413483cb05a104ce036813283f708a40fd8653011d07ee469866283eb18145458f4c83df3d8411b808883db082c10741e993ce0a120efc06d011d075eb258bc1073632f20eac19f0431072eac0871c83771ec43de82688367063415a83c081d3032c1328767114622844208877111a03a414c82d705e906868e187df2375061e76c808e82c708dc0ac8e8482bf1554691415d88ea196454f414d8bf6334a097c50b0112051c05594ec821b4ecc5b540ff8ae2100c29a40db89b2153486d40d994320b4205cc06d01b62eec044801f2e324f4407f814d017259141db810d1046007ca92801b14ca2dac342896f097226cc9d980d913350436532969108e21cea05cc089177603fc0a6801f2a4a1a7460c86b3030e1a0c2398261017243b41db952b01862bc453240b99842549419483250af215dc523858501720426269856f018503fe61093890d0a1a0c00f80890212043493f865514ca2bc4035969d01fe023a086d3890d0a02245b54109aa4a0a1c439964526b903fe19e833b15e9036e03680090759035602f84e08173119cb1b816303d1009e01380da813f1cb4410958b276656f4ac08d67089a4a2c232855d0ad2017602e8471224e473c8e681ef21b902660d088b8812b003c00b83d1010901b6356801f0d56006c5cf810900da025406a845107862a7c23a809f0172075439094d5158e02640dd80ff2e86299204cc095021209240af4095812a0ecc04c40b980da04245cf801f0a162dcc3b08a9f0fb24a340068e310efd027e036801f0e361bf454f8495067e4a3204cc1090d5a1aac00d8c212a4a04340848c21012a0a9c157806d173e007c04f928d001e02e439084952412026205cc1091842025404f82a7055e01b45cf801f0e46142ca6a8099984214dc9338a65129a43145568aef145205b41dc8ad313ee02c419e8808812b025408486ad0d56006c04c9525017204363fd896f0dfa578a05cc09900da04245cf801f14ca431439780b90dd612543ec8823020e2b1c6038b1881732e7c036801f0132042453290c5012a027c946800f129a53945568011001a562c13992670562549429b86ad0d560a3c00d87210a1612e413485030ea21dc417882c7083627dc07d812106a6211c2b4886b0ffe5a143f1409f80da04245cf86ad003e1aac54f84750e4210ec9bb8ace8133025403681090d5a007c355801b0306562c040807f01320f0c54f84750e421c6c285809f087619cc2a38485148600a429295a6812b0424610818301325832036c0c3021201b4610815f02b608c409a809480db05747bc810902ba549435692a7003e030c086806d07b607740ec804d0af215cc37280b9067a138c290962904e61d3c4a3829125d501b600d80c301d62e7c35692a702ba0424532801f2cce02740978fe12a4a06ccba681650c22216c334850b00da081c0e541b38036030c0758b9f0d5a4a9c0ae810914ca007cb33809d025e38d4a9281b30d56148c33993770d9e19a4390850b04d21dc40e5841b058e2e4c011832b0aee160c5b541cb85960d3415394d482bb581c08482af017e026406182310bee569a084c6ad003e20840ae92a703661c8c2d0810901860eac0eb4109803e1ab40ae92a70b4207b408480eb01322c120aec1ed10422e7c00f86ab0b42077c54f847518461c6c31f85d5087a09a40fa82af02ba182424484870a3a3f6c333866507ea1dca0aec15f2bde072c2e7815c83eb007c0ef847500361aac0f68a9f03aa2daa0efc01f0b4207b45cf86ad2b164a3422893c30ad21574006800f0c1238c4244805d03be2a342389127239e07be840878f239107b6410801f2e524f5c28480c30786562c946800d1c6207b40f78ff708e2472a0f7c4b7146d07b67fc81df88e247320ebc0ab2bdd075616982930996003400c81630a16175431f823a83971aacaf7960d02be3cdc51a9742838f05b412a41bb8cce26c20d9c01f0fe21c6c37e81b28183) (ReplayFast.packedGroup 6 0x6b4061821719ca2cec05981f919ba040c10ecbbf011227947c54217967608ac4fe88c101660fa4302821589f64bf20fccc9b042a18e410b8b6519ca30d459d81f9027704ec7a381f30b8a241210bcc9b042a30d42fe821719c2085461a863916762b0c05989c51ca232ec46389e5177d086e3c2860f103d085e59d84ff1936085461a85fd138a32ec31c934f1775085610a8cbb19362cec0008ce507d609aa10ac215076258d210ad35319360f6c1fc8407196233943be8b3b041308b427f941683f313fc59d41b599ca32ec61a8ce109f23d340d9c8bf1242115a0d8c987177905ce5888c7318f50546289800281ab035441c4061904252dc331808900c24dfc2b58d668257003c00141218d1611343218b9482375d0c3b941158eb2050c204821281df1bcc28080cb127603bc4208925043a1c544078db881f7431c16b918c81ef144407a403d807a0f0a07acb73000503ce1048022807b2a7c01e847481cb442c88085532499020e0b98082806b2b3482c80352195035698688a9036502fe3628099803e1ba2042c4e3172a5cdc5b940419026203c686403d820e1b442d9403b8d060142003c06501a9000e001958b1fe6001c8ee868f08e2086a001c08521c25a34001816702de022415791a2803307845254003a37a00ec895867f2d1a02145c7800723ba438400182af06560cf48ca91af01f63184525826f2109000e01d912b000e4774341968d010a43848de803d171e468c00c88470242399400180f501f6475c8ca8331235e06d40d891d9210a3ea40208115088100664358805051e0064526403b9db25a32003c03b000e46f423b8ff314960abc137807d82562a7a01dc007237a02fc895867d010a438401d855323461dd40b784771fe601f413681f910da21ac525884911de245c72097310c9a15ec1f687130b7901f605f8007237a11dc7f9828f149a08f4022869f174a4d6c54f4007ab16021487080f3234605bc3ba80bf225619f401d85531dea3fcc5178007179601f40fc886d10d603e407b822b2766212448b90850006193407280991e9903ce04290e1017e44ac079828f04da21b4424958b1fe6046c8a591af01f60852079c0f3232a0c948d7811b2b163fca08dc08521c202fc895855302da4ecc13a908481e702fc895808521c203ec079884710d609b4495958b27661a1413087d9003e4e1a079c08521c202fc8958553229639644bd8ff2817f284405f82a122cd02fe04290e1017e00f401a91bd0d26421205fc08521c200248d1816f0eea1adc8ca832d235e046c8ec80bf1fe6054473291d7230a03ca0a8c08521c200248d18775017e3fcc2a98849125a19343ce91db2d5a03ce4088a4a817f01c4508408582a20214408958b149d021604291d7017e14ec29c8233237902fe04291d72256085c8d180bf23ba1c9c33e877501e61d2c7f9892f0086562c43791bd100a292c14796b8817f1a0c05f91bd08d6086a05fc0bf23b215b43419754846756cc8ec421b83c2471a05fd5bd2d1a56f42f280be842f09040a8d5bd2d1503ce33e87752ada2f2a042c0f323b202148ed84b102a246f2042c681010a0904156968a810b0544340808480b3007c02c40f3842e1a045f7821b010b006cb468a4b0086019481480851bc212ec079929084372fbc8de824108ee3fca10bc561042e56c48de4217888e1c2cadc8a9e817f02fc3514215864a4652108c68703c100be0178a44841f02d405b8124841b1b242d68c6883ff1efc3da8681004d00660319387008a504a008c0110d061a7c0284011803207fc387953d051e004486b80f52242469c33e82732ae9004629b8011089e2b6a104c00b2825081e6ef818f12f9072e27f8de4830308ac06689cd285d05361ed8212806700fc0194091807a00ec95940258c12009202dc65f0cae0142015c15b28f1009e1c58050801f009c0078180804f072c007c68527661144226928b001e009c07180510cbe5c0c5ad85130a1a00acac082cf218a5bcc0a68217016a0492015c0510cbe024441a848d041610aa013c0e32b021a1422893b3004e150c19e82b6804f008434280510e420e2c945832500da1a74b8180e30056003cac0956b08a24ecca7290c5004e2ccc7de8ff91f4e3e2c7fd8fd31fde3f9c7eb89f900b5009e342844d2b02114401341e18d3a01420e5d5810d0a55acb65414d8d0a014434e908108e2562c7c5413188d6420208dc553036a1e7c59540a394c6078204fc37b029a336202ed48319be180466240538bb62ac2028c6b300da1aba013c06d2b164ecc9338c190d0a1acc34d94670d324e243739719269e14dc0b3802100360144029855d011e007c329872d004e0c942608a27155a202466682cd0b8e0ee4058405380a201b434286b30d365c6460c80212e461dfcb9193b30d361a64342805309921bb2029c7d9218a08345b940518d0a01b4359869b27125c6460c802127661c7c390838b00a2359c3bf83c921890146036871f1832562c2ae805d251900869d9868500420144036801f0d664cd460c894d0d36519c04f95a680a3008434286b50d5e5bcc34f80512b16254a028d285296e0ac2010c6850042007c42f4021a7661a14010870d00da562c99a9389129a2ccc7fd8ff91f7a3fac7c592c110d2246436f86bb0d7a3fc45f28fd680434ecc34296430d6a1abc6b885290042)) (q (ReplayFast.packedGroup 6 0x45406a802502062edc2d180ba822b330c08180d5177103a604f8c310bca03549ba8b9c81ab16ec05d409f8bfa58242fa80bb0057045453385e50b6a333459b809f14aa2944618852128a200ac66f8223016a4a7caa486a70ff6082c6578c97070e0f8c1858ca101960354a37409f822a33342f280e90002027a08ac103015603f605d85a301fa17c42f78c3681fb03f43028c2d004a30ba07eccd9004a3342078d33b15e604da06fc8f327fd033640586f129e103262da80ba81471814a2283ed2959014e38c85bb00a5006654c80188093028c15380491c1601ec05181d903b6073c000806d02c24ecc1a18329028604b406486470fe249b437c95772cce2b140af40c983b200140ed81c5039e04d402494b513e6047c04e84f28147076c0518ea91601028e06481cf038a04d40ec800503b601241db8a490652050c53180a3086e2c4c75e87ef0a624f5c58740c983b2027403d80c903fa2b04b3340c9839e032409a81d903b61ad4af8872108620edc051931a8193050c09a92651841028e0ec8005039e3c840b28411070100667ce8a95207100561d983a700120ec41c481350462006406f814d00e205d46468015028e032405185a90b6a05f40668d871b02527c20792e906461794460811501d224246cd95411b2503361d88231026a0ecc00a8c8d074e03346d28b69293e0c8c08a8db907ca1df410440cd826a0e9c11883b3259e00546468389081e17940668b81293e0c8c08a8b9b0bd22e44074c19f005503361d9838925d22304420840f0bca051c1188135002a01c441f885901da02b40f3833d0302041406684472631028e09a823100e200540a380c9259e02ac05180bb172e36cc6ca822b07ba1084460884111ae23146e994d51ab1028e09a823100e200540a380c9191a02ac2d780a3196e36846bf8d63293e0c8c08a95d31b6a03a40c481951b62184401540e981562acc5b380f1053a03a443c40f18efa0f9407e887501e20a6a07ec83d115a4f5407640f184a2094c3be83e50ec6227c49a87770e8a03c40d783c501d222c2078c30f029e3c72051c5af026a08c40388015028e032496780ab014603c45be40a3902608c409a8015191a01c4055949f06460454051817b19be2cdc4eb8caf084606f447188b903e6032c65f88a9078a32841598294814704544098147002a01c400d80f113222d6449b8b6117321d8c211877d117a22e40f88875126a22a41878311053a0a6c3bb825304a21d0c109829f035e0f14a128189171a0c5430880a281e308ac68388c101d3210405b80ec819302ac1188ccd01fa056407485a302ce36a46c588bd118222e442583dd10ea210445480c9053a03b410c82d7033e50946f840e9815637e46d98d771b2a08ac07483dd1ab2108445e88c1113e21043b380f104c60606064870281fb04442ce85b501fa35cc6c6817d17124ba41ee883f118203240f981f7121208641b4819f061a37d408a87ba829b04d405582312aa24cfc666814d0b3a16d407e80d3081e38042f2893c829b04440ac8079016e03b441e86ef113e22fc0b38df91b6635dc11587ad29a21084706830d0eb205320b3c5a31b5208ac68340df826a02ac11880df2aa213ec27b8159972e168c5c240df87120ec41d98009074e006409a80ab0462005406f8b72819b05d420e80cc81bf11cc27183b3074e2a14a5080cd8012562cb79801f1439006609a80ab0462059cb0695a70a6e527cacf92cf191a00541918115019a138c27e957908e6118447b866302b21a0400c40cd81565834ad3959f00e2056c11880df168e34dc6858d03037a13a41f0877d03e6033406588b91a2e33b445492e10529037e3e985b51a1e2d2c69e8a7f25d65bb42f480c903aa34c200ac01501be543a07dc2df01f60b64172907282fb08bc1168b6882af02ac061410f80da081201fc15702f900e60878180806b00e401a4031807e00c20c3c009030d085e337824c83f3014c64241b595421ad20d9c6830d6106062c289852dcd04a63f686ea81f30afc24440bb8d6a326c0948c35017606040fc8cdd2e0e2cec651821f09f651bc065883b10a2221446a891b0366059c0da8ce50dba0fbc30282ed2ae61eac0e08a01097e19ec07c9574836b06cc46381808367326c0948c350176030c10e4129993607e466e8181104a02ac9f68bbf19ca1b740d98ce12e0e2cec65180b7019604a496f8cc883671c3435a4181842e32ec0c08ce1102e07e466e81b327da30d4110822724f623040da85e5047506d611381f919ba06cc9f68c35036a08dc66486030892489ca0895ab0fa9089e0fc8cdd03664fb4b5141b3997633940d983eb193506d60c08217197633840fc8cdd07b608cc664823d19ca06d40558bbf044e1b5c30087e12cdd08f61ed82171976060467081f919ba4fb461a93f51182180c11dc9eb167508ce1ed8233046f32ec0c08ce103f233749f68c3527ea23044208103177e085c59d89e5161508ce1ed81b3842e32ec0c08ce1102e07e466e8ce5036a02ac5df8227036649ea10bc18109f233820c0c1f919ba060461a93ed19ca02ac5df8cbb167608ac64d86dd016e0fac4fe95091182335c4208f1b09c627940764181993632ec1198cc90c06085c6728b3b03f2337427d818119821424001418181660fa40fc8cdd136a06047448cd708f632c430593f68467) (q (ReplayFast.packedGroup 6 0x53547ed805b059d01fe06f89390156030c071958b00fe2d6c18294d5124501fe06f80ab018608e421980f91db2038c00d958b153e58b423a84e30d6a14342678ac7010201fc22a81250026025405385f90cca200c0fc80c719d503e676c80e301be562c9f680c301f21ad428682a929aa03f408184750f022b1c96b40fd81f21ad4154850d29aa3f6c06f93ed01863b64071958b00b60b3c8628aed078503e606f93ed0186038cac58a9e81bf2e540a840c987060682015c0bb005616bc663402b8056032466d40dd8bfe04ea015c02b01be03740d880f881bb185c30a80dc81f3037c0448ff681bf02ac08180dd9866037c65c8b39043e058445280dd23c9037e0d68b39002605fc05d80df2c36338c40380c302c2229401589ed218e182466a40f5880a4cc206fccc70b5e02ea06ec6150c12338c66a83ed01ba23d4251950881bb037c7a640bd920e02f4a0f806d032102f605e8977003606441c480dd01ea253c07c876b026a08c401f896d0226044207cc507102e08ac0598f5907d2547c4e888c100e207cc42a9271037103d606e80bd12ee241c055876b01df3d6445f89210db6140438840dd81de03744a740ef92ee141448386db017a25dc48380ab0ed602cc1c48711124a210407680711e6e58c206ec5b51b49031e10f80b501dd016607a802100b2016c03693cb2a02137433680a9183200ec19d898280b301b402c83b7064a000c5b980571445016641186e101e9015e03693a5021d008600f806b0186008400783c300ae11d417b8059265e142430a8609064e10f407c405980d6030c004801f022a00840078059078611d40e680c7240209045b540c7898e1dfa02bc06b0186002400f81150042003c02c83c30e42015c5198509018e149c23a40c78186188c997847505ee27640f240a580da007c0a3807d80b601be2458474804301ac061801f00da00849e1805907862bfc312968d10421faa010c02100d6030c036807c804301ac0618009003e56f415b8569004101ae0358009003e045453286bf2bdd01ae004801f022a01ac0ad80ab2b4d01ae1d389c1046201ac2088fd900d701b4ac581350462002402c93d10959015e03680090dfe27a400f804500d601bc39080c700ae522448a92a10452016405289c1076d029648a837504d2029410c823106da07441e1405780de1c8402286ff00da015c8fe8229074649fc5b5405780d6011400f82ef001203747f591b5224641f407e8359020226048b08faf00ae065c13b4101808a01b41148a3a81fb01b402286ff01f9037602286ff00da037407ec65324fe07ec5b540dd818e01bc39086ff01ba03f41b882690d9e0f2cb8a40fd81ba4a84105806b003e1bfc4f4806d13c2550c3fa863507aa0164506832681bb031c037806b003e0114036822916d656d423a40c7808a1bfc0368305060e4f2c11480dd160901be004801f022a000cb58876110ba55e403695012796535426e93150ff101ae03780c700d64f2a063c87d0dfe27a409f80c70e42002400f8115008a1bfc4f4806d018603ac00084d5098a38c41b685910d06116435f931a818f1bfc182806b80b601aa037c009003e045400187612d6221741238009003e5ac43b0885d0006045407e80c700dd03f6004801f2d621d8442e8003022a01ac037d3cb2af101ae036806b29aa4a8403780dd11ee0432063c09d05fa031c36386cf0da2045407e84dd00061d8442e957880d701ac04e82fd0d3e01b400d8ea1023a0404061926d034e084a08ec00d050654541629489076d04564a6966700b6394c37f89e91d4202740368045018604fca44819d09aa0edcb018abb034a1a0cb8140fd80da1c8413480eb121d0166341805901fa206c08a87b1004d0456004833d06860ada07ec32b0d06016419e834300120adc2af8a9f0e421c6c2be853701fa449486d907f049606dc71291c281fb016408e80fd039a04c207ec4470952000c07e95c504861b14a3f40fd801212d4898867f067a0cac1a191b5233643942a88960814b1b3c05240e98a662dd206ac58911f1033e6f18172813f1a6c0cd40699f26315c7cc40138026523c5e74013813e004c0348d1e8027033c0098d0d01aa040c69d80ab024a2d242719723041e182464340cf969203540818d3b1a72201c055801318f2343444488c1024a18144f54013969203540558125043e040c69d809f1a52192c9ec84e3041e34bc0c7813d02c633ec2098153019e004c68c873f19dd0356ae38d32817f28f4585409fa91e2f3c5a4809f1a6602ac09280bf1a3e040c0128d3b1a5e0354686820f11e9035605f8d1f291e2f3c0ad813d076a1ad205fc5af1a71027e31c84fd02a101a62cb8d2880bb545c547402b80d2000403485e50056017404f80d50c0202ac5e08b3d033e08d4b4f8089089202fa06ac0690056017405580d5176902fe03b8fec813f00ac04f8ccb0bda336204fc6010bde330a015c09f017600ac5dd409f8d6a1d1c034c09f00d203f455e409f80d217246158605199501a608f80e9013e04542f28a550c063314b5080c300d21e1450b81370dc61c7c09680bf09da085c4c994c8826f1e14581412d8e3e000a034cc97196e2cdc05a8cdb0db6205c91d89e3211632fc0348ca0823f03a404f811514aa180c10d8cc4822b17940748603022a02ec2dd93751769045607486030be2) (ReplayFast.packedGroup 6 0x2ce00d89a08163006c4af4029803600a2053d19f224a0a5c7f6408d8d065b2a041c01f0119018e01e8061014e08c453a403d814e007c0368ed92b1602c4041870f00c61a7c87781ef010e00ec0218035137608c401e90c4810702c402d806d028e3b64030801f014a020c86240b180da0522053c06d011102965b9850b00050186030806d0e5a0222030c06d028e0184284812f00fb007c03e409ba9aa03da048c7f7025102362718120811700245784083a9aa0b3a020c8170082343a028c68500a101ae0b690d680a75afc0a084de800b020cb79800500121a0c028869d1e1a0cf407180530eb22824af74053867a008435a83af000a1a0c028806b0d3a3c34029846c800b0cf4002808d001e022a046c68300a21a6402d81b30ad22912045c08b0d06014434e8a650d42258a045c06b067a0024071894d0116599a041c33d004101ae19e806b0002151434180510d3a3c341a1833d01064ecc06f82351642185c0cc974d0f163a02041c343067a079c2b48b6a80f30244865406591b617040858556806b007c0368065006a206c9c486850e4601b4144968c80eb2fdc5f883df174d0196032803500da4f4403c80d100021a1403a801f00f200d437d803b15fe01b49e880d10d0a019414f802280f3007c01a974480eb0ba4b464065803e00d440d96b1004e1a1454f4035818201b401a800b00ca1a7ca0c808e80cb003c01a80a30e3e002c02d806d0046051c16790c50112323403a871b27a2206c04d807904d20e2c3e68065020604f48c7850b12da222c52b4065824602240a380d70106010c0bb832f00ca02341bf811a814701b40c3409781ce4b5a01ac075001e016c000871f0e36206c036802107fe0c9419d8405223201e4134838b0f9a028c01a81250a1218545fa80a5223500d640d87cd0bca002488c80350cee0e2400084e30f26025c39885770a16028c53295a7074e4bc42c181e9081e049c53880e0814700245788a2712ae036204bcae72c4e2c6c3608aad10121da483c40798f720f0a03ac1330f66008409987b300da1a0c9c4800f17fa06d4646809a80e7031c01580a718ee2dfc6f580791bda201c04b8763072603346ec80d31b4601d41f68f4d117a2304064889f126a2154a688d1f0166028c66781c100e602c43bb40d3819a37646f580d30b4e3032069c0d301fa033603c8ded01ba03346068deb00f237b440380a718ee2dfc11c80d31b4603241f68f4d1182215405a83f3038207cc08c940f00e25542069c0a718ee2dfc41285f32812277c7548d8500260f6c2f2818d0166034a066c0a718ee2dfc05a85b7014e31dc03c8ded00260fbc063802b00ea368c04b8deb16fe087c3258ea909c617947e092fd1076228c42894db296206fc1868d850312188c1fb95e8812f37ac063802b1ada025c60680751b460e8c2dc84331bc9025e6b680791bda2dfc0538c77019a347c0598605014e31dc04b8d85031a01e46f683e7074e37ac5bf821f037e213c4549545061a50d495f87ef1bb2167c0758de4819b35b41d38deb00f237b440380a718ee2dfc6d183ed1e9a230442a80c901b60fcc0e081f30232503c06e807115d50326053860518ed01e606688c71b4637ac06480a718ee031c01583990ffa23044208b7f00f22c2a064c4e301922eac6f240cd818e00ac60680751b461014063802b00ea368c6f585b9265e3792063c0a718ee2dfc00980c707de03b40668de481db03b460680a718ee004c06383ef1bd62dfc05994731b460e6c05180f903e9028e5bf8da31222230442080a718ee087c5d881f3014503e6076816d181903b606380dd01da51546d140ed818e029c63b8605018e2dfc00989111182029c63b83ef0166085206ec0a718ee004c5bf8de501da0372063cdeb014e31dc5bf80131bda1d344638da307d2204c44488c11212031c6f285fd1bca2dfc0538c77043e03b431d40c7a6ea029c63b8b7f0bca182c10340a796fe03e40008ded018e368c115880d2a22303405580a71bca179431d890d118627f468f40fd9bca16746ec40f989f62dfa053c0a7018e368a053c0ab1bca2dfc116881909fe029c6ef85e70c76243446180011bda109c68f40a78156379409a8231033e078c07c80a71bd903e61ed826b16fd03b60e58b7e81d75024069cb7f043e06fc42986ef01da01e4a1d802a814f034c05380eb0bfa231c6d189c51a3d03ae5bf84ff01a74dd46f240c989fe2dfa063d43723f237ac41283b1111d01d65bf8397018e31dc03a8de509fe034c0754075818e31dc5bf8075072e08ac9f68ded101a10a44608841116e03246e080f903e6032c08280fd09c6036c07640fda7da37b411a92d90c8a13746ef85e508f64ff207cc39716fe031c63b93ed1bda203403a80db0315031e5bf80b5018d03ae0008dec81b72dfc05b8012819308ac03a84eb2639031e1cb8b7f0456031c37788bf08420fa468f40c796fe01d427d80ec814702d405140a7800231da040c68503c100fe09a8231007e272c04089ae8143028405484e0812b136406d91c0812703240f5407f81be024c03f82af0d69024e06180eb01562c9203fc07f0d32038cac580950126057204ac0df00fe1fc4071958b25e61434266847480ff038cac5807f1fb63f6404a850d153d025606f807f1fb63b64071958b012a43141e1847500b62e8caf740958126)))) (q (q (ReplayFast.packedGroup 6 0x24021c183005100fe76c8187223600a401f8183027a010c544854f08c5010e1c891a901a60b6a014c001006a00a476c87d1002e5604021911b068a0b9c51d40439f4e11dc86d4035800200d2014c001005200d63e8800c805300043e88043006a0004014404382de05b400480b28053005c05b8028806b008c01a800d1db2446a01ac0010fa100a659386d900850036006905300462abc25a8016801b008c00b82e5002a446a000c00d01c60004061805a801b003430a80390069003600080c301c6005c00687c900522024027854f0aa6017c5574029801a1f2407180172b060d1488c804e801b003430580e30002030c4a68a1f2b06145a006c0e3002e00a4006804f8db6015a014c0e30002030c01487c9129a560c23a400d8002018408c80c301c6187c02f804f068a0032027c78500022c34071894d143e0ccc02796591af254a2030c0010186038c88c9583159500d60718001018600d202fc0010186038cac195b3155900d60118a9e806720743408099013e10b2012c01f003b0004b05802500be2e6c0198db900ee141400e88630b6202b46f78617006900760198b9b00ee0e241cb838d017635ec00e8dd5180e4c9c6ad401d80662e6c2828077044a169498e8e0110722f5ca42930d003a356a02fc5bb004900d601180e3078500960558001006a2c9c2828003007a02ac0008035164e582c601822b184e205c01281d7071e2fb46038bdd0de6032c1d48bd2804b02ac0008035164e1414011960b180608ac613844516121bcc2d785a30daa2f746088c172796185c012885b0125017636d803480b7008c1e1405580065a34040837280a31b5c00b402980aa00a4028800280ab1d5c002805b066a005402a405b80ca00a400286150f8a016cb41928f153d016eac18a9e800f001c0464059800e026a02bc00700e500ae003802a8027001c0094055800e5b2a029c0070a5101460038b94808f001c3ae4045800e5bca021c007164500f6003850c8073001c2894035800e3092019c0071c1d00a6003851300661f143e4860b10b6599c0144033800e14340c981bb0d361a4400087bd0326100455a93770902316c3e287c90002030c50f80298c2a001cb06850d2bde1e0404b40238046005c041812a8047001c03f800f000612bc9d984791f15008600386b4803f001c06f401b957e436200bc0151ff211dc8e184790255005603f8007802a003c04880030d0a001c04080271042021200ac01f000e008423a400d83562aba005c00d0305001e00a8017000e01b4005801b00ae4e940078b6a8037005400b80070dfa008c007808109be005c0038015004656f40c182032ac602e200ac015001e005c265800716d5005600180151206005c1b280170ede016200bc01b0052005c003800f160900a603697190915006e00a80cf000500560518021003e43140198005000e005424b935713b2216c34e82d500a22d7442d8791020e02a4010806d00aa2b64060849308c2006c0148b3f063e045a019c06d000e023a00ac00700da023c0038021003e003c045400780da01c400380a100da02249a7800700c200f49788007002a00f401a85b509ee2064030803300e204945a585fd017d00d60038061007a01b469a8399192d001e00a8007008e008400f8475007202940368015000e011c021808900a6008400f8005006a480446f84cf0d9a01140684053807201b400a8007008e010c76c81470042007c02d8005006a463c900805d01f6583201cc06d01120d9400a8007008e051c010807c802b01b400a400780da021c04496b9028e008400f958b007200ec00286fb00c2029400380530266174c1e140398042562c00f8a9f2b16007c03681470042016c01c850900dd00e6390871b00da022401c8179010e017c366805b2b165ae400f80a5000e07b4751937100c500e6010805b2b1601b40438c8d0112051c05896b9003e018405286fd000e032401a806302ee00e41e140638042007c90083c2804301b40a48020802b022400a80628043013401081de81a357340d4885a819f13ec2728b42819b012406140a19fd20364050844700f258b47f4807f1fd2051c03194ec814302848cf40b39db23fa2050d58b1fd101969f680c280733a8c2d9861d043100be00696f3001a0cec010400d827228ac09e80db1e6e08e40558af3030a4cec07880b3001a263c9ba8d672e4611f475487ed0fe200bc01c85df019e401c23b92168073105c01c8732805f02f4294843500c9003606d80ab027a0034515802f00da03ca017c0db027a02ac0068a2b1e6e29cc28680db027a08e409c80b3005e02ac0068f370a52172cab881690142188c39984830fee0332050c6b5015604f40068f372ae208e409c80b301e24cec050870918c60d142eb40a18a52286c4e980a1087e317a017c34b01b604f4515808d01e208e4011802f00da034206dc17901b3018403f400d801a005c586823901650106386804081af007c64440d3803e1a32019c5ad0d9200cc10640d1a6d62a1a03cc01f01bd01a603c8069095e409203cc06909523e62019c22b166100c6019803100f10136026807f01864ecc0ee81d301c6037c789847d0126132c5b5404d81864ecc071806d03ba07240e995f1014a024c02684cb0d2a2daa00dc01b0a55033600d85e28193006c5bc40c780360512060c01b1491) (ReplayFast.packedGroup 5 0x10c023824f250a005400080f12c19010e022843300850116022824f002a0ac4023d5c316d50116018824f002a5994021800f05f5010e0008a6480630cbc198804d006100d60c18273000500c619280e30062006623b80188063005412780a7049e19dc00a80010062095c43588a7049e005401082b1000209cc8cf90db006a47144a0839f16d646fc1ac80e88033005400c85d9007207340e184b5097900e60348f98805f00bc00f402b8a0a0d1a006c00d008e0112006c00114f6016c021804f00ba003c01c802b01560ecc09e85f900be00342d18d5680bf168c629400d809e017409e803900560ecc2fc8b510ebe0032027c05b17b602ac027405d8b5e041202dc04925b6003c2dd8d5a809f003c0068b5318aa1d7c6ad4049801a038c0284047800229ec01c9473005501160008ce6808700045e14039851e0082015c0431942003c65280390055010e31c801e807f05c403540398dae2dbc00b4029802a3fb2001c00d0002000c5e6800f0fa201445e940038c7200a42808039000500a60008b16804f012403d81d9069d009637993f88037008c23a400f801e00bc00d400f801e006e0128028801f011401f801b004a010c31f80f5004e003c30585e527da011c02d91e3255e013c10983570632030c76c805d01aa2c745f88ba717ee280c607405d9db22c5403a8967016a02ba02dd62b257e105c5fc852c808f006c012804301ea009c007860b00b6478c4bf962b04261f2c07280470db633d202dc01b004a010c07a8027001e4fb40278357017a030c76c81ff21ae28c47f48c1d02da01d2027c02500864fb4944816b009e00544b3404f80ae2f2458e8ba701de2fda013c75700861ec440e8026808700949ba8029800257ba012c7590036207430a93ed01c6191c1008e9d26e2236401e80c3001e03fc2c884cb12a1006e000800309f2004a006c0130003016c00087d1002e1b740278029001a599c04e8fd90036013c01280428037005c02d8001009e00a4033801b1f7a05b402e401b809e005c02d800105c6006c02e404f801a013c29b944f00b600340278537018a4a2404a404f801a4a2402f800d002e450c0a5804e80bf016c02f83d90019017e014833d000d016e006804d0052016c4a680c30156007a02dc00d02ae01e2021c02905e500d63ba91c48053003476c869304222daa006c0350fa200a40064035803e00d401480430002016c00b8103009e00bc565405b96be01e2021c02901c6253201ac029006a2534170868901ad00d619e8349005200d401fc015030500a60048ed900520d2c0214029830e3b64343805b0052581cbaa800900b60d1401f405b9db2)) (q (ReplayFast.packedGroup 4 0x5832001c021000a093c00a82b10d3e000c00880c3000e00ec0134007849e0014008800706a5000e0028011002a093c011800300f200cc3408d47056200b400c40038036001412780150562008c00180390a3e1762001c01b000601e40198011000a093c3408d47002a00b41584003802e000400986d7000600bc007401b8046006600a8b6a8007001400a8183007e000a003c015049e001a002c0e3002e0014066801b0032005425a8f8a803700640118028803300041d980130dae003e00f800f0345001600c8011000a013410940198022006400282128033008c0718019002a008c7f68001067a0a3c01180110036464c88c81c68037008c86d40118046008400d8011054e0ecc000801301c601640078051006d0046000801b0062005412782b104fe09ec01a83370d06060c00e96c12b1e004401e800119e900d6018824f06ae006c00a82b104fa000401a863702aa031caf7403d88660d8498d40358036093c00a82b104f600c402989dc803b0c8455a804b058e1de4a3e401b804200741d783b306520cac1c4800d002a015488c801b09c6015c4ba86f31802111200dc01d06560ca42bc857701c6005402a8b6b039a006c34e803d2dce042200ec035003e012400e4035806a00540474035802a010c19b80348087093c00a82b10062) (q (ReplayFast.packedGroup 2 0x2c00083b300063b64af380048007008c0018015000d0006000800900460abc001800788ee003a000c0010046001a000c00119ea258c006948504c60042003c007233e3b6438040118002004c0208a3f0a0a0094065884105f200ac5e8400d97ae0032001c0032249003e0018fbc800f000c89040058002) (ReplayFast.packedGroup 0 0x400183af0041000e00f84330003008400a80010766)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32324 : (runProg 6 (evenMask 217) (s32324,get4 s32324 0) p32324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h44 h72 h86 h88 h90 h100 h102 h108 h116 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32324 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3261 127),Z6814,(R u1 Z4 1)⟩,⟨(R u79 Z743 79),Z4186,Z7606,(R u79 Z743 79)⟩,⟨Z1536,(R Z5010 u124 124),Z1536,Z1536⟩,⟨(R u38 Z2365 38),(R Z5862 u124 124),(R u38 Z2365 38),(R u38 Z2365 38)⟩⟩,⟨⟨Z181,Z3524,(R (R Z6950 u24 24) u88 88),Z181⟩,⟨Z952,Z4466,Z952,Z952⟩,⟨Z1911,(R Z5181 u124 124),Z1911,Z1911⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6122,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3756,Z7135,(R u1 Z424 1)⟩,⟨Z1174,Z4710,Z1174,Z1174⟩,⟨(R u38 Z2046 38),(R Z5356 u86 86),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2846 127),(R (R Z6394 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4020 u72 72),(R (R Z7410 u24 24) u88 88),(R Z614 u108 108)⟩,⟨Z1389,(R (R Z4887 u72 72) u124 124),Z1389,Z1389⟩,⟨(R u44 Z2198 44),(R Z5661 u124 124),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3151 127),Z6698,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3298 127),Z6842,(R u65 Z29 65)⟩,⟨(R u15 Z761 15),(R Z4262 u86 86),Z7683,(R u15 Z761 15)⟩,⟨(R Z1627 u24 24),(R Z5052 u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2398 u102 102),(R (R Z5974 u24 24) u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3577,Z6983,(R u65 Z232 65)⟩,⟨Z999,Z4522,Z999,Z999⟩,⟨(R u38 Z1933 38),Z5218,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2632 113),Z6166,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3829,(R (R Z7203 u24 24) u88 88),(R Z483 u26 26)⟩,⟨(R u90 Z1268 90),(R Z4747 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2110,(R (R Z5401 u86 86) u124 124),Z2110,Z2110⟩,⟨(R u116 Z2902 116),Z6462,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u79 Z656 79),Z4052,(R (R Z7503 u24 24) u88 88),(R u79 Z656 79)⟩,⟨(R Z1420 u26 26),Z4908,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u44 Z2249 44),Z5734,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3197,Z6730,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3397,(R (R Z6887 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4308 u86 86) u124 124),Z7752,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5080 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2496,Z6027,Z2496,Z2496⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3618,Z7014,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1046,Z4552,Z1046,Z1046⟩,⟨Z1978,(R Z5290 u124 124),Z1978,Z1978⟩,⟨(R u113 Z2727 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z503,Z3874,Z7246,Z503⟩,⟨(R u90 Z1329 90),(R (R Z4788 u72 72) u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2143,Z5447,Z2143,Z2143⟩,⟨(R u113 Z2958 113),Z6539,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z696,Z4104,(R (R Z7527 u24 24) u88 88),Z696⟩,⟨Z1468,Z4936,Z1468,Z1468⟩,⟨Z2300,Z5820,Z2300,Z2300⟩,⟨Z3218,Z6752,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,Z6917,(R u65 Z116 65)⟩,⟨(R Z913 u86 86),(R Z4362 u124 124),Z7842,(R Z913 u86 86)⟩,⟨Z1809,Z5134,Z1809,Z1809⟩,⟨(R u113 Z2531 113),Z6071,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3686,(R (R Z7088 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1093,Z4672,Z1093,Z1093⟩,⟨Z2029,(R Z5310 u124 124),Z2029,Z2029⟩,⟨Z2781,Z6346,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z555 79),Z3971,(R (R Z7309 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1355,(R Z4845 u72 72),Z1355,Z1355⟩,⟨Z2169,Z5603,Z2169,Z2169⟩,⟨(R u63 Z3024 63),Z6598,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z719,Z4142,(R (R Z7555 u24 24) u88 88),Z719⟩,⟨Z1504,Z4980,Z1504,Z1504⟩,⟨Z2345,(R Z5845 u124 124),Z2345,Z2345⟩,⟨(R u63 Z3238 63),Z6784,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3266 63),Z6827,(R u1 Z12 1)⟩,⟨(R u79 Z747 79),Z4202,Z7614,(R u79 Z747 79)⟩,⟨(R u90 Z1545 90),Z5037,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2375,(R Z5866 u124 124),Z2375,Z2375⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3536,(R (R Z6955 u24 24) u88 88),(R (R Z192 u72 72) u100 100)⟩,⟨Z966,Z4482,Z966,Z966⟩,⟨(R Z1919 u102 102),(R Z5188 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2572 113),Z6134,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3762,Z7161,(R u65 Z440 65)⟩,⟨(R Z1180 u88 88),Z4718,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2064,(R Z5366 u86 86),Z2064,Z2064⟩,⟨(R u127 Z2852 127),Z6402,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z618,(R Z4028 u72 72),Z7451,Z618⟩,⟨Z1394,(R (R Z4892 u72 72) u124 124),Z1394,Z1394⟩,⟨Z2235,Z5692,Z2235,Z2235⟩,⟨(R u127 Z3162 127),Z6716,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3318,Z6848,(R u65 Z34 65)⟩,⟨(R u15 Z765 15),(R Z4282 u86 86),Z7695,(R u15 Z765 15)⟩,⟨(R Z1631 u24 24),(R Z5057 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5991,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3589,Z6993,(R u65 Z239 65)⟩,⟨(R u116 Z1006 116),Z4530,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u38 Z1937 38),Z5240,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2636 113),Z6194,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3842,(R (R Z7207 u24 24) u88 88),(R u90 Z488 90)⟩,⟨(R u90 Z1317 90),(R (R Z4752 u72 72) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2121,(R Z5405 u86 86),Z2121,Z2121⟩,⟨(R u49 Z2921 49),Z6478,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z660 79),Z4062,(R (R Z7512 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1425,Z4916,Z1425,Z1425⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5739,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3201,Z6735,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3418,Z6891,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4322,Z7764,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 (R u36 Z1723 36) 38),(R Z5084 u86 86),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨Z2504,Z6042,Z2504,Z2504⟩⟩,⟨⟨Z300,Z3645,(R (R Z7039 u24 24) u88 88),Z300⟩,⟨Z1069,Z4634,Z1069,Z1069⟩,⟨Z2002,(R Z5296 u124 124),Z2002,Z2002⟩,⟨(R u113 Z2738 113),Z6298,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z512,Z3880,Z7255,Z512⟩,⟨(R u90 Z1333 90),(R (R Z4796 u72 72) u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2147 44),Z5481,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2988 u26 26),Z6547,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z705,Z4112,(R (R Z7533 u24 24) u88 88),Z705⟩,⟨Z1482,(R Z4945 u86 86),Z1482,Z1482⟩,⟨Z2317,(R Z5826 u124 124),Z2317,Z2317⟩,⟨Z3222,Z6756,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,Z6933,(R u65 Z127 65)⟩,⟨Z925,Z4422,Z925,Z925⟩,⟨(R Z1815 u100 100),Z5144,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2535 113),Z6087,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3703,Z7097,(R Z374 u24 24)⟩,⟨(R Z1097 u24 24),Z4682,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u38 Z2033 38),(R Z5320 u86 86),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6359 u24 24) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z567,(R Z3980 u72 72),(R (R Z7318 u24 24) u88 88),Z567⟩,⟨Z1364,(R (R Z4857 u72 72) u124 124),Z1364,Z1364⟩,⟨Z2179,Z5607,Z2179,Z2179⟩,⟨(R u127 Z3056 127),Z6622,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z723,Z4158,(R (R Z7566 u24 24) u88 88),Z723⟩,⟨Z1514,Z4988,Z1514,Z1514⟩,⟨Z2351,Z5849,Z2351,Z2351⟩,⟨(R u63 Z3244 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3270 63),Z6832,(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z4212,Z7639,(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5041,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2381,Z5879,Z2381,Z2381⟩⟩,⟨⟨(R u1 Z201 1),Z3543,Z6961,(R u1 Z201 1)⟩,⟨Z972,Z4494,Z972,Z972⟩,⟨(R u38 Z1925 38),(R Z5197 u86 86),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2576 113),Z6142,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3769,Z7177,(R u65 Z449 65)⟩,⟨Z1248,Z4726,Z1248,Z1248⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z5372 u86 86),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R (R Z2882 u24 24) u52 52),Z6422,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4035 u72 72),(R (R Z7490 u24 24) u88 88),(R u15 Z630 15)⟩,⟨Z1402,(R (R Z4896 u72 72) u124 124),Z1402,Z1402⟩,⟨(R Z2240 u108 108),Z5698,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3166 127),Z6720,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3327,Z6861,(R u1 Z38 1)⟩,⟨(R u79 Z785 79),(R Z4290 u86 86),Z7734,(R u79 Z785 79)⟩,⟨(R Z1656 u88 88),Z5069,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5998,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u38 Z256 38),Z3595,Z6999,(R u38 Z256 38)⟩,⟨(R Z1017 u88 88),Z4538,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z1941 38),(R Z5256 u124 124),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6202,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u90 Z495 90),Z3854,(R (R Z7213 u24 24) u88 88),(R u90 Z495 90)⟩,⟨(R u90 Z1321 90),(R Z4764 u72 72),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2133,(R (R Z5410 u86 86) u124 124),Z2133,Z2133⟩,⟨(R u113 Z2940 113),Z6498,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z688,Z4074,(R (R Z7516 u24 24) u88 88),Z688⟩,⟨(R u90 Z1432 90),Z4924,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z5743,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3209,Z6740,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,Z6902,(R u65 Z70 65)⟩,⟨Z876,Z4340,Z7778,Z876⟩,⟨(R (R Z1761 u100 100) u102 102),Z5095,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2515 49),Z6050,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3670,(R (R Z7068 u24 24) u88 88),(R u15 Z315 15)⟩,⟨(R Z1074 u86 86),(R Z4644 u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2009,Z5302,Z2009,Z2009⟩,⟨(R u113 Z2745 113),Z6307,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3885,Z7292,(R u15 Z530 15)⟩,⟨(R u90 Z1337 90),(R Z4807 u72 72),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 Z2151 44),Z5491,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2997,Z6566,Z2997,Z2997⟩⟩,⟨⟨Z710,Z4120,(R (R Z7539 u24 24) u88 88),Z710⟩,⟨Z1494,(R (R Z4950 u86 86) u124 124),Z1494,Z1494⟩,⟨Z2328,Z5831,Z2328,Z2328⟩,⟨Z3226,Z6764,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z141,Z3500,Z6939,Z141⟩,⟨Z935,Z4444,Z935,Z935⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5172,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2539 113),Z6102,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3733,Z7101,(R Z378 u24 24)⟩,⟨Z1141,Z4692,Z1141,Z1141⟩,⟨Z2038,(R (R Z5325 u86 86) u124 124),Z2038,Z2038⟩,⟨(R u63 Z2814 63),(R (R Z6370 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z3990 u72 72),(R (R Z7399 u24 24) u88 88),(R u44 Z585 44)⟩,⟨Z1371,(R Z4878 u72 72),Z1371,Z1371⟩,⟨(R Z2183 u108 108),Z5639,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3063 127),Z6631,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4170,Z7588,(R u15 Z731 15)⟩,⟨(R Z1521 u26 26),Z4995,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u38 Z2357 38),Z5853,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3250 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3274 63),Z6838,(R u65 Z25 65)⟩,⟨(R u79 Z757 79),(R Z4246 u124 124),Z7650,(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5047,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2390,Z5958,Z2390,Z2390⟩⟩,⟨⟨(R u65 Z221 65),Z3560,Z6974,(R u65 Z221 65)⟩,⟨(R Z991 u24 24),Z4502,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u38 Z1929 38),(R Z5205 u86 86),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6154,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z459,Z3813,Z7191,Z459⟩,⟨(R u90 Z1262 90),(R Z4738 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2104,(R Z5394 u86 86),Z2104,Z2104⟩,⟨(R u116 Z2886 116),Z6446,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4044 u72 72) u124 124),(R (R Z7497 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1412,(R Z4900 u72 72),Z1412,Z1412⟩,⟨(R u44 Z2245 44),Z5706,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3192,Z6724,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3392,Z6879,(R u1 Z42 1)⟩,⟨(R u79 Z791 79),(R Z4300 u86 86),Z7742,(R u79 Z791 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5073 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2454,Z6014,Z2454,Z2454⟩⟩,⟨⟨Z264,Z3614,Z7007,Z264⟩,⟨Z1027,Z4544,Z1027,Z1027⟩,⟨(R u38 Z1945 38),Z5265,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2700,Z6211,Z2700,Z2700⟩⟩,⟨⟨(R u90 Z499 90),Z3864,Z7220,(R u90 Z499 90)⟩,⟨(R u90 Z1325 90),(R Z4781 u72 72),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u44 Z2137 44),(R (R Z5415 u86 86) u124 124),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2952 113),Z6519,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z692,Z4092,(R (R Z7522 u24 24) u88 88),Z692⟩,⟨Z1447,Z4932,Z1447,Z1447⟩,⟨(R u44 Z2261 44),(R Z5752 u124 124),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3213,Z6748,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,Z6907,(R u1 Z92 1)⟩,⟨(R Z888 u26 26),Z4352,Z7806,(R Z888 u26 26)⟩,⟨(R u36 Z1773 36),Z5120,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2527 113),Z6062,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3679,(R (R Z7084 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1083,Z4656,Z1083,Z1083⟩,⟨Z2024,Z5306,Z2024,Z2024⟩,⟨Z2768,Z6322,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z544 79),Z3915,Z7296,(R u79 Z544 79)⟩,⟨Z1341,(R Z4834 u72 72),Z1341,Z1341⟩,⟨Z2155,(R Z5504 u124 124),Z2155,Z2155⟩,⟨(R u90 Z3010 90),Z6578,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z714,(R Z4128 u86 86),(R (R Z7548 u24 24) u88 88),Z714⟩,⟨Z1499,Z4959,Z1499,Z1499⟩,⟨Z2341,Z5840,Z2341,Z2341⟩,⟨(R u63 Z3232 63),Z6780,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3514,(R (R Z6946 u24 24) u88 88),(R u36 Z160 36)⟩,⟨Z941,Z4458,Z941,Z941⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5176 u124 124),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2548 49),Z6111,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3741,Z7129,(R u1 Z411 1)⟩,⟨(R Z1154 u24 24),Z4700,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u38 (R u36 Z2042 36) 38),(R Z5348 u86 86),(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨(R u127 Z2834 127),(R (R Z6375 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z605,(R Z4002 u72 72),(R (R Z7404 u24 24) u88 88),Z605⟩,⟨Z1382,(R Z4883 u72 72),Z1382,Z1382⟩,⟨(R Z2188 u108 108),(R Z5650 u124 124),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3124,Z6666,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z737 15),Z4178,Z7599,(R u15 Z737 15)⟩,⟨Z1529,Z5006,Z1529,Z1529⟩,⟨Z2361,(R Z5858 u124 124),Z2361,Z2361⟩,⟨(R u127 Z3256 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3263 127),Z6816,(R u1 Z5 1)⟩,⟨(R u79 Z744 79),Z4188,Z7608,(R u79 Z744 79)⟩,⟨(R u90 Z1538 90),Z5011,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u38 Z2366 38),Z5863,(R u38 Z2366 38),(R u38 Z2366 38)⟩⟩,⟨⟨(R Z188 u72 72),Z3527,(R (R Z6951 u24 24) u88 88),(R Z188 u72 72)⟩,⟨Z960,Z4468,Z960,Z960⟩,⟨Z1912,Z5182,Z1912,Z1912⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6123,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u1 Z426 1),Z3758,Z7143,(R u1 Z426 1)⟩,⟨(R Z1176 u88 88),Z4712,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2048 36),(R Z5359 u86 86),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2847 127),(R (R Z6395 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4022 u72 72),Z7411,(R Z615 u108 108)⟩,⟨Z1390,(R Z4889 u72 72),Z1390,Z1390⟩,⟨Z2229,Z5662,Z2229,Z2229⟩,⟨(R u127 Z3152 127),Z6710,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3299 127),Z6844,(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z4266 u86 86),Z7688,(R u15 Z762 15)⟩,⟨(R Z1628 u24 24),(R Z5054 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2399 u102 102),(R (R Z5975 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3578,Z6986,(R u65 Z233 65)⟩,⟨(R u116 Z1000 116),Z4524,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u38 Z1934 38),(R Z5220 u124 124),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2633 113),Z6174,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3830,(R (R Z7204 u24 24) u88 88),(R Z484 u26 26)⟩,⟨Z1287,(R Z4748 u72 72),Z1287,Z1287⟩,⟨Z2112,(R Z5402 u86 86),Z2112,Z2112⟩,⟨(R Z2909 u88 88),Z6466,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z657 79),Z4054,(R (R Z7505 u24 24) u88 88),(R u79 Z657 79)⟩,⟨(R u90 Z1421 90),Z4909,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5735,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3198,Z6731,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,Z6888,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4310 u86 86),Z7755,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5081 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2501 u108 108),Z6030,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3619,Z7018,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1048,Z4624,Z1048,Z1048⟩,⟨Z1989,Z5293,Z1989,Z1989⟩,⟨(R u113 Z2731 113),Z6255,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3875,Z7248,(R u90 Z504 90)⟩,⟨(R u90 Z1330 90),(R (R Z4791 u72 72) u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2144,Z5453,Z2144,Z2144⟩,⟨Z2965,Z6543,Z2965,Z2965⟩⟩,⟨⟨Z697,Z4106,(R (R Z7529 u24 24) u88 88),Z697⟩,⟨Z1470,(R Z4937 u86 86),Z1470,Z1470⟩,⟨Z2301,Z5822,Z2301,Z2301⟩,⟨Z3219,Z6753,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R (R Z6918 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z917,(R Z4364 u124 124),Z917,Z917⟩,⟨(R Z1812 u100 100),(R Z5136 u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2532 113),Z6075,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3688,(R (R Z7091 u24 24) u88 88),(R Z349 u72 72)⟩,⟨Z1094,Z4676,Z1094,Z1094⟩,⟨Z2030,Z5311,Z2030,Z2030⟩,⟨Z2790,(R (R Z6350 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z556 79),(R Z3974 u72 72),(R (R Z7310 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1356,(R Z4848 u72 72),Z1356,Z1356⟩,⟨Z2170,Z5604,Z2170,Z2170⟩,⟨(R u63 Z3025 63),Z6603,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z720,Z4144,(R (R Z7556 u24 24) u88 88),Z720⟩,⟨Z1508,Z4984,Z1508,Z1508⟩,⟨Z2347,Z5846,Z2347,Z2347⟩,⟨(R u63 Z3239 63),Z6785,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3267 63),Z6829,(R u1 Z18 1)⟩,⟨(R u79 Z748 79),Z4204,Z7622,(R u79 Z748 79)⟩,⟨(R Z1550 u86 86),Z5038,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2377,(R Z5869 u124 124),Z2377,Z2377⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3538,(R (R Z6957 u24 24) u88 88),(R (R Z193 u72 72) u100 100)⟩,⟨Z967,Z4488,Z967,Z967⟩,⟨(R Z1920 u102 102),Z5189,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2573 113),Z6135,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,Z7172,(R u65 Z441 65)⟩,⟨Z1181,Z4720,Z1181,Z1181⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z5369 u86 86),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨Z2855,Z6406,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z620 15),(R Z4030 u72 72),Z7472,(R u15 Z620 15)⟩,⟨Z1399,(R Z4893 u72 72),Z1399,Z1399⟩,⟨(R Z2236 u108 108),Z5694,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z35,Z3323,Z6849,Z35⟩,⟨(R u15 Z766 15),(R Z4284 u86 86),Z7697,(R u15 Z766 15)⟩,⟨(R Z1653 u88 88),Z5066,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5994,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z244,Z3591,Z6994,Z244⟩,⟨(R u116 Z1011 116),Z4532,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u38 Z1938 38),(R Z5245 u124 124),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u116 Z2680 116),Z6195,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z489,Z3847,(R (R Z7208 u24 24) u88 88),Z489⟩,⟨(R u90 Z1318 90),(R Z4757 u72 72),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2122,(R (R Z5406 u86 86) u124 124),Z2122,Z2122⟩,⟨(R u49 Z2927 49),Z6486,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z669,Z4064,(R (R Z7513 u24 24) u88 88),Z669⟩,⟨Z1426,(R Z4919 u124 124),Z1426,Z1426⟩,⟨(R u44 Z2254 44),Z5740,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3202,Z6737,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3420,Z6893,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4326,Z7765,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1758,(R Z5085 u86 86),Z1758,Z1758⟩,⟨(R Z2505 u108 108),Z6043,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),Z3647,Z7043,(R u15 Z308 15)⟩,⟨(R Z1070 u86 86),Z4636,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2004,Z5297,Z2004,Z2004⟩,⟨(R u113 Z2739 113),Z6299,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3881,Z7256,(R u15 Z518 15)⟩,⟨(R u90 Z1334 90),(R (R (R Z4797 u72 72) u86 86) u124 124),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 Z2148 44),Z5488,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z2989 u26 26),Z6555,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z706,(R Z4114 u124 124),(R (R Z7535 u24 24) u88 88),Z706⟩,⟨Z1491,(R Z4946 u86 86),Z1491,Z1491⟩,⟨Z2318,Z5827,Z2318,Z2318⟩,⟨Z3223,Z6757,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,Z6934,(R u65 Z128 65)⟩,⟨Z926,Z4426,Z926,Z926⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5146 u124 124),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2536 113),Z6094,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z375,Z3704,Z7098,Z375⟩,⟨(R Z1100 u24 24),Z4684,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u38 Z2034 38),(R Z5321 u86 86),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6362 u24 24) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z579,(R Z3982 u72 72),(R (R Z7319 u24 24) u88 88),Z579⟩,⟨Z1366,(R Z4858 u72 72),Z1366,Z1366⟩,⟨Z2180,Z5634,Z2180,Z2180⟩,⟨(R u127 Z3057 127),Z6623,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4160,Z7578,(R u15 Z726 15)⟩,⟨Z1515,(R Z4989 u124 124),Z1515,Z1515⟩,⟨Z2352,(R Z5850 u124 124),Z2352,Z2352⟩,⟨(R u63 Z3247 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3271 63),Z6833,(R u65 Z22 65)⟩,⟨(R u79 Z752 79),Z4232,Z7641,(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5043,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2384,Z5951,Z2384,Z2384⟩⟩,⟨⟨(R u1 Z206 1),Z3553,Z6962,(R u1 Z206 1)⟩,⟨Z973,Z4496,Z973,Z973⟩,⟨(R u38 Z1926 38),(R Z5200 u86 86),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2577 113),Z6143,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3771,(R (R Z7188 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R Z1256 u26 26),(R Z4730 u124 124),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z5391 u86 86),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R Z2883 u24 24),Z6426,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4036 u72 72),(R (R Z7491 u24 24) u88 88),(R u15 Z632 15)⟩,⟨Z1403,(R Z4897 u72 72),Z1403,Z1403⟩,⟨Z2241,(R Z5700 u124 124),Z2241,Z2241⟩,⟨Z3177,Z6721,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3342,Z6865,(R u1 Z39 1)⟩,⟨(R u79 Z787 79),(R Z4292 u86 86),Z7739,(R u79 Z787 79)⟩,⟨(R Z1657 u88 88),Z5070,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6004,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z261,Z3598,Z7001,Z261⟩,⟨Z1023,Z4539,Z1023,Z1023⟩,⟨(R u38 Z1942 38),Z5257,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6203,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨Z496,Z3858,(R (R Z7214 u24 24) u88 88),Z496⟩,⟨(R u90 Z1322 90),(R (R Z4768 u72 72) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2134,(R Z5412 u86 86),Z2134,Z2134⟩,⟨(R u113 Z2943 113),Z6503,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z689,Z4076,(R (R Z7518 u24 24) u88 88),Z689⟩,⟨(R u90 Z1434 90),Z4926,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u44 Z2258 44),(R Z5748 u124 124),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3210,Z6741,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3455,(R (R Z6903 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z877,Z4342,Z7792,Z877⟩,⟨(R Z1763 u102 102),Z5096,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2524 49),Z6054,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3671,Z7072,(R u15 Z317 15)⟩,⟨Z1075,Z4646,Z1075,Z1075⟩,⟨Z2010,Z5303,Z2010,Z2010⟩,⟨Z2750,Z6310,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z531 15),Z3886,(R (R Z7293 u24 24) u88 88),(R u15 Z531 15)⟩,⟨(R u90 Z1338 90),(R (R Z4811 u72 72) u124 124),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u44 Z2152 44),(R Z5492 u124 124),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z2998 90),Z6567,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z711,Z4122,(R (R Z7542 u24 24) u88 88),Z711⟩,⟨Z1495,(R Z4951 u86 86),Z1495,Z1495⟩,⟨Z2329,(R Z5833 u124 124),Z2329,Z2329⟩,⟨Z3227,(R (R Z6765 u24 24) u88 88),Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z153,Z3505,Z6942,Z153⟩,⟨Z936,Z4450,Z936,Z936⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5173,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2540 113),Z6103,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3735,Z7107,(R Z379 u24 24)⟩,⟨Z1142,Z4694,Z1142,Z1142⟩,⟨Z2039,(R Z5340 u86 86),Z2039,Z2039⟩,⟨(R u63 Z2815 63),(R (R Z6371 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z593,(R Z3992 u72 72),(R (R Z7400 u24 24) u88 88),Z593⟩,⟨Z1375,(R Z4879 u72 72),Z1375,Z1375⟩,⟨(R Z2184 u108 108),(R Z5641 u124 124),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3068 u124 124),Z6639,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z732 15),Z4172,Z7591,(R u15 Z732 15)⟩,⟨(R Z1522 u26 26),(R Z5000 u124 124),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2358,Z5854,Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R (R Z6799 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3292 127),Z6839,(R u65 Z26 65)⟩,⟨Z758,(R Z4248 u124 124),Z7651,Z758⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5048,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2393,Z5959,Z2393,Z2393⟩⟩,⟨⟨(R u65 Z225 65),Z3561,Z6978,(R u65 Z225 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4506 u124 124),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u38 Z1930 38),(R (R Z5206 u86 86) u124 124),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6155,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z472,Z3823,Z7195,Z472⟩,⟨(R u90 Z1264 90),(R Z4740 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2105,(R Z5397 u86 86),Z2105,Z2105⟩,⟨(R u116 Z2891 116),Z6450,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4046 u72 72),(R (R Z7499 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1413,(R (R Z4903 u72 72) u124 124),Z1413,Z1413⟩,⟨(R u44 Z2246 44),(R Z5707 u124 124),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3194,Z6725,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3393,Z6880,(R u1 Z43 1)⟩,⟨(R u79 Z794 79),(R Z4302 u86 86),Z7744,(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5075 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2478,Z6015,Z2478,Z2478⟩⟩,⟨⟨(R u38 Z267 38),Z3615,Z7009,(R u38 Z267 38)⟩,⟨Z1031,(R Z4546 u124 124),Z1031,Z1031⟩,⟨(R u38 Z1946 38),(R Z5266 u124 124),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u49 Z2706 49),Z6219,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z500,Z3866,Z7236,Z500⟩,⟨(R u90 Z1326 90),(R (R Z4782 u72 72) u124 124),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2138 44),(R Z5416 u86 86),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2953 113),Z6530,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z693,Z4096,(R (R Z7523 u24 24) u88 88),Z693⟩,⟨Z1452,Z4933,Z1452,Z1452⟩,⟨(R u44 (R u36 Z2262 36) 44),Z5817,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3214,Z6749,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3462,Z6909,(R u1 Z104 1)⟩,⟨(R Z889 u26 26),Z4354,Z7813,(R Z889 u26 26)⟩,⟨Z1785,(R Z5125 u124 124),Z1785,Z1785⟩,⟨(R u113 Z2528 113),Z6063,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3680,(R (R Z7085 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1084,Z4660,Z1084,Z1084⟩,⟨Z2025,Z5307,Z2025,Z2025⟩,⟨(R u38 Z2769 38),Z6323,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u79 Z545 79),Z3927,Z7305,(R u79 Z545 79)⟩,⟨Z1343,(R (R Z4836 u72 72) u124 124),Z1343,Z1343⟩,⟨Z2156,(R Z5508 u124 124),Z2156,Z2156⟩,⟨(R Z3012 u124 124),Z6579,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z715,Z4130,(R (R Z7550 u24 24) u88 88),Z715⟩,⟨Z1500,(R Z4964 u124 124),Z1500,Z1500⟩,⟨Z2342,(R Z5841 u124 124),Z2342,Z2342⟩,⟨(R u63 Z3234 63),Z6781,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3517,(R (R Z6947 u24 24) u88 88),(R u36 Z161 36)⟩,⟨Z948,Z4460,Z948,Z948⟩,⟨Z1871,Z5177,Z1871,Z1871⟩,⟨(R u49 Z2549 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3742,Z7130,(R u1 Z414 1)⟩,⟨Z1167,(R Z4704 u124 124),Z1167,Z1167⟩,⟨(R u38 (R u36 Z2043 36) 38),(R Z5349 u86 86),(R u38 (R u36 Z2043 36) 38),(R u38 (R u36 Z2043 36) 38)⟩,⟨(R u127 Z2837 127),(R (R Z6378 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z608,(R Z4006 u72 72),(R (R Z7405 u24 24) u88 88),Z608⟩,⟨Z1383,(R Z4884 u72 72),Z1383,Z1383⟩,⟨Z2189,(R Z5652 u124 124),Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z6667,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4180,Z7601,(R u15 Z739 15)⟩,⟨Z1530,Z5007,Z1530,Z1530⟩,⟨(R u38 Z2362 38),Z5859,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3257 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3264,Z6818,(R u1 Z6 1)⟩,⟨(R u79 Z745 79),(R Z4190 u86 86),Z7611,(R u79 Z745 79)⟩,⟨(R u90 Z1539 90),Z5031,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u38 Z2368 38),(R Z5864 u124 124),(R u38 Z2368 38),(R u38 Z2368 38)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3528,(R (R Z6952 u24 24) u88 88),(R (R Z189 u72 72) u100 100)⟩,⟨Z964,Z4470,Z964,Z964⟩,⟨Z1913,Z5183,Z1913,Z1913⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6130,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3759,Z7150,(R u65 Z434 65)⟩,⟨(R Z1177 u88 88),(R Z4714 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2049 36),(R (R Z5361 u86 86) u124 124),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2849 127),(R (R Z6398 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4024 u72 72),Z7432,(R Z616 u108 108)⟩,⟨Z1392,(R Z4890 u72 72),Z1392,Z1392⟩,⟨Z2230,Z5690,Z2230,Z2230⟩,⟨(R u127 Z3153 127),Z6713,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3300 127),Z6846,(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R Z4270 u86 86),Z7691,(R u15 Z763 15)⟩,⟨Z1629,Z5055,Z1629,Z1629⟩,⟨(R Z2400 u102 102),Z5982,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3582,Z6990,(R u65 Z237 65)⟩,⟨Z1004,Z4526,Z1004,Z1004⟩,⟨(R u38 Z1935 38),Z5221,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2634 113),(R (R Z6178 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3831,(R (R Z7205 u24 24) u88 88),(R Z485 u26 26)⟩,⟨(R u90 Z1315 90),(R (R Z4749 u72 72) u124 124),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2113,(R Z5403 u86 86),Z2113,Z2113⟩,⟨Z2912,Z6470,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z658 79),(R Z4058 u86 86),(R (R Z7510 u24 24) u88 88),(R u79 Z658 79)⟩,⟨(R u90 Z1422 90),Z4910,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z5736 u124 124),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3199,Z6733,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3412,Z6889,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4312 u86 86),Z7757,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5082 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2502 u108 108),Z6031,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3620,Z7020,(R (R Z298 u86 86) u102 102)⟩,⟨Z1063,Z4628,Z1063,Z1063⟩,⟨Z1999,Z5294,Z1999,Z1999⟩,⟨(R u113 Z2732 113),Z6271,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3877,Z7249,(R u90 Z505 90)⟩,⟨(R u90 Z1331 90),(R (R Z4792 u72 72) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2145,Z5457,Z2145,Z2145⟩,⟨Z2966,Z6544,Z2966,Z2966⟩⟩,⟨⟨Z702,Z4108,(R (R Z7530 u24 24) u88 88),Z702⟩,⟨Z1471,(R Z4939 u86 86),Z1471,Z1471⟩,⟨Z2304,Z5823,Z2304,Z2304⟩,⟨Z3220,Z6754,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,Z6921,(R u65 Z118 65)⟩,⟨Z922,Z4366,Z922,Z922⟩,⟨(R Z1813 u100 100),Z5137,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2533 113),Z6078,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z354,Z3697,(R (R Z7093 u24 24) u88 88),Z354⟩,⟨Z1095,Z4678,Z1095,Z1095⟩,⟨(R u38 (R u36 Z2031 36) 38),(R Z5312 u124 124),(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,⟨(R Z2800 u102 102),(R (R Z6354 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3976 u72 72),(R (R Z7311 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1361,(R Z4852 u72 72),Z1361,Z1361⟩,⟨Z2171,Z5605,Z2171,Z2171⟩,⟨(R u63 Z3035 63),Z6607,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z721,Z4146,(R (R Z7562 u24 24) u88 88),Z721⟩,⟨Z1509,Z4986,Z1509,Z1509⟩,⟨Z2348,Z5847,Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z6791,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3268 63),Z6830,(R u65 Z19 65)⟩,⟨(R u79 Z749 79),Z4206,Z7633,(R u79 Z749 79)⟩,⟨Z1553,Z5039,Z1553,Z1553⟩,⟨Z2378,(R Z5871 u124 124),Z2378,Z2378⟩⟩,⟨⟨Z194,Z3540,(R (R Z6958 u24 24) u88 88),Z194⟩,⟨Z969,Z4490,Z969,Z969⟩,⟨(R Z1922 u102 102),(R Z5192 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2574 113),Z6138,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3764,Z7173,(R u65 Z446 65)⟩,⟨Z1235,(R Z4722 u124 124),Z1235,Z1235⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5370 u86 86),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2859,Z6414,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z621 15),(R Z4032 u72 72),Z7484,(R u15 Z621 15)⟩,⟨Z1400,(R Z4894 u72 72),Z1400,Z1400⟩,⟨(R Z2237 u108 108),(R Z5696 u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),Z6718,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3324,Z6852,(R u1 Z36 1)⟩,⟨(R u15 Z767 15),(R Z4286 u86 86),Z7706,(R u15 Z767 15)⟩,⟨(R Z1654 u88 88),Z5067,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5995,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z247,Z3593,Z6995,Z247⟩,⟨(R u116 Z1012 116),Z4534,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u38 Z1939 38),Z5247,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u116 Z2686 116),Z6198,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u90 Z491 90),Z3848,(R (R Z7209 u24 24) u88 88),(R u90 Z491 90)⟩,⟨(R u90 Z1319 90),(R Z4761 u72 72),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2130,(R Z5408 u86 86),Z2130,Z2130⟩,⟨(R u49 Z2930 49),Z6494,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z671,Z4070,(R (R Z7514 u24 24) u88 88),Z671⟩,⟨Z1428,Z4920,Z1428,Z1428⟩,⟨(R u44 Z2255 44),(R Z5741 u124 124),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3203,Z6738,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3446,Z6899,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4328,Z7768,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5086 u86 86) u124 124),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2511 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3651,Z7047,(R u15 Z309 15)⟩,⟨(R Z1071 u86 86),Z4638,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2006,Z5299,Z2006,Z2006⟩,⟨(R u113 Z2743 113),Z6302,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3882,Z7276,(R u15 Z519 15)⟩,⟨(R u90 Z1335 90),(R (R Z4798 u72 72) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u44 Z2149 44),Z5489,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2990 u26 26),Z6562,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z707,(R Z4116 u124 124),(R (R Z7537 u24 24) u88 88),Z707⟩,⟨Z1492,(R Z4948 u86 86),Z1492,Z1492⟩,⟨Z2319,Z5829,Z2319,Z2319⟩,⟨Z3224,Z6760,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3495,Z6935,(R u65 Z129 65)⟩,⟨Z927,Z4428,Z927,Z927⟩,⟨(R u36 Z1822 36),Z5147,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2537 113),Z6095,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3706,Z7099,(R Z376 u24 24)⟩,⟨(R Z1102 u24 24),(R Z4686 u124 124),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u36 Z2035 36),(R Z5323 u86 86),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6363 u24 24) u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z3986 u72 72) u86 86),Z7360,(R u44 Z580 44)⟩,⟨Z1369,(R Z4876 u72 72),Z1369,Z1369⟩,⟨Z2181,Z5635,Z2181,Z2181⟩,⟨(R u127 Z3061 127),Z6626,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4164,Z7582,(R u15 Z728 15)⟩,⟨Z1516,Z4990,Z1516,Z1516⟩,⟨(R u38 Z2353 38),Z5851,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3248 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3272 63),Z6835,(R u65 Z23 65)⟩,⟨(R u79 Z754 79),Z4234,Z7644,(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5045 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2386,Z5955,Z2386,Z2386⟩⟩,⟨⟨(R u1 Z211 1),Z3557,Z6971,(R u1 Z211 1)⟩,⟨Z978,Z4498,Z978,Z978⟩,⟨(R u38 Z1927 38),(R Z5202 u86 86),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2594,Z6146,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z452 65),Z3773,Z7189,(R u65 Z452 65)⟩,⟨(R Z1259 u26 26),(R Z4732 u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2083,(R Z5392 u86 86),Z2083,Z2083⟩,⟨(R (R Z2884 u24 24) u52 52),Z6434,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4038 u72 72),(R (R Z7494 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1404,(R Z4898 u72 72),Z1404,Z1404⟩,⟨(R u44 Z2243 44),(R Z5703 u124 124),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3185,Z6722,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3345,Z6867,(R u1 Z40 1)⟩,⟨(R u79 Z788 79),(R Z4294 u86 86),Z7740,(R u79 Z788 79)⟩,⟨Z1659,(R Z5071 u124 124),Z1659,Z1659⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6006,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3602,Z7002,(R u38 Z262 38)⟩,⟨Z1025,Z4540,Z1025,Z1025⟩,⟨(R u38 Z1943 38),Z5261,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z6207,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u90 Z497 90),Z3860,Z7218,(R u90 Z497 90)⟩,⟨(R u90 Z1323 90),(R Z4776 u72 72),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2135,(R (R Z5413 u86 86) u124 124),Z2135,Z2135⟩,⟨(R u113 Z2946 113),Z6507,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z690,Z4078,(R (R Z7520 u24 24) u88 88),Z690⟩,⟨Z1437,Z4930,Z1437,Z1437⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5749,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3211,Z6744,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z87,Z3456,Z6905,Z87⟩,⟨(R Z885 u26 26),Z4346,Z7799,(R Z885 u26 26)⟩,⟨Z1765,(R Z5100 u124 124),Z1765,Z1765⟩,⟨(R u113 Z2525 113),Z6058,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3672,(R (R Z7082 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1081,Z4648,Z1081,Z1081⟩,⟨Z2015,Z5304,Z2015,Z2015⟩,⟨Z2753,Z6311,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z539 79),(R Z3895 u72 72),Z7294,(R u79 Z539 79)⟩,⟨(R u90 Z1339 90),(R Z4827 u72 72),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2153,Z5493,Z2153,Z2153⟩,⟨(R u90 Z3001 90),Z6571,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z712,Z4124,(R (R Z7544 u24 24) u88 88),Z712⟩,⟨Z1496,Z4953,Z1496,Z1496⟩,⟨Z2330,(R Z5837 u124 124),Z2330,Z2330⟩,⟨Z3228,Z6766,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z158,Z3510,Z6944,Z158⟩,⟨Z937,Z4454,Z937,Z937⟩,⟨(R u36 Z1831 36),Z5174,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2546 49),Z6107,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z406,Z3738,Z7108,Z406⟩,⟨(R Z1150 u24 24),Z4696,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2040,(R Z5341 u86 86),Z2040,Z2040⟩,⟨(R u63 Z2824 63),(R (R Z6373 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z599,(R Z3998 u72 72),(R (R Z7401 u24 24) u88 88),Z599⟩,⟨Z1376,(R (R Z4881 u72 72) u124 124),Z1376,Z1376⟩,⟨(R Z2185 u108 108),Z5643,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u44 Z3087 44),Z6647,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z734 15),Z4174,Z7596,(R u15 Z734 15)⟩,⟨(R Z1525 u26 26),Z5001,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u38 Z2359 38),(R Z5855 u124 124),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3253 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3293 127),Z6840,(R u65 Z27 65)⟩,⟨(R u15 Z759 15),Z4250,Z7665,(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5050,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2395 u102 102),Z5963,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3572,Z6980,(R u65 Z226 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z4508 u124 124),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u38 Z1931 38),(R Z5207 u86 86),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6162,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R Z480 u26 26),Z3826,Z7198,(R Z480 u26 26)⟩,⟨(R u90 Z1265 90),(R Z4744 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2107,(R Z5399 u86 86),Z2107,Z2107⟩,⟨(R u116 Z2896 116),Z6454,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4048 u72 72),(R (R Z7501 u24 24) u88 88),(R u79 Z647 79)⟩,⟨Z1414,Z4904,Z1414,Z1414⟩,⟨(R u44 (R u36 Z2247 36) 44),Z5727,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3195,Z6727,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3394,Z6883,(R u1 Z44 1)⟩,⟨Z811,(R Z4304 u86 86),Z7746,Z811⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5076 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2494,Z6023,Z2494,Z2494⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3616,Z7010,(R (R Z294 u72 72) u86 86)⟩,⟨Z1032,(R Z4548 u124 124),Z1032,Z1032⟩,⟨(R u38 Z1948 38),Z5267,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2707 49),Z6226,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3868,Z7238,(R u90 Z501 90)⟩,⟨(R u90 Z1327 90),(R Z4783 u72 72),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2139 44),(R (R Z5417 u86 86) u124 124),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2955 113),Z6535,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z694,Z4098,(R (R Z7524 u24 24) u88 88),Z694⟩,⟨Z1464,Z4934,Z1464,Z1464⟩,⟨(R u44 Z2265 44),Z5818,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3215,(R (R Z6750 u24 24) u88 88),Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z113,Z3463,Z6910,Z113⟩,⟨(R u90 Z904 90),Z4356,Z7828,(R u90 Z904 90)⟩,⟨Z1791,Z5127,Z1791,Z1791⟩,⟨(R u113 Z2529 113),Z6067,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3682,(R (R Z7086 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1085,Z4664,Z1085,Z1085⟩,⟨Z2027,(R Z5308 u124 124),Z2027,Z2027⟩,⟨(R u38 Z2773 38),Z6326,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z550 79),Z3931,(R (R Z7307 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1344,(R Z4838 u72 72),Z1344,Z1344⟩,⟨Z2167,Z5591,Z2167,Z2167⟩,⟨Z3018,Z6587,Z3018,Z3018⟩⟩,⟨⟨Z717,Z4138,(R (R Z7551 u24 24) u88 88),Z717⟩,⟨Z1502,Z4965,Z1502,Z1502⟩,⟨Z2343,Z5842,Z2343,Z2343⟩,⟨(R u63 Z3235 63),Z6782,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z162,Z3521,(R (R Z6948 u24 24) u88 88),Z162⟩,⟨Z949,(R Z4462 u124 124),Z949,Z949⟩,⟨(R u38 Z1873 38),Z5179,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2550 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3747,Z7131,(R u1 Z415 1)⟩,⟨Z1168,Z4706,Z1168,Z1168⟩,⟨(R u38 Z2044 38),(R (R Z5350 u86 86) u124 124),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2840 127),(R (R Z6386 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z612,(R Z4008 u72 72),(R (R Z7407 u24 24) u88 88),Z612⟩,⟨Z1387,(R Z4885 u72 72),Z1387,Z1387⟩,⟨(R u44 Z2191 44),Z5656,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3128 63),Z6670,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4182 u124 124),Z7604,(R u15 Z741 15)⟩,⟨(R u90 Z1532 90),Z5008,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u38 Z2363 38),(R Z5860 u124 124),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3259 127),Z6807,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3265 63),Z6825,(R u1 Z9 1)⟩,⟨(R u79 Z746 79),Z4194,Z7612,(R u79 Z746 79)⟩,⟨Z1542,Z5036,Z1542,Z1542⟩,⟨Z2371,Z5865,Z2371,Z2371⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3531,(R (R Z6953 u24 24) u88 88),(R (R Z190 u72 72) u100 100)⟩,⟨Z965,Z4472,Z965,Z965⟩,⟨(R Z1918 u102 102),Z5186,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6131,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3761,Z7159,(R u65 Z437 65)⟩,⟨(R Z1179 u88 88),(R Z4716 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2050,(R Z5362 u86 86),Z2050,Z2050⟩,⟨(R u127 Z2850 127),(R (R Z6399 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4026 u72 72),Z7442,(R Z617 u108 108)⟩,⟨Z1393,(R Z4891 u72 72),Z1393,Z1393⟩,⟨Z2231,(R Z5691 u124 124),Z2231,Z2231⟩,⟨(R u127 Z3154 127),Z6714,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,Z6847,(R u65 Z32 65)⟩,⟨(R u15 Z764 15),(R Z4272 u86 86),Z7693,(R u15 Z764 15)⟩,⟨(R Z1630 u24 24),(R Z5056 u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2401,Z5986,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z238 65),Z3585,Z6992,(R u65 Z238 65)⟩,⟨(R u116 Z1005 116),Z4528,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 Z1936 38),Z5236,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2635 113),Z6186,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z486,Z3832,(R (R Z7206 u24 24) u88 88),Z486⟩,⟨(R u90 Z1316 90),(R Z4750 u72 72),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2115,(R Z5404 u86 86),Z2115,Z2115⟩,⟨(R u49 Z2920 49),Z6471,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4060 u86 86),(R (R Z7511 u24 24) u88 88),(R u79 Z659 79)⟩,⟨(R u90 Z1423 90),Z4914,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u44 Z2252 44),Z5737,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3200,(R (R Z6734 u24 24) u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,Z6890,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4318,Z7758,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1712,(R Z5083 u86 86),Z1712,Z1712⟩,⟨(R Z2503 u108 108),Z6034,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3642,Z7032,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1064,Z4630,Z1064,Z1064⟩,⟨Z2001,Z5295,Z2001,Z2001⟩,⟨(R u113 Z2733 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z507,Z3879,Z7251,Z507⟩,⟨(R u90 Z1332 90),(R (R Z4795 u72 72) u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2146,Z5463,Z2146,Z2146⟩,⟨Z2977,Z6546,Z2977,Z2977⟩⟩,⟨⟨Z704,Z4110,(R (R Z7532 u24 24) u88 88),Z704⟩,⟨Z1478,(R Z4941 u86 86),Z1478,Z1478⟩,⟨Z2316,Z5825,Z2316,Z2316⟩,⟨Z3221,Z6755,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,(R (R Z6932 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z924,Z4368,Z924,Z924⟩,⟨(R Z1814 u100 100),Z5141,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2534 113),Z6086,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z366,Z3701,(R (R Z7094 u24 24) u88 88),Z366⟩,⟨Z1096,Z4680,Z1096,Z1096⟩,⟨(R u38 Z2032 38),(R Z5316 u86 86),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z2801 u86 86),(R (R Z6358 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z565,(R Z3978 u72 72),(R (R Z7313 u24 24) u88 88),Z565⟩,⟨Z1363,(R Z4855 u72 72),Z1363,Z1363⟩,⟨Z2172,(R Z5606 u124 124),Z2172,Z2172⟩,⟨(R u63 Z3037 63),Z6615,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z722,Z4148,(R (R Z7563 u24 24) u88 88),Z722⟩,⟨Z1510,Z4987,Z1510,Z1510⟩,⟨(R u38 Z2350 38),(R Z5848 u124 124),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3242 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3269 63),Z6831,(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z4210,Z7635,(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5040 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2380,(R Z5872 u124 124),Z2380,Z2380⟩⟩,⟨⟨(R u1 Z200 1),Z3542,Z6960,(R u1 Z200 1)⟩,⟨Z970,Z4492,Z970,Z970⟩,⟨Z1923,(R Z5196 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2575 113),Z6139,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3765,(R (R Z7174 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1247,(R Z4724 u124 124),Z1247,Z1247⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5371 u86 86) u124 124),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6418,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4034 u72 72),(R (R Z7489 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1401,(R Z4895 u72 72),Z1401,Z1401⟩,⟨(R Z2238 u108 108),Z5697,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3165 127),Z6719,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,Z6854,(R u1 Z37 1)⟩,⟨(R u15 Z768 15),(R Z4288 u86 86),Z7733,(R u15 Z768 15)⟩,⟨Z1655,Z5068,Z1655,Z1655⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5996,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z255,Z3594,Z6997,Z255⟩,⟨(R u116 Z1016 116),Z4536,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u38 Z1940 38),Z5254,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z6199,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨Z492,Z3849,(R (R Z7211 u24 24) u88 88),Z492⟩,⟨(R u90 Z1320 90),(R Z4762 u72 72),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2131,(R Z5409 u86 86),Z2131,Z2131⟩,⟨(R u49 Z2932 49),Z6495,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z683,Z4072,(R (R Z7515 u24 24) u88 88),Z683⟩,⟨(R u90 Z1431 90),(R Z4921 u86 86),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z5742,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3208,Z6739,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3451,Z6901,(R u65 Z69 65)⟩,⟨Z864,Z4338,Z7774,Z864⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5087 u86 86),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2512 49),(R (R Z6047 u24 24) u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3665,(R (R Z7054 u24 24) u88 88),(R u15 Z314 15)⟩,⟨(R Z1072 u86 86),Z4640,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2007,(R Z5301 u124 124),Z2007,Z2007⟩,⟨(R u113 Z2744 113),Z6303,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3884,Z7288,(R u15 Z524 15)⟩,⟨(R u90 Z1336 90),(R Z4806 u72 72),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u44 Z2150 44),Z5490,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2991 u26 26),Z6563,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z708,Z4118,(R (R Z7538 u24 24) u88 88),Z708⟩,⟨Z1493,(R Z4949 u86 86),Z1493,Z1493⟩,⟨Z2326,(R Z5830 u124 124),Z2326,Z2326⟩,⟨Z3225,Z6762,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,Z6938,(R u65 Z130 65)⟩,⟨Z934,Z4440,Z934,Z934⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5167,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2538 113),Z6098,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3730,Z7100,(R Z377 u24 24)⟩,⟨Z1129,(R Z4688 u124 124),Z1129,Z1129⟩,⟨(R u36 Z2037 36),(R Z5324 u86 86),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6367 u24 24) u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z3988 u72 72) u86 86),(R (R Z7398 u24 24) u88 88),(R u44 Z581 44)⟩,⟨Z1370,(R Z4877 u72 72),Z1370,Z1370⟩,⟨Z2182,(R Z5636 u124 124),Z2182,Z2182⟩,⟨(R u127 Z3062 127),Z6630,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4168,Z7584,(R u15 Z730 15)⟩,⟨Z1520,Z4991,Z1520,Z1520⟩,⟨(R u38 Z2356 38),(R Z5852 u124 124),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3249 127),(R (R Z6797 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3273 63),Z6837,(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z4238,Z7648,(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5046,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2387,Z5957,Z2387,Z2387⟩⟩,⟨⟨(R u1 Z213 1),Z3559,Z6972,(R u1 Z213 1)⟩,⟨Z984,Z4500,Z984,Z984⟩,⟨(R u38 Z1928 38),(R Z5204 u86 86),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2610 49),Z6147,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z455,Z3774,Z7190,Z455⟩,⟨(R Z1260 u26 26),(R (R Z4735 u72 72) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2084,(R Z5393 u86 86),Z2084,Z2084⟩,⟨(R (R Z2885 u24 24) u52 52),Z6442,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z643,(R (R Z4042 u72 72) u124 124),(R (R Z7495 u24 24) u88 88),Z643⟩,⟨Z1411,(R (R Z4899 u72 72) u124 124),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5704,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3186,Z6723,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,Z6872,(R u1 Z41 1)⟩,⟨(R u79 Z790 79),(R Z4298 u86 86),Z7741,(R u79 Z790 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5072,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6007,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u38 Z263 38),Z3613,Z7003,(R u38 Z263 38)⟩,⟨Z1026,Z4542,Z1026,Z1026⟩,⟨(R u38 Z1944 38),Z5264,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z6210,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨Z498,Z3861,Z7219,Z498⟩,⟨(R u90 Z1324 90),(R Z4780 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2136,(R Z5414 u86 86),Z2136,Z2136⟩,⟨(R u113 Z2947 113),Z6510,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z691,Z4080,(R (R Z7521 u24 24) u88 88),Z691⟩,⟨(R Z1445 u124 124),Z4931,(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z5750 u124 124),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3212,Z6746,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,Z6906,(R u1 Z91 1)⟩,⟨Z887,Z4350,Z7801,Z887⟩,⟨(R u36 Z1770 36),Z5116,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2526 113),Z6059,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3675,(R (R Z7083 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1082,Z4652,Z1082,Z1082⟩,⟨Z2016,(R Z5305 u124 124),Z2016,Z2016⟩,⟨(R u38 Z2767 38),Z6318,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z543 79),Z3903,Z7295,(R u79 Z543 79)⟩,⟨(R u90 Z1340 90),(R Z4831 u72 72),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2154,Z5498,Z2154,Z2154⟩,⟨(R u90 Z3009 90),Z6576,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z713,(R Z4126 u86 86),(R (R Z7546 u24 24) u88 88),Z713⟩,⟨Z1497,Z4955,Z1497,Z1497⟩,⟨Z2339,Z5839,Z2339,Z2339⟩,⟨Z3229,(R (R Z6779 u24 24) u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3512,Z6945,(R u36 Z159 36)⟩,⟨Z938,Z4456,Z938,Z938⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5175,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2547 49),Z6110,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3739,Z7117,(R u1 Z408 1)⟩,⟨(R Z1153 u24 24),Z4698,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u38 (R u36 Z2041 36) 38),(R Z5345 u86 86),(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,⟨(R u63 Z2826 63),(R (R Z6374 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z602,(R Z4000 u72 72),(R (R Z7402 u24 24) u88 88),Z602⟩,⟨Z1377,(R Z4882 u72 72),Z1377,Z1377⟩,⟨(R Z2186 u108 108),(R Z5648 u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3093 u52 52),Z6659,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z735 15),Z4176,Z7597,(R u15 Z735 15)⟩,⟨(R u90 Z1527 90),Z5005,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2360,Z5857,Z2360,Z2360⟩,⟨(R u127 Z3254 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3294 127),Z6841,(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z4254 u86 86),Z7666,(R u15 Z760 15)⟩,⟨Z1606,Z5051,Z1606,Z1606⟩,⟨(R Z2396 u102 102),Z5970,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,Z6982,(R u65 Z227 65)⟩,⟨Z998,Z4510,Z998,Z998⟩,⟨(R u38 Z1932 38),Z5215,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6163,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R Z482 u26 26),Z3827,(R (R Z7202 u24 24) u88 88),(R Z482 u26 26)⟩,⟨(R u90 Z1267 90),(R Z4746 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2108,(R Z5400 u86 86),Z2108,Z2108⟩,⟨(R u116 Z2897 116),Z6458,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u79 Z648 79),Z4050,(R (R Z7502 u24 24) u88 88),(R u79 Z648 79)⟩,⟨(R Z1418 u26 26),(R Z4905 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u44 Z2248 44),Z5732,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3196,Z6729,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3395,Z6884,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4306 u86 86) u124 124),Z7750,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5077 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2495,Z6026,Z2495,Z2495⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3617,Z7012,(R (R Z295 u72 72) u102 102)⟩,⟨Z1045,Z4550,Z1045,Z1045⟩,⟨(R u38 Z1950 38),Z5288,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u49 Z2719 49),Z6235,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3873,Z7240,(R u90 Z502 90)⟩,⟨(R u90 Z1328 90),(R (R Z4786 u72 72) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2140 44),Z5436,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2956 113),Z6536,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z695,Z4100,(R (R Z7525 u24 24) u88 88),Z695⟩,⟨Z1465,(R Z4935 u124 124),Z1465,Z1465⟩,⟨Z2295,Z5819,Z2295,Z2295⟩,⟨Z3217,Z6751,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,Z6913,(R u65 Z115 65)⟩,⟨(R u90 Z905 90),Z4358,Z7839,(R u90 Z905 90)⟩,⟨Z1808,Z5131,Z1808,Z1808⟩,⟨(R u113 Z2530 113),Z6070,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3684,(R (R Z7087 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1086,(R Z4668 u124 124),Z1086,Z1086⟩,⟨Z2028,Z5309,Z2028,Z2028⟩,⟨Z2775,Z6335,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z551 79),Z3955,(R (R Z7308 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1349,(R Z4842 u72 72),Z1349,Z1349⟩,⟨Z2168,Z5601,Z2168,Z2168⟩,⟨(R u63 Z3023 63),Z6595,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z718,Z4140,(R (R Z7553 u24 24) u88 88),Z718⟩,⟨Z1503,Z4979,Z1503,Z1503⟩,⟨Z2344,Z5844,Z2344,Z2344⟩,⟨(R u63 Z3237 63),Z6783,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z175,Z3522,(R (R Z6949 u24 24) u88 88),Z175⟩,⟨Z950,(R Z4464 u124 124),Z950,Z950⟩,⟨Z1897,Z5180,Z1897,Z1897⟩,⟨(R u49 Z2551 49),Z6118,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3749,Z7133,(R u1 Z423 1)⟩,⟨Z1171,Z4708,Z1171,Z1171⟩,⟨(R u38 Z2045 38),(R Z5352 u86 86),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2841 127),(R (R Z6387 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4018 u72 72),(R (R Z7409 u24 24) u88 88),(R Z613 u108 108)⟩,⟨Z1388,(R Z4886 u72 72),Z1388,Z1388⟩,⟨(R u44 Z2197 44),Z5659,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3140 63),Z6695,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4184 u124 124),Z7605,(R u79 Z742 79)⟩,⟨(R u90 Z1533 90),Z5009,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2364,Z5861,Z2364,Z2364⟩,⟨(R u127 Z3260 127),Z6812,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32324 ok32324)
