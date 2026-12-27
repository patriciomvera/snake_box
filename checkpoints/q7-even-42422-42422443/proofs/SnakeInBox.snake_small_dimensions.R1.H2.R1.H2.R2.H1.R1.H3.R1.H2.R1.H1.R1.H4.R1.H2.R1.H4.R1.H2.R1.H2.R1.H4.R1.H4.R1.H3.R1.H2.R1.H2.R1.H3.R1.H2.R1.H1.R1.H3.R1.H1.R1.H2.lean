import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s21497 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551552344092) (lf 57349) (lf 57349)) (node (lf 4094107699) (lf 117655261069336) (lf 4094107699) (lf 4094107699)) (node (lf 1827031) (lf 14967046180) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 1044943972181000228) (lf 8658067569) (lf 8658067569))) (node (node (lf 1206973497100812292) (lf 107214866645050) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 94905178124558541550665754) (lf 7516979228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282196226605860044900) (lf 882810542942093372) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 945863679390810160) (lf 3359023) (lf 3359023))) (node (node (lf 4093878285) (lf 138546786795536) (lf 4093878285) (lf 4093878285)) (node (lf 1728707) (lf 1135007173199233078) (lf 1728707) (lf 1728707)) (node (lf 16846315731) (lf 1062924286098178056) (lf 16846315731) (lf 16846315731)) (node (lf 3309923) (lf 1062968271932588092) (lf 3309923) (lf 3309923))) (node (node (lf 101166412513416) (lf 105557411463192) (lf 101166412513416) (lf 101166412513416)) (node (lf 63227757748243) (lf 1135012667536048192) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615707) (lf 8117459182130410602508) (lf 8389615707) (lf 8389615707)) (lf 13086916624))) (node (node (node (lf 7158066364012550996100) (lf 138551552704636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 499749) (lf 119858042454044) (lf 499749) (lf 499749)) (node (lf 1876131) (lf 1098983323579875366) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 1062970465587003428) (lf 3219847) (lf 3219847))) (node (node (lf 26939175837705) (lf 13086916686) (lf 26939175837705) (lf 26939175837705)) (node (lf 35738222026781) (lf 138550009200764) (lf 35738222026781) (lf 35738222026781)) (node (lf 7181262891) (lf 1062957277017636932) (lf 7181262891) (lf 7181262891)) (node (lf 3473723) (lf 972878686527619122) (lf 3473723) (lf 3473723))) (node (node (lf 1826977) (lf 105564391079952) (lf 1826977) (lf 1826977)) (node (lf 13356277897) (lf 11543642196) (lf 13356277897) (lf 13356277897)) (node (lf 138554908754148) (lf 7453313342881852227592) (lf 138554908754148) (lf 138554908754148)) (node (lf 3506545) (lf 990910678431400004) (lf 3506545) (lf 3506545))) (node (node (lf 102815948431499) (lf 11275075608) (lf 102815948431499) (lf 102815948431499)) (node (lf 6241820741) (lf 1135026961187078234) (lf 6241820741) (lf 6241820741)) (node (lf 68727732019293) (lf 118758664650788) (lf 68727732019293) (lf 68727732019293)) (lf 13087604760))) (node (node (node (lf 4764803079) (lf 11543642147) (lf 4764803079) (lf 4764803079)) (node (lf 100617327796375) (lf 981880382318559260) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852630117) (lf 122610311200816) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 118758664699946) (lf 3326221) (lf 3326221))) (node (node (lf 5704491033) (lf 117660831318102) (lf 5704491033) (lf 5704491033)) (node (lf 138551150198956) (lf 1116998271979421760) (lf 138551150198956) (lf 138551150198956)) (node (lf 15906726061) (lf 122610043732050) (lf 15906726061) (lf 15906726061)) (node (lf 3162439) (lf 8560199075189475590194) (lf 3162439) (lf 3162439))) (node (node (lf 4362346521) (lf 819750793317302288) (lf 4362346521) (lf 4362346521)) (node (lf 1044953874094915720) (lf 837765195719196718) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16577781975) (lf 9002956938666584981512) (lf 16577781975) (lf 16577781975)) (node (lf 3506557) (lf 990910679370924114) (lf 3506557) (lf 3506557))) (node (node (lf 129754989961356) (lf 837765192095219736) (lf 129754989961356) (lf 129754989961356)) (node (lf 16644776150) (lf 1044957718224109576) (lf 16644776150) (lf 16644776150)) (node (lf 141304224719037) (lf 134148203610148) (lf 141304224719037) (lf 141304224719037)) (lf 117660831105048))) (node (node (node (lf 11342520453) (lf 878304194132918326) (lf 11342520453) (lf 11342520453)) (node (lf 8120639513) (lf 981890277923356700) (lf 8120639513) (lf 8120639513)) (node (lf 7047274535) (lf 1044957721042681906) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 1044932977064558640) (lf 3522847) (lf 3522847))) (node (node (lf 14429642887) (lf 138549404860528) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268019740704) (lf 136350717116512) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70926084153393) (lf 1099005867393450088) (lf 70926084153393) (lf 70926084153393)) (node (lf 3424599) (lf 1044953873154637880) (lf 3424599) (lf 3424599))) (node (node (lf 10847144907794593103878) (lf 119852807913488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613965) (lf 9150449851752004452406) (lf 1613965) (lf 1613965)) (node (lf 141303956283625) (lf 8707628891700623392780) (lf 141303956283625) (lf 141303956283625)) (lf 10938941456)) (node (node (lf 62126769446959) (lf 1116994970222805016) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725987057755) (lf 105014769303588) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 882808885621522468) (lf 2105591) (lf 2105591)) (lf 102265520603164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087637672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094058533) (lf 136347495694360) (lf 4094058533) (lf 4094058533)) (node (lf 12987084341976450695200) (lf 127558314950692) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 990902974870536228) (lf 8658034785) (lf 8658034785))) (node (node (lf 11610988683) (lf 102265521045562) (lf 11610988683) (lf 11610988683)) (node (lf 138001394393267) (lf 138546787516444) (lf 138001394393267) (lf 138001394393267)) (node (lf 1621361844068098148) (lf 122610043551804) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522863) (lf 1062957271447273520) (lf 3522863) (lf 3522863))) (node (node (lf 85837127663781805736280076) (lf 100059182235664) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940565910645915652) (lf 102266125025338) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121131123) (lf 8117333079141820743688) (lf 8121131123) (lf 8121131123)) (node (lf 3228009) (lf 8707908141265799938108) (lf 3228009) (lf 3228009))) (node (node (lf 1044936279962468488) (lf 119852807454744) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092909203) (lf 136347495596110) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255135803) (lf 8560280119092047478796) (lf 8255135803) (lf 8255135803)) (lf 13087014928))) (node (node (node (lf 2483101701) (lf 102266125443130) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 138549740404764) (lf 1499191) (lf 1499191)) (node (lf 1892515) (lf 891817740988891178) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 1099008059235991588) (lf 3318163) (lf 3318163))) (node (node (lf 10035244966473436872712) (lf 13087014990) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 68723570860061) (lf 95668786593838) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943819) (lf 909835989198389318) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 7231970451485188653106) (lf 3408193) (lf 3408193))) (node (node (lf 1237135) (lf 136350717116432) (lf 1237135) (lf 1237135)) (node (lf 15638143175) (lf 119858310938714) (lf 15638143175) (lf 15638143175)) (node (lf 8121147495) (lf 8707691939896383438856) (lf 8121147495) (lf 8121147495)) (node (lf 3252619) (lf 8560280149878373056580) (lf 3252619) (lf 3252619))) (node (node (lf 8633913991695816810658) (lf 95669054717976) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1761367) (lf 122606687084582) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 1098971775351734308) (lf 68727329366077) (lf 68727329366077)) (lf 107214061027352))) (node (node (node (lf 10134560903) (lf 136350985904248) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925142) (lf 1135002771930857500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564517) (lf 1004403883919212594) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 9002857878166480322602) (lf 3490065) (lf 3490065))) (node (node (lf 696349) (lf 119859854442586) (lf 696349) (lf 696349)) (node (lf 516155) (lf 117659019165780) (lf 516155) (lf 516155)) (node (lf 1135037413930598572) (lf 1099000918718709842) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3195211) (lf 1062968271261499442) (lf 3195211) (lf 3195211))) (node (node (lf 6510092321) (lf 1135002771930857488) (lf 6510092321) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 9150449847353957941294) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2039929) (lf 8707908112678497615880) (lf 2039929) (lf 2039929)) (node (lf 3408255) (lf 9003056058540317540434) (lf 3408255) (lf 3408255))) (node (node (lf 61026049810471) (lf 95665028186136) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133398212635) (lf 105012756086796) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104664395965) (lf 891810587452260388) (lf 139104664395965) (lf 139104664395965)) (lf 13087146008))) (node (node (node (lf 2885902347) (lf 107214598209590) (lf 2885902347) (lf 2885902347)) (node (lf 136901614297257) (lf 1135012667535654940) (lf 136901614297257) (lf 136901614297257)) (node (lf 16040927463) (lf 1004406083345154104) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 882806686598234160) (lf 3309861) (lf 3309861))) (node (node (lf 10330428900450345598984) (lf 1879244816) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1153027620231151800) (lf 1135043456814514296) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990771) (lf 6936606350433440595976) (lf 1990771) (lf 1990771)) (node (lf 3391835) (lf 7305793462074738245692) (lf 3391835) (lf 3391835))) (node (node (lf 127005338443943) (lf 119853210615824) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611397) (lf 9298023806540972556346) (lf 15906611397) (lf 15906611397)) (node (lf 136905641238713) (lf 7231925394598193938444) (lf 136905641238713) (lf 136905641238713)) (lf 11275624464)) (node (node (lf 1466419) (lf 1116998268757737496) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 105015708942372) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 990895278289027108) (lf 2056439) (lf 2056439)) (lf 10939383836)))) (node (node (node (node (lf 1597573) (lf 105564391891008) (lf 1597573) (lf 1597573)) (node (lf 7852154917) (lf 1135043453861691416) (lf 7852154917) (lf 7852154917)) (node (lf 876647) (lf 860285396503117862) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 118761349333028) (lf 8657838145) (lf 8657838145))) (node (node (lf 5301739535) (lf 105564055650368) (lf 5301739535) (lf 5301739535)) (node (lf 138001260109995) (lf 105564660367424) (lf 138001260109995) (lf 138001260109995)) (node (lf 136904835899561) (lf 909834889686761540) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359031) (lf 990907372917112880) (lf 3359031) (lf 3359031))) (node (node (lf 778267) (lf 6442680336) (lf 778267) (lf 778267)) (node (lf 56630687948871) (lf 105564659908672) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389566549) (lf 846751500763267080) (lf 8389566549) (lf 8389566549)) (node (lf 3195245) (lf 8117477227315245695044) (lf 3195245) (lf 3195245))) (node (node (lf 58827831894059) (lf 138546786828312) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 119854284357716) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 846767993437601828) (lf 16980598971) (lf 16980598971)) (lf 136352529055760))) (node (node (node (lf 4630618117) (lf 105564659540032) (lf 4630618117) (lf 4630618117)) (node (lf 65424633159703) (lf 11543511068) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990851) (lf 105015306240048) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 7231925408891845099558) (lf 3211529) (lf 3211529))) (node (node (lf 679955) (lf 117660831105108) (lf 679955) (lf 679955)) (node (lf 8389107741) (lf 864791195288076342) (lf 8389107741) (lf 8389107741)) (node (lf 9224444023324234301610) (lf 1044957722384859206) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522881) (lf 9002857882564526833714) (lf 3522881) (lf 3522881))) (node (node (lf 1826959) (lf 102266124582928) (lf 1826959) (lf 1826959)) (node (lf 1908933) (lf 136350985551968) (lf 1908933) (lf 1908933)) (node (lf 7986896951) (lf 8560136001704948105224) (lf 7986896951) (lf 7986896951)) (node (lf 3506553) (lf 9003056050843736145988) (lf 3506553) (lf 3506553))) (node (node (lf 103915460059277) (lf 11543412760) (lf 103915460059277) (lf 103915460059277)) (node (lf 12618104422856248573974) (lf 105012487553032) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419772) (lf 107756703318052) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 107214866432024))) (node (node (node (lf 13356032135) (lf 878307492130979886) (lf 13356032135) (lf 13356032135)) (node (lf 4362543159) (lf 1116992771199516700) (lf 4362543159) (lf 4362543159)) (node (lf 15638241477) (lf 1004410480989077554) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 8707746001783609655338) (lf 3490073) (lf 3490073))) (node (node (lf 1677910023) (lf 10939662432) (lf 1677910023) (lf 1677910023)) (node (lf 1564859) (lf 136350717116500) (lf 1564859) (lf 1564859)) (node (lf 7449731119) (lf 134154915668084) (lf 7449731119) (lf 7449731119)) (node (lf 3408207) (lf 9003056040948131495986) (lf 3408207) (lf 3408207))) (node (node (lf 319523) (lf 1116992771199516688) (lf 319523) (lf 319523)) (node (lf 1810635) (lf 963865985285799982) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164280) (lf 118756651335692) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 3539327) (lf 9003056064037875679324) (lf 3539327) (lf 3539327))) (node (node (lf 131403384971431) (lf 100061195714584) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357895706) (lf 118760074739724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 1062947375842476068) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 138551552344088))) (node (node (node (lf 11476770955) (lf 107214598307894) (lf 11476770955) (lf 11476770955)) (node (lf 136352328261814) (lf 119852807913500) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040911015) (lf 1004411580903374904) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 1098979471933243440) (lf 3227943) (lf 3227943))) (node (node (lf 3959644179) (lf 100059182202896) (lf 3959644179) (lf 3959644179)) (node (lf 1597507) (lf 95669055029294) (lf 1597507) (lf 1597507)) (node (lf 7986896947) (lf 74770012209160) (lf 7986896947) (lf 7986896947)) (node (lf 3408225) (lf 8707746011679214305340) (lf 3408225) (lf 3408225))) (node (node (lf 8486322024707362447522) (lf 136347495825424) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1062970471896088716) (lf 105559559405632) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136904835801273) (lf 9002812825677532119052) (lf 136904835801273) (lf 136904835801273)) (lf 107214061027344)) (node (node (lf 133603213631667) (lf 117653516222488) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718556701) (lf 107764957872164) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 945863679390810148) (lf 2023663) (lf 2023663)) (lf 119859854393372)))) (node (node (node (node (lf 1204363) (lf 13087604832) (lf 1204363) (lf 1204363)) (node (lf 7852236857) (lf 105564391079964) (lf 7852236857) (lf 7852236857)) (node (lf 1892581) (lf 1004411579695415334) (lf 1892581) (lf 1892581)) (node (lf 141304157634752) (lf 127557845188644) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 11745222795) (lf 107215269527616) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150619963546) (lf 119858311528538) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8255283307) (lf 122610043617348) (lf 8255283307) (lf 8255283307)) (node (lf 3522871) (lf 1098999263142838320) (lf 3522871) (lf 3522871))) (node (node (lf 1319067) (lf 11544100880) (lf 1319067) (lf 1319067)) (node (lf 14430036103) (lf 11543642190) (lf 14430036103) (lf 14430036103)) (node (lf 1135043461982863588) (lf 8117369107938839773192) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3285391) (lf 8117513256112264724548) (lf 3285391) (lf 3285391))) (node (node (lf 10994736881380117200906) (lf 102265856147480) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135158341) (lf 136347495694420) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250171) (lf 1062940778772611108) (lf 16846250171) (lf 16846250171)) (lf 4496523288))) (node (node (node (lf 9463472261) (lf 13087637588) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407757334) (lf 819750793317302300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315726437) (lf 108864469516336) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 972885282792177702) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 13087146068) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472877) (lf 102265856360506) (lf 139101174472877) (lf 139101174472877)) (node (lf 13429788193594314408036) (lf 1004423676739420234) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227973) (lf 8707746006181656166450) (lf 3227973) (lf 3227973))) (node (node (lf 2214830097) (lf 11543511056) (lf 2214830097) (lf 2214830097)) (node (lf 15637979273) (lf 1135043457082949752) (lf 15637979273) (lf 15637979273)) (node (lf 16712130775) (lf 8560172030501967134728) (lf 16712130775) (lf 16712130775)) (node (lf 3375485) (lf 9003074066341757288518) (lf 3375485) (lf 3375485))) (node (node (lf 103365704237196) (lf 11543642136) (lf 103365704237196) (lf 103365704237196)) (node (lf 9076798002144061571222) (lf 1004410478170505224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067245805) (lf 14495907876) (lf 139105067245805) (lf 139105067245805)) (lf 5637431320))) (node (node (node (lf 1188963496369373188) (lf 107214061436974) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 66524816023607) (lf 102262098051100) (lf 66524816023607) (lf 66524816023607)) (node (lf 1099008067021611204) (lf 122610043469874) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3359007) (lf 882803388063301680) (lf 3359007) (lf 3359007))) (node (node (lf 5838921751) (lf 138549404860512) (lf 5838921751) (lf 5838921751)) (node (lf 35738222010417) (lf 1135024765116842070) (lf 35738222010417) (lf 35738222010417)) (node (lf 62129856946281) (lf 1062972122370768988) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539279) (lf 972885284000137272) (lf 3539279) (lf 3539279))) (node (node (lf 1466531) (lf 105559559241744) (lf 1466531) (lf 1466531)) (node (lf 14832722061) (lf 1135002771931398190) (lf 14832722061) (lf 14832722061)) (node (lf 136905775554777) (lf 1098955282677268492) (lf 136905775554777) (lf 136905775554777)) (lf 13086916643)) (node (node (lf 1071961176664260750) (lf 1135007169977434136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 1044957718492545036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 990893079265738788) (lf 1056887) (lf 1056887)) (lf 13087637532))) (node (node (node (lf 7453250302387237781643) (lf 1116999922186387510) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33539064487979) (lf 138546787287068) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076870068535266164902) (lf 1044940129259290680) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195179) (lf 1044938474622779440) (lf 3195179) (lf 3195179))) (node (node (lf 12550627467) (lf 117653515730960) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 100067101540406) (lf 680003) (lf 680003)) (node (lf 16443662547) (lf 882780298319003656) (lf 16443662547) (lf 16443662547)) (node (lf 3514795) (lf 8560199080687033729084) (lf 3514795) (lf 3514795))) (node (node (lf 101716168335497) (lf 11542954008) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 981890278326222912) (lf 1728595) (lf 1728595)) (node (lf 9445854497302006923448) (lf 972885281047347212) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 105564055535632)) (node (node (lf 1089973376620322978) (lf 136347495596056) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778331) (lf 111063492804644) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 1062957271447273508) (lf 1958079) (lf 1958079)) (lf 13087146012))))) (node (node (node (node (node (lf 90117) (lf 11544100899) (lf 90117) (lf 90117)) (node (lf 3825623077) (lf 119853210615832) (lf 3825623077) (lf 3825623077)) (node (lf 1585337444088922204) (lf 120959097602084) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067553) (lf 1062958370958917668) (lf 8658067553) (lf 8658067553))) (node (node (lf 1206980094371930122) (lf 981891933633462330) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 94905178124558541550600218) (lf 136347495694364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1621357445551800420) (lf 1004410481660166204) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3408175) (lf 118760409694256) (lf 3408175) (lf 3408175))) (node (node (lf 6241361933) (lf 11274518544) (lf 6241361933) (lf 6241361933)) (node (lf 1613893) (lf 864793394579767354) (lf 1613893) (lf 1613893)) (node (lf 16846315699) (lf 1098953083654012936) (lf 16846315699) (lf 16846315699)) (node (lf 3342691) (lf 1098997068951617596) (lf 3342691) (lf 3342691))) (node (node (lf 127555698237606) (lf 5234720792) (lf 127555698237606) (lf 127555698237606)) (node (lf 102158438002440724053245970) (lf 9298276011418640646208) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615675) (lf 8560181039900245147660) (lf 8389615675) (lf 8389615675)) (lf 117660831105040))) (node (node (node (lf 1089541) (lf 107214062059566) (lf 1089541) (lf 1089541)) (node (lf 7852236837) (lf 11275075612) (lf 7852236837) (lf 7852236837)) (node (lf 1925351) (lf 1099000915765919782) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 1098999263142838308) (lf 3227907) (lf 3227907))) (node (node (lf 10035172900632860393480) (lf 117660831105102) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723839311931) (lf 819750800967778350) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040960235) (lf 1062972120760156228) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 8117396152626348228658) (lf 3506491) (lf 3506491))) (node (node (lf 1269911) (lf 11274977296) (lf 1269911) (lf 1269911)) (node (lf 1777863) (lf 136350985551956) (lf 1777863) (lf 1777863)) (node (lf 138555110105316) (lf 7748461248061741924360) (lf 138555110105316) (lf 138555110105316)) (node (lf 3539313) (lf 1044953873959944260) (lf 3539313) (lf 3539313))) (node (node (lf 129205167038635) (lf 11275206680) (lf 129205167038635) (lf 129205167038635)) (node (lf 7852499029) (lf 136347495825504) (lf 7852499029) (lf 7852499029)) (node (lf 68727732019261) (lf 990885382684229668) (lf 68727732019261) (lf 68727732019261)) (lf 11544059928))) (node (node (node (lf 2617434119) (lf 11544060016) (lf 2617434119) (lf 2617434119)) (node (lf 135801968418983) (lf 95663954444316) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315693637) (lf 129755190755376) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 6936777505910978658346) (lf 3375377) (lf 3375377))) (node (node (lf 204805) (lf 1117010366271782998) (lf 204805) (lf 204805)) (node (lf 138551351550124) (lf 1135012670488936512) (lf 138551351550124) (lf 138551351550124)) (node (lf 16980484325) (lf 1004423677276291154) (lf 16980484325) (lf 16980484325)) (node (lf 3293511) (lf 9002920932959310135346) (lf 3293511) (lf 3293511))) (node (node (lf 6509830169) (lf 95663149137936) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 864786791604420654) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 990910674404868104) (lf 16577781943) (lf 16577781943)) (node (lf 3539325) (lf 1062968273408983122) (lf 3539325) (lf 3539325))) (node (node (lf 1433647) (lf 864786790262095896) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 1062954524547579912) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 828760191729549348) (lf 141304224653501) (lf 141304224653501)) (lf 119859854393368))) (node (node (node (lf 92368171745412) (lf 864791194952532022) (lf 92368171745412) (lf 92368171745412)) (node (lf 66524816023577) (lf 105559559241756) (lf 66524816023577) (lf 66524816023577)) (node (lf 7986798663) (lf 1062954527366152242) (lf 7986798663) (lf 7986798663)) (node (lf 3178789) (lf 1062947375842476080) (lf 3178789) (lf 3178789))) (node (node (lf 14429905047) (lf 138551552344176) (lf 14429905047) (lf 14429905047)) (node (lf 106115557171361) (lf 138549740404832) (lf 106115557171361) (lf 106115557171361)) (node (lf 13577380161132323242088) (lf 630578717038575624) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490135) (lf 1062968271664152632) (lf 3490135) (lf 3490135))) (node (node (lf 10847144912192639614982) (lf 6443139088) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1941725) (lf 100063075106870) (lf 1941725) (lf 1941725)) (node (lf 141303956283609) (lf 846753699786522636) (lf 141303956283609) (lf 141303956283609)) (lf 13086425104)) (node (node (lf 62125695688721) (lf 1135009369000722456) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332555816989) (lf 12818186276) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 891816085010481188) (lf 2105583) (lf 2105583)) (lf 107214866432028)))) (node (node (node (node (lf 1106053) (lf 107214062026798) (lf 1106053) (lf 1106053)) (node (lf 499763) (lf 138546787385368) (lf 499763) (lf 499763)) (node (lf 1585337444088922144) (lf 129755190755364) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034753) (lf 1044946171204288548) (lf 8658034753) (lf 8658034753))) (node (node (lf 11610988677) (lf 107214866874426) (lf 11610988677) (lf 11610988677)) (node (lf 138001394393259) (lf 1135043453861691420) (lf 138001394393259) (lf 138001394393259)) (node (lf 16712016103) (lf 1099000917242314812) (lf 16712016103) (lf 16712016103)) (node (lf 3211569) (lf 1098986069003108400) (lf 3211569) (lf 3211569))) (node (node (lf 270359) (lf 105557411463184) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 105564659630144) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727597867093) (lf 8560054936911655288840) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309929) (lf 972886384317087812) (lf 3309929) (lf 3309929))) (node (node (lf 127555698237576) (lf 6442680344) (lf 127555698237576) (lf 127555698237576)) (node (lf 1089990970954113218) (lf 138546787287118) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599027) (lf 9003001976861882023948) (lf 16980599027) (lf 16980599027)) (lf 10939662352))) (node (node (node (lf 4630585349) (lf 107214867365946) (lf 4630585349) (lf 4630585349)) (node (lf 31339772796967) (lf 100067101294620) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 118760074985514) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 828753594659766310) (lf 3326211) (lf 3326211))) (node (node (lf 10035244966473436856328) (lf 13087146062) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 4362575901) (lf 95668786692142) (lf 4362575901) (lf 4362575901)) (node (lf 16040943787) (lf 1004418178912763974) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 972880885550907442) (lf 3440961) (lf 3440961))) (node (node (lf 1564823) (lf 138549740404752) (lf 1564823) (lf 1564823)) (node (lf 14564253833) (lf 1117012565899018330) (lf 14564253833) (lf 14564253833)) (node (lf 8121147479) (lf 7231970428395444469768) (lf 8121147479) (lf 8121147479)) (node (lf 3375481) (lf 8707854102468317904964) (lf 3375481) (lf 3375481))) (node (node (lf 8633859947400709554314) (lf 100067101294616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 65426780905495) (lf 107764958093380) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329235005) (lf 97859890708516) (lf 68727329235005) (lf 68727329235005)) (lf 100066497314840))) (node (node (node (lf 11208302727) (lf 136352529481848) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651826838) (lf 100061195714588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778560549) (lf 860290894866645042) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 7453367404769078444074) (lf 3522833) (lf 3522833))) (node (node (lf 10182981046451145162756) (lf 119859854573658) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 516151) (lf 119858042454100) (lf 516151) (lf 516151)) (node (lf 1957999) (lf 122610312216668) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 1098997068280528946) (lf 3244363) (lf 3244363))) (node (node (lf 1573025) (lf 864791188308672528) (lf 1573025) (lf 1573025)) (node (lf 12175328519691862294538) (lf 9298023799943902789678) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13872528070710259515496) (lf 76969035464716) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3441023) (lf 1098999269853921372) (lf 3441023) (lf 3441023))) (node (node (lf 91277957943850287122169870) (lf 1116988373152940056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 67626072629275) (lf 860285394758287372) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345131228) (lf 909824986230177828) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 136350381572120))) (node (node (node (lf 5033517067) (lf 963870386754863158) (lf 5033517067) (lf 5033517067)) (node (lf 136902151184553) (lf 5637783580) (lf 136902151184553) (lf 136902151184553)) (node (lf 16577798375) (lf 882810542673657912) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 891813885987192880) (lf 3326245) (lf 3326245))) (node (node (lf 1269787) (lf 11274485776) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545760) (lf 819750801236213806) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852679251) (lf 7231754255613330292744) (lf 7852679251) (lf 7852679251)) (node (lf 3490139) (lf 7748515319844572790844) (lf 3490139) (lf 3490139))) (node (node (lf 100616656707719) (lf 1135026961187029008) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832672909) (lf 1135009369000935482) (lf 14832672909) (lf 14832672909)) (node (lf 136905641107641) (lf 972875385442549772) (lf 136905641107641) (lf 136905641107641)) (lf 13087604752)) (node (node (lf 3959873587) (lf 1135012667535654936) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057749) (lf 122607894986788) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 1044938474622779428) (lf 2056431) (lf 2056431)) (lf 13086916636)))) (node (node (node (node (lf 1138823) (lf 13087604814) (lf 1138823) (lf 1138823)) (node (lf 958515) (lf 11544100892) (lf 958515) (lf 958515)) (node (lf 843843) (lf 1004400584578973734) (lf 843843) (lf 843843)) (node (lf 17249050873) (lf 990907372917112868) (lf 17249050873) (lf 17249050873))) (node (node (lf 5301723147) (lf 107215269298240) (lf 5301723147) (lf 5301723147)) (node (lf 7010609527555859234970) (lf 11544100942) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638241449) (lf 945863686705791044) (lf 15638241449) (lf 15638241449)) (node (lf 3408183) (lf 1098993765584617520) (lf 3408183) (lf 3408183))) (node (node (lf 188431) (lf 7516422160) (lf 188431) (lf 188431)) (node (lf 47834057990151) (lf 1116998272247857216) (lf 47834057990151) (lf 47834057990151)) (node (lf 112434676557187077582389332) (lf 118756382998536) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3244397) (lf 8560199085085080240196) (lf 3244397) (lf 3244397))) (node (node (lf 10994520702000933650442) (lf 11544100888) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132995625029) (lf 1117012562409111636) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 118758396182564) (lf 16846315739) (lf 16846315739)) (lf 138549404860432))) (node (node (node (lf 303109) (lf 11544059982) (lf 303109) (lf 303109)) (node (lf 93694038668630720082395158) (lf 11543642140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990819) (lf 105015977410608) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 9002812839971183280166) (lf 3227913) (lf 3227913))) (node (node (lf 3422773267) (lf 119859854393428) (lf 3422773267) (lf 3422773267)) (node (lf 106115557187757) (lf 963870387090407478) (lf 106115557187757) (lf 106115557187757)) (node (lf 1941613) (lf 1099000917913403462) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 972885283597484082) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627507527822) (lf 105564659515408) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613961) (lf 138550008840288) (lf 1613961) (lf 1613961)) (node (lf 7986667575) (lf 8707709954294892953608) (lf 7986667575) (lf 7986667575)) (node (lf 3539321) (lf 9003074065242245660740) (lf 3539321) (lf 3539321))) (node (node (lf 130304812884139) (lf 117659287601176) (lf 130304812884139) (lf 130304812884139)) (node (lf 135804250415315) (lf 122604673597448) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672658288700) (lf 108856349163556) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 105564055535640))) (node (node (node (lf 1122313) (lf 107214061289518) (lf 1122313) (lf 1122313)) (node (lf 3825655833) (lf 1135007169977434140) (lf 3825655833) (lf 3825655833)) (node (lf 16443613413) (lf 1004411580500721714) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 8707908131370195288106) (lf 3375389) (lf 3375389))) (node (node (lf 3691192343) (lf 13087146080) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 138549740404820) (lf 1564855) (lf 1564855)) (node (lf 16040943791) (lf 134155385634932) (lf 16040943791) (lf 16040943791)) (node (lf 3440975) (lf 9003074055346641010738) (lf 3440975) (lf 3440975))) (node (node (lf 352291) (lf 1135007169977434128) (lf 352291) (lf 352291)) (node (lf 1941707) (lf 95665028595758) (lf 1941707) (lf 1941707)) (node (lf 13872528070710259417144) (lf 990868890009763852) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 13086515228) (lf 9003074085033454960744) (lf 13086515228) (lf 13086515228))) (node (node (lf 131403384938639) (lf 100062001020952) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675210) (lf 122610043158540) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9335178535360133824700) (lf 1098976173398310948) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 11275624476))) (node (node (node (lf 11476787339) (lf 100066497790006) (lf 11476787339) (lf 11476787339)) (node (lf 136351858475176) (lf 6443139100) (lf 136351858475176) (lf 136351858475176)) (node (lf 16577781959) (lf 1004418177973239864) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 882808885621522480) (lf 3309863) (lf 3309863))) (node (node (lf 6107389979) (lf 102258473893904) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 95669055258670) (lf 565315) (lf 565315)) (node (lf 7718199347) (lf 801715503818375176) (lf 7718199347) (lf 7718199347)) (node (lf 3440993) (lf 9002893916859104002108) (lf 3440993) (lf 3440993))) (node (node (lf 8486285992611741450374) (lf 138546787516432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 61028197556295) (lf 105560633147456) (lf 61028197556295) (lf 61028197556295)) (node (lf 9445854497302812360920) (lf 972878683977482252) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 100066497314832)) (node (node (lf 133602945163411) (lf 119852807913496) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980353243) (lf 122608700391460) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 118760409694244) (lf 2023647) (lf 2023647)) (lf 10939531292)))) (node (node (node (node (lf 1597579) (lf 11275624560) (lf 1597579) (lf 1597579)) (node (lf 466981) (lf 11274928156) (lf 466981) (lf 466981)) (node (lf 1925349) (lf 1004418176765280294) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 129756868476964) (lf 3162371) (lf 3162371))) (node (node (lf 11745222791) (lf 1116998271643877440) (lf 11745222791) (lf 11745222791)) (node (lf 9224227823600260169882) (lf 11544100960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742795) (lf 1004423676336767044) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 1099005860212703280) (lf 3359035) (lf 3359035))) (node (node (lf 1319063) (lf 95668786282512) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 136350985551950) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135043461982863588) (lf 8560090965708674318344) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3375473) (lf 8560235113882099269700) (lf 3375473) (lf 3375473))) (node (node (lf 102816082665643) (lf 105564391079960) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704933445) (lf 138546787385428) (lf 5704933445) (lf 5704933445)) (node (lf 16846119099) (lf 93461709930532) (lf 16846119099) (lf 16846119099)) (lf 13086457880))) (node (node (node (lf 107761535877253) (lf 119859855065178) (lf 107761535877253) (lf 107761535877253)) (node (lf 101717107957927) (lf 864786790262095900) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852597349) (lf 111063492804656) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 8560172046994641551398) (lf 3195149) (lf 3195149))) (node (node (lf 14161436819) (lf 136352529055828) (lf 14161436819) (lf 14161436819)) (node (lf 105565801365676) (lf 1116994973444538426) (lf 105565801365676) (lf 105565801365676)) (node (lf 1639371844329750628) (lf 1044946177043005514) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3260741) (lf 9002893911361545863218) (lf 3260741) (lf 3260741))) (node (node (lf 4362346525) (lf 11543642128) (lf 4362346525) (lf 4362346525)) (node (lf 1908953) (lf 819750795330633774) (lf 1908953) (lf 1908953)) (node (lf 16712130743) (lf 8707745983091911983112) (lf 16712130743) (lf 16712130743)) (node (lf 3391869) (lf 8117513259410799607882) (lf 3391869) (lf 3391869))) (node (node (lf 129754989961386) (lf 136350985551896) (lf 129754989961386) (lf 129754989961386)) (node (lf 9076798002144061472918) (lf 1004411577682149384) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245757) (lf 120952453464100) (lf 139105067245757) (lf 139105067245757)) (lf 5637693464))) (node (node (node (lf 1188963496839159814) (lf 107214061568046) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 66524279136281) (lf 1116994970222805020) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892455) (lf 990896933328093234) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 891810587452260400) (lf 3440927) (lf 3440927))) (node (node (lf 12282159251) (lf 138551552344160) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288241712) (lf 119858042503258) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129856913457) (lf 1099000919389798492) (lf 62129856913457) (lf 62129856913457)) (node (lf 3162451) (lf 8117450199120411656248) (lf 3162451) (lf 3162451))) (node (node (lf 1315106069256880132) (lf 105560632983568) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15906463885) (lf 837769593765707830) (lf 15906463885) (lf 15906463885)) (node (lf 136905775554745) (lf 8560036924712169029644) (lf 136905775554745) (lf 136905775554745)) (lf 117660831105059)) (node (node (lf 1071961176664227982) (lf 102260219002904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956382669815962) (lf 1062954524816015372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 1044936275599491108) (lf 1007735) (lf 1007735)) (lf 95668450738204))) (node (node (node (lf 1155085) (lf 1135007172595253302) (lf 1155085) (lf 1155085)) (node (lf 67623924949035) (lf 119853210615836) (lf 67623924949035) (lf 67623924949035)) (node (lf 1908841) (lf 1044957721445335096) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 1062952873400696880) (lf 3244331) (lf 3244331))) (node (node (lf 14698111115) (lf 6442647568) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 100067101638710) (lf 1614019) (lf 1614019)) (node (lf 16443662515) (lf 118756382900232) (lf 16443662515) (lf 16443662515)) (node (lf 3539297) (lf 972892980850081852) (lf 3539297) (lf 3539297))) (node (node (lf 128105521160359) (lf 95660598853656) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033618231379) (lf 105560633245760) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445854496202495295672) (lf 8560172032700990390284) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 107215269134352)) (node (node (lf 1089971177395601554) (lf 138546787287064) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778327) (lf 122609640030244) (lf 778327) (lf 778327)) (node (lf 1827007) (lf 1098986069003108388) (lf 1827007) (lf 1827007)) (lf 136350381572124))))) (node (node (node (node (node (lf 286725) (lf 11544101027) (lf 286725) (lf 286725)) (node (lf 466995) (lf 1135026961187029016) (lf 466995) (lf 466995)) (node (lf 1585320401457348640) (lf 122610311200804) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067521) (lf 1098987168514752548) (lf 8658067521) (lf 8658067521))) (node (node (lf 1206980094170578948) (lf 102265520914490) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103916399648939) (lf 138546787385372) (lf 103916399648939) (lf 103916399648939)) (node (lf 1621361843598311524) (lf 1004418178241675324) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3457327) (lf 990899676335603760) (lf 3457327) (lf 3457327))) (node (node (lf 6241624093) (lf 11542954000) (lf 6241624093) (lf 6241624093)) (node (lf 1459212463387459588) (lf 102266124795962) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16309182643) (lf 8707610875103090622472) (lf 16309182643) (lf 16309182643)) (node (lf 3178857) (lf 8560280145480326545468) (lf 3178857) (lf 3178857))) (node (node (lf 127554691580040) (lf 5637373976) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020455122562727954) (lf 119852807913550) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332443) (lf 990910674673303564) (lf 8255332443) (lf 8255332443)) (lf 119857706909712))) (node (node (node (lf 872488965) (lf 100067102187574) (lf 872488965) (lf 872488965)) (node (lf 958525) (lf 11275206684) (lf 958525) (lf 958525)) (node (lf 1990887) (lf 860288695306485802) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 1062977062656868388) (lf 3252619) (lf 3252619))) (node (node (lf 10035244958226898321416) (lf 119859854393422) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4094124061) (lf 837765199477293102) (lf 4094124061) (lf 4094124061)) (node (lf 16846266603) (lf 1098986074036666436) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 8707691962986127622194) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 11275075600) (lf 1269903) (lf 1269903)) (node (lf 1908935) (lf 138550008840276) (lf 1908935) (lf 1908935)) (node (lf 2023543) (lf 972878683709046792) (lf 2023543) (lf 2023543)) (node (lf 3277173) (lf 1062968272469459012) (lf 3277173) (lf 3277173))) (node (node (lf 102816082649227) (lf 136350717116440) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852433477) (lf 138546787516512) (lf 7852433477) (lf 7852433477)) (node (lf 70926889558077) (lf 1044928579017981988) (lf 70926889558077) (lf 70926889558077)) (lf 13087637528))) (node (node (node (lf 4765048839) (lf 11543642179) (lf 4765048839) (lf 4765048839)) (node (lf 7010591510958326464662) (lf 95665028186140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693605) (lf 134153237332016) (lf 7315693605) (lf 7315693605)) (node (lf 3408145) (lf 7231925411090868355114) (lf 3408145) (lf 3408145))) (node (node (lf 696345) (lf 1135024766928781398) (lf 696345) (lf 696345)) (node (lf 1564735) (lf 11274977358) (lf 1564735) (lf 1564735)) (node (lf 15906676909) (lf 1044957723190165586) (lf 15906676909) (lf 15906676909)) (node (lf 3342663) (lf 990910677223440434) (lf 3342663) (lf 3342663))) (node (node (lf 4362346513) (lf 95663954444304) (lf 4362346513) (lf 4362346513)) (node (lf 58829979639883) (lf 7896071250339426730030) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577650871) (lf 8560280116893024223240) (lf 16577650871) (lf 16577650871)) (node (lf 3359103) (lf 1098997070428012626) (lf 3359103) (lf 3359103))) (node (node (lf 26941189349415) (lf 95663149137944) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133398278219) (lf 1099000913752653832) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527069) (lf 846774590507466788) (lf 139104664527069) (lf 139104664527069)) (lf 13087014936))) (node (node (node (lf 2885787659) (lf 878307492667850806) (lf 2885787659) (lf 2885787659)) (node (lf 106115288719529) (lf 105560632983580) (lf 106115288719529) (lf 106115288719529)) (node (lf 7986798631) (lf 1098983324385181746) (lf 7986798631) (lf 7986798631)) (node (lf 3195173) (lf 1098976173398310960) (lf 3195173) (lf 3195173))) (node (node (lf 963870385950048390) (lf 1135043456478969976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 141300197728441) (lf 136350717116528) (lf 141300197728441) (lf 141300197728441)) (node (lf 13577380161132323242032) (lf 6272523563778688778248) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3539287) (lf 1098997068683182136) (lf 3539287) (lf 3539287))) (node (node (lf 100617059377319) (lf 7516880912) (lf 100617059377319) (lf 100617059377319)) (node (lf 1810573) (lf 1135007169977909302) (lf 1810573) (lf 1810573)) (node (lf 141303956283577) (lf 882782497342357516) (lf 141303956283577) (lf 141303956283577)) (lf 10938974224)) (node (node (lf 62126769446929) (lf 105558753935384) (lf 62126769446929) (lf 62126769446929)) (node (lf 68725718605909) (lf 105015306240036) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 909830483788398628) (lf 2105567) (lf 2105567)) (lf 105564055535644)))) (node (node (node (node (lf 1138821) (lf 102265857007674) (lf 1138821) (lf 1138821)) (node (lf 7852236851) (lf 136347495825432) (lf 7852236851) (lf 7852236851)) (node (lf 843877) (lf 134153237332004) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 1062960569982205988) (lf 8657969249) (lf 8657969249))) (node (node (lf 94567463469188) (lf 1116994973108994106) (lf 94567463469188) (lf 94567463469188)) (node (lf 138001394393243) (lf 95669055717422) (lf 138001394393243) (lf 138001394393243)) (node (lf 15638257833) (lf 891820491177246788) (lf 15638257833) (lf 15638257833)) (node (lf 3244337) (lf 118760812396592) (lf 3244337) (lf 3244337))) (node (node (lf 270351) (lf 5637373968) (lf 270351) (lf 270351)) (node (lf 1876165) (lf 105564659679296) (lf 1876165) (lf 1876165)) (node (lf 8389599349) (lf 8707628889501600137224) (lf 8389599349) (lf 8389599349)) (node (lf 3342697) (lf 8560181070686570725444) (lf 3342697) (lf 3342697))) (node (node (lf 1400875) (lf 7516422168) (lf 1400875) (lf 1400875)) (node (lf 1089988771729391762) (lf 119853210615886) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599019) (lf 8707908114877520871436) (lf 16980599019) (lf 16980599019)) (lf 13087146000))) (node (node (node (lf 106501) (lf 105564659515427) (lf 106501) (lf 106501)) (node (lf 30239992635415) (lf 105564659515420) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925315) (lf 1004423674591936554) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 846767993437683750) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 138549404860494) (lf 1204243) (lf 1204243)) (node (lf 8389140541) (lf 95668786823214) (lf 8389140541) (lf 8389140541)) (node (lf 16846250155) (lf 122610043633734) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 8560136024794692288562) (lf 3473729) (lf 3473729))) (node (node (lf 1826967) (lf 95669054717968) (lf 1826967) (lf 1826967)) (node (lf 15637995657) (lf 1135026964408533082) (lf 15637995657) (lf 15637995657)) (node (lf 8121147447) (lf 7453331357280361742344) (lf 8121147447) (lf 8121147447)) (node (lf 3424633) (lf 9003002007648207601732) (lf 3424633) (lf 3424633))) (node (node (lf 8633913990596238000266) (lf 105564659515416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12618104422856248672326) (lf 122608834625599) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68726792364093) (lf 101158828245028) (lf 68726792364093) (lf 68726792364093)) (lf 107214597963800))) (node (node (node (lf 13355786375) (lf 138550009159804) (lf 13355786375) (lf 13355786375)) (node (lf 9076653868811560468630) (lf 100062001020956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906709733) (lf 1004406082942500914) (lf 15906709733) (lf 15906709733)) (node (lf 3326229) (lf 972885283060613162) (lf 3326229) (lf 3326229))) (node (node (lf 1237015) (lf 1117012567442522202) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 11275075668) (lf 516143) (lf 516143)) (node (lf 7584211023) (lf 127558315868264) (lf 7584211023) (lf 7584211023)) (node (lf 3293515) (lf 9003001997752602951730) (lf 3293515) (lf 3293515))) (node (node (lf 1335331) (lf 100062001020944) (lf 1335331) (lf 1335331)) (node (lf 1053962173196812426) (lf 95663954755630) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 113643749955258445950943288) (lf 846753699786424332) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 3473791) (lf 1062977069904658536) (lf 3473791) (lf 3473791))) (node (node (lf 91277957943850287122137102) (lf 1135002771930857496) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104575551798932480008470554) (lf 860288693293219852) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445872513900345131196) (lf 118759201587236) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 136352529055768))) (node (node (node (lf 9597722763) (lf 981891933365026870) (lf 9597722763) (lf 9597722763)) (node (lf 105565532897448) (lf 6443089948) (lf 105565532897448) (lf 105565532897448)) (node (lf 15638257831) (lf 1004410481391730744) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 118759604289584) (lf 3162407) (lf 3162407))) (node (node (lf 3959660571) (lf 11542921232) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151776) (lf 837765199745728558) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852679219) (lf 8117197971152999383048) (lf 7852679219) (lf 7852679219)) (node (lf 3318163) (lf 972885284268572732) (lf 3318163) (lf 3318163))) (node (node (lf 127005875314855) (lf 7516979216) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906414733) (lf 105558754050112) (lf 15906414733) (lf 15906414733)) (node (lf 141303956185273) (lf 8117369110137863028748) (lf 141303956185273) (lf 141303956185273)) (lf 11544059920)) (node (node (lf 3959840787) (lf 5637783576) (lf 3959840787) (lf 3959840787)) (node (lf 53332555767837) (lf 105015977410596) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056415) (lf 1062952873400696868) (lf 2056415) (lf 2056415)) (lf 117660831105052)))) (node (node (node (node (lf 1204359) (lf 13087604820) (lf 1204359) (lf 1204359)) (node (lf 4094107685) (lf 95668786282524) (lf 4094107685) (lf 4094107685)) (node (lf 843811) (lf 1004403883113906214) (lf 843811) (lf 843811)) (node (lf 17249050817) (lf 1098993765584617508) (lf 17249050817) (lf 17249050817))) (node (node (lf 5301723143) (lf 105564055797824) (lf 5301723143) (lf 5301723143)) (node (lf 9224227824150620029098) (lf 11544100948) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16712016041) (lf 1004418178778546244) (lf 16712016041) (lf 16712016041)) (node (lf 3424567) (lf 120960775323696) (lf 3424567) (lf 3424567))) (node (node (lf 778263) (lf 136347495137296) (lf 778263) (lf 778263)) (node (lf 12027736550504384708614) (lf 1135012670757371968) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104933028083) (lf 7231925392399170682888) (lf 139104933028083) (lf 139104933028083)) (node (lf 3309933) (lf 8707773037675025088580) (lf 3309933) (lf 3309933))) (node (node (lf 10994736881380318601250) (lf 95668786282520) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327672045651) (lf 1135026961187029076) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315707) (lf 990883183660941348) (lf 16846315707) (lf 16846315707)) (lf 138551552344080))) (node (node (node (lf 565253) (lf 13087637582) (lf 565253) (lf 565253)) (node (lf 93696104730989123407855654) (lf 136350985551900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929278100447367282850) (lf 107764957872176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 972880884745601062) (lf 3293449) (lf 3293449))) (node (node (lf 5570453523) (lf 13087014996) (lf 5570453523) (lf 5570453523)) (node (lf 139101174472891) (lf 100066833334326) (lf 139101174472891) (lf 139101174472891)) (node (lf 68727060930667) (lf 118760813355082) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 8117450195821876772914) (lf 3178821) (lf 3178821))) (node (node (lf 1318945) (lf 11543363600) (lf 1318945) (lf 1318945)) (node (lf 15638143173) (lf 136350985551984) (lf 15638143173) (lf 15638143173)) (node (lf 16712130803) (lf 7748515291257270468616) (lf 16712130803) (lf 16712130803)) (node (lf 3187075) (lf 1062968272603676742) (lf 3187075) (lf 3187075))) (node (node (lf 130303739125901) (lf 119858310889496) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798002144061571270) (lf 1004393985495842824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672121417788) (lf 111055640854564) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 107215269134360))) (node (node (node (lf 13745036271621) (lf 107214061338670) (lf 13745036271621) (lf 13745036271621)) (node (lf 8120639543) (lf 864793387331960860) (lf 8120639543) (lf 8120639543)) (node (lf 15906676933) (lf 909832140035276850) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 828760191729549360) (lf 3391773) (lf 3391773))) (node (node (lf 5838675991) (lf 136350381572192) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 117659019247702) (lf 1564847) (lf 1564847)) (node (lf 16040911023) (lf 1044956072647655516) (lf 16040911023) (lf 16040911023)) (node (lf 3457359) (lf 8560136028093227171896) (lf 3457359) (lf 3457359))) (node (node (lf 1368227) (lf 102261024309264) (lf 1368227) (lf 1368227)) (node (lf 1663117) (lf 1116988373153349678) (lf 1663117) (lf 1663117)) (node (lf 13872528070710125199416) (lf 1044912086343516172) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 11275624515)) (node (node (lf 855780147877691534) (lf 100063074762776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191345281055680184474) (lf 1004423672578670604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872510601273245884) (lf 846777889042399268) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 13087604764))) (node (node (node (lf 11476885643) (lf 107214598438966) (lf 11476885643) (lf 11476885643)) (node (lf 136352328261800) (lf 7516880924) (lf 136352328261800) (lf 136352328261800)) (node (lf 16577781927) (lf 118760075100216) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 118759872757808) (lf 3326247) (lf 3326247))) (node (node (lf 12550627475) (lf 105557411430416) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 864791195556511798) (lf 581699) (lf 581699)) (node (lf 16577896691) (lf 828737101985251336) (lf 16577896691) (lf 16577896691)) (node (lf 3473761) (lf 8117459208518689669180) (lf 3473761) (lf 3473761))) (node (node (lf 8486322021408760414342) (lf 1135043453861691408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920488879339945998) (lf 1135012667535818816) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9445854497302812360888) (lf 8117414146134136815628) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 107214597963792)) (node (node (lf 133603213598867) (lf 6443139096) (lf 133603213598867) (lf 133603213598867)) (node (lf 16913244378) (lf 108864469516324) (lf 16913244378) (lf 16913244378)) (node (lf 2023615) (lf 990899676335603748) (lf 2023615) (lf 2023615)) (lf 13087014940)))) (node (node (node (node (lf 1335443) (lf 13087604848) (lf 1335443) (lf 1335443)) (node (lf 7852204069) (lf 11274977308) (lf 7852204069) (lf 7852204069)) (node (lf 1990885) (lf 122610043371558) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 134154915053604) (lf 3187075) (lf 3187075))) (node (node (lf 95667109314694) (lf 1116999922857476160) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548349) (lf 11544100976) (lf 1548349) (lf 1548349)) (node (lf 7315742763) (lf 1044942878508122180) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 1099008059235991600) (lf 3391803) (lf 3391803))) (node (node (lf 1319055) (lf 100066832859152) (lf 1319055) (lf 1319055)) (node (lf 1630405) (lf 119858310889556) (lf 1630405) (lf 1630405)) (node (lf 138555110105330) (lf 9002812823478508863496) (lf 138555110105330) (lf 138555110105330)) (node (lf 3457393) (lf 8707809066472044118084) (lf 3457393) (lf 3457393))) (node (node (lf 96218878664843) (lf 11274928152) (lf 96218878664843) (lf 96218878664843)) (node (lf 7852433491) (lf 138546787516500) (lf 7852433491) (lf 7852433491)) (node (lf 2072701) (lf 801734195516096548) (lf 2072701) (lf 2072701)) (lf 11274575896))) (node (node (node (lf 1543577607) (lf 11544060000) (lf 1543577607) (lf 1543577607)) (node (lf 135802102669491) (lf 95663149137948) (lf 135802102669491) (lf 135802102669491)) (node (lf 7047258181) (lf 14497079344) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 9002893904764476096550) (lf 3244301) (lf 3244301))) (node (node (lf 237587) (lf 138551552344148) (lf 237587) (lf 237587)) (node (lf 1135012671898730668) (lf 105564391243840) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1639378441399517284) (lf 1044957722653294666) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293509) (lf 8707755013380910923826) (lf 3293509) (lf 3293509))) (node (node (lf 6509830173) (lf 136350985551888) (lf 6509830173) (lf 6509830173)) (node (lf 1777801) (lf 819750796135940142) (lf 1777801) (lf 1777801)) (node (lf 16577880279) (lf 9002893888271801679880) (lf 16577880279) (lf 16577880279)) (node (lf 3416479) (lf 9003002010946742485066) (lf 3416479) (lf 3416479))) (node (node (lf 129753983303820) (lf 138550008840216) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798001593970114710) (lf 1004423672310235144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067180221) (lf 127550328537124) (lf 139105067180221) (lf 139105067180221)) (lf 13086916632))) (node (node (node (lf 1188963496839159812) (lf 1116999921649516590) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 4362543129) (lf 1135009369000722460) (lf 4362543129) (lf 4362543129)) (node (lf 7986815079) (lf 1004423675128807474) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 118759201587248) (lf 3473695) (lf 3473695))) (node (node (lf 14429642899) (lf 136350381572208) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288241696) (lf 1135026964140097626) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129722695729) (lf 1062977068226936936) (lf 62129722695729) (lf 62129722695729)) (node (lf 3424597) (lf 9002893914660080746552) (lf 3424597) (lf 3424597))) (node (node (lf 1368103) (lf 1116998268757737488) (lf 1368103) (lf 1368103)) (node (lf 1810629) (lf 864791189650931766) (lf 1810629) (lf 1810629)) (node (lf 136905775456441) (lf 8117333081340843999244) (lf 136905775456441) (lf 136905775456441)) (lf 13087014947)) (node (node (lf 8781505959233624260750) (lf 102261024309272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 105014500835364) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 1062950674377408548) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 100066497314844))) (node (node (node (lf 15944059559947) (lf 1135014320695902262) (lf 15944059559947) (lf 15944059559947)) (node (lf 67623924949019) (lf 119854284357660) (lf 67623924949019) (lf 67623924949019)) (node (lf 66528037642343) (lf 1098983324787834936) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309867) (lf 1098981670956531760) (lf 3309867) (lf 3309867))) (node (node (lf 14698373275) (lf 7516389392) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 100067101769782) (lf 1630403) (lf 1630403)) (node (lf 16577880275) (lf 990866690986508296) (lf 16577880275) (lf 16577880275)) (node (lf 3162467) (lf 9002956967253887303740) (lf 3162467) (lf 3162467))) (node (node (lf 128104447402121) (lf 100059182235672) (lf 128104447402121) (lf 128104447402121)) (node (lf 63228026200147) (lf 1116998268757999680) (lf 63228026200147) (lf 63228026200147)) (node (lf 2056315) (lf 8707745985290935238668) (lf 2056315) (lf 2056315)) (lf 10939383824)) (node (node (lf 1089973376418857106) (lf 981902372551442456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778319) (lf 14496030756) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 118760543928356) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 136352529055772))))) (node (node (node (node (node (lf 90119) (lf 11544100931) (lf 90119) (lf 90119)) (node (lf 7852204083) (lf 7516979224) (lf 7852204083) (lf 7852204083)) (node (lf 12987084341976450695200) (lf 127556167467044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 118760812396580) (lf 8658034801) (lf 8658034801))) (node (node (lf 1206980094371930116) (lf 107214866743354) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 103916399648923) (lf 136347495825436) (lf 103916399648923) (lf 103916399648923)) (node (lf 1621361844068098150) (lf 118760075132988) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3506479) (lf 1044942872669356080) (lf 3506479) (lf 3506479))) (node (node (lf 51131384569869) (lf 95660598853648) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221259480481796) (lf 102266124894266) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2007157) (lf 7231889363602151653384) (lf 2007157) (lf 2007157)) (node (lf 3211625) (lf 9003002003250161090620) (lf 3211625) (lf 3211625))) (node (node (lf 1044936279962468488) (lf 117653515763736) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361377491) (lf 6443139150) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332411) (lf 1062968268711362572) (lf 8255332411) (lf 8255332411)) (lf 10939531280))) (node (node (node (lf 73733) (lf 107214598930486) (lf 73733) (lf 73733)) (node (lf 958501) (lf 136350717116444) (lf 958501) (lf 958501)) (node (lf 1892547) (lf 882810541734133802) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 1099005860212703268) (lf 3293443) (lf 3293443))) (node (node (lf 10035244966473436872716) (lf 10939531342) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 8389107771) (lf 864786797241565230) (lf 8389107771) (lf 8389107771)) (node (lf 15906726059) (lf 1099000917779185732) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 9002839868166017318962) (lf 3375425) (lf 3375425))) (node (node (lf 1826971) (lf 11275206672) (lf 1826971) (lf 1826971)) (node (lf 1630345) (lf 1117010366875762774) (lf 1630345) (lf 1630345)) (node (lf 8121147507) (lf 8117396129536604045320) (lf 8121147507) (lf 8121147507)) (node (lf 3309941) (lf 1098997069488488516) (lf 3309941) (lf 3309941))) (node (node (lf 6862972516324592599178) (lf 138549740404760) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544308438262509879364) (lf 1135043453861691504) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329366109) (lf 1062942977795899428) (lf 68727329366109) (lf 68727329366109)) (lf 95668450738200))) (node (node (node (lf 9597689991) (lf 13087637616) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925158) (lf 1116988373152940060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564549) (lf 860288695843356722) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 9002812842170206535722) (lf 3457297) (lf 3457297))) (node (node (lf 237573) (lf 119857706958938) (lf 237573) (lf 237573)) (node (lf 532543) (lf 136350717116494) (lf 532543) (lf 532543)) (node (lf 16980484269) (lf 1098993770618060882) (lf 16980484269) (lf 16980484269)) (node (lf 3162443) (lf 1044953872751984690) (lf 3162443) (lf 3162443))) (node (node (lf 6509830161) (lf 1116988373152940048) (lf 6509830161) (lf 6509830161)) (node (lf 50033081278475) (lf 864786792409727022) (lf 50033081278475) (lf 50033081278475)) (node (lf 9150697582724241866934) (lf 9003001974662858768392) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3383707) (lf 9003002015344788996178) (lf 3383707) (lf 3383707))) (node (node (lf 25841409253391) (lf 95663954444312) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626206978123) (lf 105012755988492) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664527037) (lf 882803388063301668) (lf 139104664527037) (lf 139104664527037)) (lf 10939662360))) (node (node (node (lf 5033271307) (lf 107214598160438) (lf 5033271307) (lf 5033271307)) (node (lf 136902151184567) (lf 1116998268757737500) (lf 136902151184567) (lf 136902151184567)) (node (lf 6912794663) (lf 1099000916571226162) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 846777889042399280) (lf 3227941) (lf 3227941))) (node (node (lf 3825410057) (lf 1135043458626453624) (lf 3825410057) (lf 3825410057)) (node (lf 869299194305118368) (lf 138549740404848) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13577380161132323209264) (lf 6789032397843495747592) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3359067) (lf 9003074058645175894072) (lf 3359067) (lf 3359067))) (node (node (lf 96218610196615) (lf 138546787287056) (lf 96218610196615) (lf 96218610196615)) (node (lf 1941645) (lf 864793388674187322) (lf 1941645) (lf 1941645)) (node (lf 136905641238745) (lf 990868890009862156) (lf 136905641238745) (lf 136905641238745)) (lf 13086457872)) (node (node (lf 1369155863667154990) (lf 105560632983576) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 51133398294557) (lf 122607492284452) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 118759872757796) (lf 2105535) (lf 2105535)) (lf 107215269134364)))) (node (node (node (node (lf 1204357) (lf 107214867333178) (lf 1204357) (lf 1204357)) (node (lf 417829) (lf 138546787516440) (lf 417829) (lf 417829)) (node (lf 876645) (lf 134155384815652) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 1098989367538040868) (lf 8657969217) (lf 8657969217))) (node (node (lf 3154255887) (lf 1135014320964337722) (lf 3154255887) (lf 3154255887)) (node (lf 102816351084699) (lf 102266125484090) (lf 102816351084699) (lf 102816351084699)) (node (lf 16712016101) (lf 1004411581708681284) (lf 16712016101) (lf 16712016101)) (node (lf 3326257) (lf 118761349333040) (lf 3326257) (lf 3326257))) (node (node (lf 221207) (lf 119852807454736) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 105564659777600) (lf 1630279) (lf 1630279)) (node (lf 8121131093) (lf 801715503818473480) (lf 8121131093) (lf 8121131093)) (node (lf 3178861) (lf 972888583340376132) (lf 3178861) (lf 3178861))) (node (node (lf 32438747488267) (lf 136347495137304) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089990970752647314) (lf 119853210615892) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599003) (lf 91262686642212) (lf 16980599003) (lf 16980599003)) (lf 136350381572112))) (node (node (node (lf 2483134469) (lf 105564660326464) (lf 2483134469) (lf 2483134469)) (node (lf 65424633258023) (lf 11543412764) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925283) (lf 1044940128319766570) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 6936777503711955402790) (lf 3178761) (lf 3178761))) (node (node (lf 417811) (lf 138551552344142) (lf 417811) (lf 417811)) (node (lf 68723839311901) (lf 1116988376374771758) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772246187) (lf 1004423676470984774) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 8707709977384637136946) (lf 3506497) (lf 3506497))) (node (node (lf 1564815) (lf 100067101294608) (lf 1564815) (lf 1564815)) (node (lf 1777861) (lf 11543642208) (lf 1777861) (lf 1777861)) (node (lf 7986896983) (lf 8117414143935113560072) (lf 7986896983) (lf 7986896983)) (node (lf 3449251) (lf 8707908145663846449220) (lf 3449251) (lf 3449251))) (node (node (lf 8633913991695749628042) (lf 11543363608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248672278) (lf 860264503768612872) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658419804) (lf 103358119936036) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 102265520603160))) (node (node (node (lf 11208417415) (lf 138551552737404) (lf 11208417415) (lf 11208417415)) (node (lf 1515577) (lf 100063074762780) (lf 1515577) (lf 1515577)) (node (lf 16443580645) (lf 882810542271004722) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 8560172049193664806954) (lf 3424537) (lf 3424537))) (node (node (lf 1677910035) (lf 1135026965952036954) (lf 1677910035) (lf 1677910035)) (node (lf 1581247) (lf 11275206740) (lf 1581247) (lf 1581247)) (node (lf 7584210991) (lf 129756869156972) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 8707908135768241799218) (lf 3359055) (lf 3359055))) (node (node (lf 303139) (lf 100063074762768) (lf 303139) (lf 303139)) (node (lf 1663173) (lf 95665028497454) (lf 1663173) (lf 1663173)) (node (lf 13872528070710259515448) (lf 882782497342259212) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 3506559) (lf 1099008065946943596) (lf 3506559) (lf 3506559))) (node (node (lf 96218744414351) (lf 864791188308672536) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357961242) (lf 882810539720867852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 1044932977064558628) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 138549404860440))) (node (node (node (lf 10403029131) (lf 100066497658934) (lf 10403029131) (lf 10403029131)) (node (lf 1116998273120780456) (lf 117653516222492) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16040911047) (lf 891817741928415288) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 1044936275599491120) (lf 3211559) (lf 3211559))) (node (node (lf 6107144219) (lf 95660598820880) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231119008) (lf 864786797510000686) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986896979) (lf 8707493781512778776584) (lf 7986896979) (lf 7986896979)) (node (lf 3375457) (lf 8560172059089269456956) (lf 3375457) (lf 3375457))) (node (node (lf 6715398561535624495238) (lf 138546787385360) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906611341) (lf 981890277923520576) (lf 15906611341) (lf 15906611341)) (node (lf 141303956054201) (lf 8560090967907697573900) (lf 141303956054201) (lf 141303956054201)) (lf 13087637520)) (node (node (lf 63225878437907) (lf 117653516173336) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725987057693) (lf 122608163455012) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 1098981670956531748) (lf 2056383) (lf 2056383)) (lf 119857706909724)))) (node (node (node (node (lf 1597575) (lf 11275624544) (lf 1597575) (lf 1597575)) (node (lf 499769) (lf 102265856147484) (lf 499769) (lf 499769)) (node (lf 106994141370981130044981282) (lf 1004410480183771174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 120960775323684) (lf 17249018049) (lf 17249018049))) (node (node (lf 5301985295) (lf 105564055928896) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029082) (lf 117659288272982) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117020816129425576) (lf 118760410701892) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506487) (lf 134154915053616) (lf 3506487) (lf 3506487))) (node (node (lf 86441664369572614215221262) (lf 138546786828304) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15503909063) (lf 11543511118) (lf 15503909063) (lf 15503909063)) (node (lf 139104933028069) (lf 972875385174114312) (lf 139104933028069) (lf 139104933028069)) (node (lf 3342701) (lf 972892981386952772) (lf 3342701) (lf 3342701))) (node (node (lf 10994736874783047434250) (lf 100066832859160) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241820755) (lf 7516979284) (lf 6241820755) (lf 6241820755)) (node (lf 16846250203) (lf 1044926379994693668) (lf 16846250203) (lf 16846250203)) (lf 2349039640))) (node (node (node (lf 4630814725) (lf 11544059988) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407855638) (lf 138550008840220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876069) (lf 122608700391472) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 9002857875967457067046) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 10939662420) (lf 12013723795) (lf 12013723795)) (node (lf 139100906021037) (lf 864793394311331898) (lf 139100906021037) (lf 139100906021037)) (node (lf 68727060930661) (lf 122610043666506) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195205) (lf 8560172053591711318066) (lf 3195205) (lf 3195205))) (node (node (lf 2214830105) (lf 11543412752) (lf 2214830105) (lf 2214830105)) (node (lf 14564237449) (lf 138550008840304) (lf 14564237449) (lf 14564237449)) (node (lf 16712130791) (lf 972885280778911752) (lf 16712130791) (lf 16712130791)) (node (lf 3219847) (lf 9003002008747719229510) (lf 3219847) (lf 3219847))) (node (node (lf 130304812884109) (lf 11543511064) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191327264458147414166) (lf 882810539452432392) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792886373586534460) (lf 115454224236580) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 13086867480))) (node (node (node (lf 1188959098322862084) (lf 963877534318641198) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 35737953558553) (lf 102261024309276) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443547845) (lf 118760075051058) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 846774590507466800) (lf 3522845) (lf 3522845))) (node (node (lf 3691175955) (lf 136352529055840) (lf 3691175955) (lf 3691175955)) (node (lf 1581121) (lf 117659019378774) (lf 1581121) (lf 1581121)) (node (lf 131407344877742) (lf 1044957723861254236) (lf 131407344877742) (lf 131407344877742)) (node (lf 3490127) (lf 9002857885863061717048) (lf 3490127) (lf 3490127))) (node (node (lf 1400995) (lf 105558753935376) (lf 1400995) (lf 1400995)) (node (lf 15906463941) (lf 1116988373153480750) (lf 15906463941) (lf 15906463941)) (node (lf 136905775554793) (lf 1062926485121433612) (lf 136905775554793) (lf 136905775554793)) (lf 10939383875)) (node (node (lf 1071961176664260774) (lf 1116992771199516696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675162) (lf 1044940126306500620) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 118759604289572) (lf 1056891) (lf 1056891)) (lf 11544059932))) (node (node (node (lf 13624500363) (lf 1116992774085738550) (lf 13624500363) (lf 13624500363)) (node (lf 1531963) (lf 136347495596060) (lf 1531963) (lf 1531963)) (node (lf 15503777959) (lf 122610043519032) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 990895278289027120) (lf 3162411) (lf 3162411))) (node (node (lf 14698111123) (lf 5637341200) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 100067101491254) (lf 614467) (lf 614467)) (node (lf 16846332147) (lf 846751500763168776) (lf 16846332147) (lf 16846332147)) (node (lf 3490145) (lf 972888582803505212) (lf 3490145) (lf 3490145))) (node (node (lf 8486322024707295297670) (lf 11274518552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339913230) (lf 963875880890449984) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9187586568371679461560) (lf 8560136003903971360780) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 102265520603152)) (node (node (lf 837769598262853778) (lf 7516880920) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 794719) (lf 122608834625572) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 1044942872669356068) (lf 1958111) (lf 1958111)) (lf 10939662364)))) (node (node (node (node (lf 1597587) (lf 138549740724348) (lf 1597587) (lf 1597587)) (node (lf 958521) (lf 117659019165724) (lf 958521) (lf 958521)) (node (lf 1876163) (lf 1004423674323501094) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 1044956066809085988) (lf 3195139) (lf 3195139))) (node (node (lf 9346855575561) (lf 10939433038) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362575931) (lf 136350985945208) (lf 4362575931) (lf 4362575931)) (node (lf 8255266891) (lf 1044957722250641476) (lf 8255266891) (lf 8255266891)) (node (lf 3440955) (lf 6936804531906789441586) (lf 3440955) (lf 3440955))) (node (node (lf 1564833) (lf 102265856147472) (lf 1564833) (lf 1564833)) (node (lf 14564253893) (lf 11543511124) (lf 14564253893) (lf 14564253893)) (node (lf 136355885498596) (lf 7231952413996934955016) (lf 136355885498596) (lf 136355885498596)) (node (lf 3482023) (lf 9002956971651933814852) (lf 3482023) (lf 3482023))) (node (node (lf 129204361732267) (lf 11274977304) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045637) (lf 119854284406874) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732084845) (lf 846770192460890148) (lf 68727732084845) (lf 68727732084845)) (lf 11274838040))) (node (node (node (lf 2617319431) (lf 13087637600) (lf 2617319431) (lf 2617319431)) (node (lf 101717107859607) (lf 963865983540641820) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258149) (lf 120959097602096) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 846770192460939306) (lf 3293453) (lf 3293453))) (node (node (lf 237593) (lf 117660831187030) (lf 237593) (lf 237593)) (node (lf 138551351550138) (lf 105564391473216) (lf 138551351550138) (lf 138551351550138)) (node (lf 16980484331) (lf 1062960575552520266) (lf 16980484331) (lf 16980484331)) (node (lf 3342661) (lf 9002902918560800620594) (lf 3342661) (lf 3342661))) (node (node (lf 2214797329) (lf 138550008840208) (lf 2214797329) (lf 2214797329)) (node (lf 1908873) (lf 819750797209681966) (lf 1908873) (lf 1908873)) (node (lf 16577880247) (lf 8560199052099731406856) (lf 16577880247) (lf 16577880247)) (node (lf 3441021) (lf 9003074068540780544074) (lf 3441021) (lf 3441021))) (node (node (lf 1062952877763674252) (lf 819750793317302296) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16711885015) (lf 1044940126038065160) (lf 16711885015) (lf 16711885015)) (node (lf 141304224719085) (lf 129749620228132) (lf 141304224719085) (lf 141304224719085)) (lf 117658683621400))) (node (node (node (lf 11342520455) (lf 1135014320159031342) (lf 11342520455) (lf 11342520455)) (node (lf 8120705081) (lf 105558753935388) (lf 8120705081) (lf 8120705081)) (node (lf 7047274567) (lf 1044940128856637490) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 990889780730806320) (lf 3490079) (lf 3490079))) (node (node (lf 12282159239) (lf 136352529055856) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288176160) (lf 11275206752) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 70926084186161) (lf 1062977070374420584) (lf 70926084186161) (lf 70926084186161)) (node (lf 3408215) (lf 972886383511781432) (lf 3408215) (lf 3408215))) (node (node (lf 10846928735012479320070) (lf 1135012667535654928) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1941701) (lf 864791191529979958) (lf 1941701) (lf 1941701)) (node (lf 136905775325369) (lf 8560054939110678544396) (lf 136905775325369) (lf 136905775325369)) (lf 10939531331)) (node (node (lf 35737416622097) (lf 102262098051096) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332555817045) (lf 122606686879780) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105595) (lf 1098979471933243428) (lf 2105595) (lf 2105595)) (lf 107214597963804))) (node (node (node (lf 15944059559941) (lf 107214866595898) (lf 15944059559941) (lf 15944059559941)) (node (lf 94902964506261946789871642) (lf 1135026961187029020) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 66528037642341) (lf 1099000916973879352) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326251) (lf 891820483057057840) (lf 3326251) (lf 3326251))) (node (node (lf 981886983751221386) (lf 136347495104528) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1663171) (lf 1116992774689718326) (lf 1663171) (lf 1663171)) (node (lf 16577880243) (lf 1044909887320260616) (lf 16577880243) (lf 16577880243)) (node (lf 3228003) (lf 990910677894529084) (lf 3228003) (lf 3228003))) (node (node (lf 128105521160329) (lf 102258473926680) (lf 128105521160329) (lf 128105521160329)) (node (lf 63228026216531) (lf 1116998268758130752) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615731) (lf 9002893890470824935436) (lf 8389615731) (lf 8389615731)) (lf 13086867472)) (node (node (lf 8929061901273685835922) (lf 117654187327512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 14497079332) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 990900775847247908) (lf 8658067577) (lf 8658067577)) (lf 138549404860444))))))
set_option maxRecDepth 524288 in
private def p21497 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ae32c8116801318ac00446278c4e0022311c6230011187e30f80088c37186c0044409827a0fdc20486f10e7a03b439d85830b661bbc3a3869b04260a0213fc2c904fd0a06164828085070b2414143cf87f20f3a1d6c3fb07590ebe1fd83ae87630fec1d8437787fa0dda1a5c2f706950e1617c83849ff30fdc203440387ee100a202c3f708093fb60a48fec9fc70b447f14f6387fe3d8a7e2c2d11f893fde0a38fa69f0f18447c346ff89421bfa1c8c50507213e161648f849f030bd47c041d785aa075a0eec2d503b9069e0ab81a68357055c0d541a982ae06a21e9c3ff07a50d3617f834c848f0b4c123424b85a6092a126c2d304990e2e180838a85370b4414d429585a20a52149c2d1052505d60aa817482ef05540bb41ad82ae06b20fbc15903ed07ee0ac81fa82df05540b743bd88020ef21ddc40107750ee620083b8848b0b4c122424985a609220ffc15903fd07e60ac81f883fb05640fe41af82ae06ba18dc2fd06350e3e180838e876b10041da43b788020eda174c2cf05d10bae16782ea85cf0b3c17343db87fe0f6a1ebc3ff07ad0f561ff83d487b30ffc1ec4fef85fa3fba7e4c3011f913da62008f689f0705647c14f6d85a63db27fac44f0a35193e379872f0c9d07660b7817508e207627f9cdc10b4e36ea7f8c03506111b8e37c86e28d2b1cbc34a47278d7a1c9a2bdc04b0af53fbe02884770635026604d809900410c2617983089fdb0fdc30884069acf39dc0808d669fd70e741d28f16871b0c041c646df873a3c62085c60907f63f941bd86e70dd21d1c39e86ef0dbe101c08583ae8caf1acc32b4fe982923f627f3c91903ca2a727f2c0f30b120dec1e74fe38b220a527e1cfc31be20e5c6fa440b87ee102a7f0c6f30e5b1cbc3964fdf87ee04f41f684069fbb3f74082810119d93f7667481031a5d3d1e796839b1e8d0e36282838c9fb733241cd8ca69dfb3bf41cd8ef29d273a2c1cd8e92871b02ec1c64fd987ee18442038f8b05bd3f5e077837b07990a5e16882969fab012c031467f8d4a19fa7e9c011002e018a7e5c4751f953f4600a80629f9f38441c98df29f9b10041e04fcb809605d27e4c3ff08020e2a23ac47508e217f27e3c19b05292d260f18b489f8b164414b4fc387420e6c7094fc186020e327dfc45f0082121402c86358e1611b6376863482e3055423681709ebb139c340cf5d0d0113c604781cc88cb1194278822f082e058c316870285330b4414c4fbd8bfe14342d941db85aa076a7ddc43d0909064e0a9806503253ee60eb8fb789aa134c21a430585e60c127dac15300ca06627d9c31b06813ec633b86389f5f17a42ef85789f5b0b4427b84fb05351bfe0a9806b03310c2e221830a8d7b1bb435e467b8b921472326c6a50c99191e30a85d081af051c30683f7099e0b3404782770dde1bd43a3871f0cb21a043a286470e3a3eac0e680a701521394273818d08c200fc0328025093a10e40cc867d0cf61bb439486270dfe19c4004841702c6035c29881170bba03ac2be82989f57133c16681e3011e072a7d4c60505b93e9e1fb860d08113e962c586130bf93e8e17e840106353e862ae856d0bf93e7e03581969f3b3e7422484451e653e766fc84411bf50e4605d8390846f0b2c11b4f87858e3e1a7cdc02b060d3e6601089d703e609227cbc6a71f2b1d1c3404f938de2195639e86549f233d74367458b8b1a162c21a44a98952135a0b9c15502e50bbe167861704ce0bba7c7c2cf05dd3e3607783d09f171abc37bc6f90ded3e2615c85cc9f0f05241704f858b1203cc1404f838a0a02ec0fd4f7d882e3df425e4f8188ce011418a4f7f82b6015c33286318e6e18c22bdc051068115de2bd85e10aed1c4e7b986668c4b189438984ba8c531af4314866902b53df638787350df93dee26e84ba9ee3126c25d4f6f9bae3dc47b74f7989ba120a7bbc307097a3dd635c8f738e521c4a7b8c43708ae375c76c82f3006e3dc433486290d7a0c1a7b8cdd708ae3b6401b843702b53dbe1138ee49edb151407182489ae70d846b94f6b85e6111c01a83a506153da62a280e307711b1e09e8117080e19643a386ee8ac3021436387350c71155e2ab85610bf93d9e08180868ca3035429580e90aa6194437c87309ecb047408d81db0be2092a7b1c58f07ad3d8624d84bc9ebf10d426b84f70bf919d620884828bab0b540ec45d38ba6177c2ea462d8c5a19d2361c6ed0d853d763a3871a8d831cd4363461d8c3a1b0233bc7350ced3d6624e8f58800b0014001849d032d392e24e849b1c951c1e24286218c421c1a7acc70f097919be39b866e83ab0b540ea46cd8c521b3233cc66f0e6e19e2336c7350cd93d5e394867a9d4f11842424b618dea27a638f864681c30374070802093af037c06d802085db0b3c17649cf811e077c05445238d361d1c39c42df858e0b7a28ec523083a147244cc89913ae098412a89ce93af22645b0825313d1226612f825104ba275a428c23b04e1056e0a7815a8433055421281f102ed085610a8f5910a237bc1018eb0842b3a9c10c8201042a374a428c207043a37123bdcf5711321dec0f188509eaf3d5c42d81df0f193d6e6d782111cad3d667ac8ea79d4e08341118dc29d4f377c1048ea69eb3375474f82111dad3d5e0f081e50ee1251e0f081e5128d338e013802d0066338a7aac14905b9) (ReplayFast.packedGroup 6 0x12bc03b81ae8d2f40c434b50ed85a60b3c13650eb87fa025c08b50e985a60b54028c47700a205da873c067211e0212870c06721c1439603584a10695438e0338084a1c319a431f8084a1bf0b4416990dd817614140ff50cb9ee612e27f2c2d105aa432a608c2d105aa3f925eecc1117b9436e21c8f7aa1b313ec0fc50d780ca021213cc279184312747da4c119842083c60850d58c7a199a869c2cf04e1434616982cf0ad609c2867c669219b1af418350cb80e2069a864c6650c42199c7b9843f09ba12ec2088480a18f117c020831489e7117c7dd438389e602d41c14c2185a20b4c0fc84fb044e3082862c5c7057905be16982d5009605ba83ec4cf20f9430e1568736a1830b242c186fca033183c0a281e5203118a601b86291fe142fe0ab815503ad42f61c483bc89ff140c27f50bb8a5a07ac12a82348b6b160c2da50678042026483350b98baa076c0cf8169086940e604b9038a16f0f842c08603027a3d9c158906ca0ef051c0489077081542d607e859b07ad41be301906ea16703b4858c583050142be30183e11ff1411e0a39046847314cc06c8238a14709ac85150ad85522c22855c3ef021142a606a852b075d429e1f78ad2a14b3e7c2db50a38c2e3e3a34cc6990df5428626684e4a13f0fa41f38b9aa00304f407783e320023fe284ac25b2129427612d80d30a5a08e284dc0e3077942661f089909f7316047dc50978a56153a84ac0d32121424e06a90918c1203a60a180e8a11f0fa41a5504382820ab4302825d05b9086610c90428e4f111c18387270a2541ae06c906aa00b0524802508d89f6147a845c1451f56183c7ca86a705c140fe37e903ea1132d84053465d8cba029a843c1472047408c0545079a0f203dc0fb508588a6146a841c03f02c542060ea8129049941e67c1907903f141fe2c085b4a0fb078c272507b83c6291a83cc50307ad41de1ba90758daa1bd2839c53f03f93e160f58f84a05b078c816507181c60eea837cff920db3e7c2d94fb98c063ee21eac30105fe0f52835c533046d41861328f8f0bc2178c83050698cae0422204c3ef0811419e0ce85d4a0cb03bc1e7506380f606f282fc16503ae07542f8905ea05f0ddc1ba845f205e0d2a830c16503b6417e094824aa0bb03c41405029856640a282dc3070102190435f50598d7e0c1a82bc6210d6d4156029815d20a711ec0c450519e060e94776504f9f3e3fe2826c44f0a3d412e20d842b0a3d412637086f28dd31ba437850478122029a814d01503360bb408c811d2051411608e82eca08709040fd465d93d21972820c6e90da140fe38d84e4a07b190438b503b8a7a17f281cc4d106e913fe27f85fc839713440e550378c42199281ac5e303b540ce35790318dee102a817c6cd0cbd40b626786ef0dea3e5438e8fab09ca063425981bea057180c7fc50158336177c2f18299024a405206bc1e301ad40a680a85eb05313f9625381a88d8b0b7c2da87250d51193e7f284e480130024362831481d3102c32780e89f5318347d48ff6a04f1884388502580a605740c250138802404a811cb61081540867ca86428963067c258501f93ae092a80ec09706ed406e2cd83da9fb307947ec4ffd899a3ff280cc2df200e029a80bc59501ea07d414d5015833617523a1c72309c9195e32b8742a02715142fe5011899a0dd2807c7130979400e09e9002a01b1c84273500b81fa166c1ec50098c1e0b7a803c6490d5d401630882dea0073fdc800cf9302113ffe37b86869ffb02441ba4ffb8e3a139a391c6b10e453f962058fd78dee1c827e5c4d103993f1e2c083ce9f733fe47d4c5b51f3f1c943784f9b9fee2d84054467f860e1af432f46618cfe19827ccc1170e053e3600980629eff02440544f779b62111c6e04f678c060fbc7fc4f65817614140fe40d785a2035a7aac2d31f311b1e1fb86c6939f0bcc7bb41d982aa0762085c52b021511960a884648ea30b547dc474f82aa3f2a3a6c0291efd1d2e1fc8fd6880f18242034747805a3d9a39ec3f91fc913c616684f08e770b547e34737858e3ea2185c2f306151cd61798f9a8e5f12847cf472987f23e3238fc11f1ec91be601c808c8ddb10fc0ad42e1858e0b820e5c2cd039506560a981948333054c0cc419782a6065a375c145139d0c5617a831484730b2c11c416382a2058a0b0c15102c1057e0a8815e839b0b340e6434985ee0d2211ac2cb046908ce16582328d670b1c7aa42dd858e0b7216dc2c705b50c1e179830687070be41c143cd87f20f321e8c3f907a10dd61fe83748cb71acc32d46b18d661ac234cc6b30d311a2635986888c971acc32541178df2045a36bc6f90dad1a9637c86ea8c931be432440098d4a0022347c6a50d1d19ae352866a8c831a9432046378d4a18da313c6ed0c4d18fe376863e8e3b1c7c38e46d58e3e1b52342c71f0d091b7639786dc8dc31cbc37047258e7a1cea374c73d0dd11a7639e869c8dfb1d1c37e462b8e8e18aa373c7470dcd1b3e3a386ce8d371d1c34d46918e8e1a4238cc7190e491b2e39486ca8d1b1ca4346463d8e5218f2345c7370d15105e39a84168c371cd430d46db8e6a1b6a2eec74d0bb91d263a885dc8e8b1d242ee47038e9e1772380c74b0bb91bf63a285dc882f1bf420b46618e06105a32fc701082d045e32f81168cbb197408b465b8cc2045a32cc65b022d)) (q (ReplayFast.packedGroup 6 0xfbc50249fd87c60fa450549f193e627d41f1898493df13ec29041cb812e072a47cc9f111f2335c20083ff13fa0f7c4ff48f987ba33341b28bd9080227fc4f78a01099a0cf447c8bc101423dea7ebc031219927c620089f099e7183c266814519e60b827bdc60d1fee3d767eb84e699e73fec3564ceb89f23f2266ec301072133562008549078118a621e8628998f180c2db4cbb94f232a61f08a70992f166c07e82988d8b18142c086c48dcb126c22186e498fb05540c14c7987ee0fac285840718cb3f842a74989931242644c54c63a0ae120a62fc04502c1316e109822719e531562c783d29897019c0404c4380ce126c1a44c3f847605d261dc5910b9930e623090828cdf117c242461f8cde187a617c23b03f530a62a2909a981b00bc0148cea9807068407c829297db19bc3324be5840e153a5e4c2d1059e4312100c20106062efc1078c4e977f2efc100830317912f862b5867a97932f2c10783a1074a316c5e48c6497bb06c47f24bd7889600dc0ad4bcb889618a25e4c2d1059e172415f4bbf84020c0c5df820f18952f1e87587029787114c2904bbf844208025d7c3030e670824627470b889600dc183422b8ad61472103c6b10e6508061818bf1040208ac5f68be917ca0834103430b9f761c2c35e8ff084570c0c5f882d1059e0aec5f2822b05a20b3c15f8035178e2efc5d786bd06152efe1098c0c9763127425e4baf8e2a0b4416781b70362302c5f08443093a0afc2ce84bc8617171c1858c0a84570b4416783a118060afc2e483a51819081e5ff90d11819080616882cf0456081c15f82008e270b4416782be840308045f2420797ca081c100c20117d9081e5f283a1180617241038c0c84572f945e3809f04560b4416982d5059e08045f682bb03622f845f181c5167518b631686be86070c0c3898bc705a20b4c16a82cf03ee07e400c842b09f606bc5f08baf057e30345f882d1059e167415d81b71816127431dc63b0e2a12f25d7cc0d044a2fb25d5c66d02c11c4e1818713088e2fc2389c30305a20b4c86c8c0c860707a4181844b089243ca181c30321be18a41cd83a50c4a331a372c3091eea12ea31dc6bd1ed5189616882d321b10c5600c81f6860707a411390f2858b392c25d409f97ba43e404f417180ce0f141a5409f813e0c0c31d843f02e20b148868c4e858b05c404f8c31060618ec21f835f069e056c6318c550cce137424d862482e3027c1818037005e313c1b08bca81671c4c25d409f813e0d840b883030c7610fc5ee90e90166056c162866718723dcc86d849d093630a48778ca8858b18ec22f80b302e20c0c21f815b0cc619a433386650d8218fc7b986211ef202cc04f8171060618ec21f8bc9069e0d7461d8c3f1ec2126c87340b381662f6c04f8171060618ec21f8c4302b619a431f834f197e019c04080a106662f0a059c35f013f2ebc0b883030c7610fc0a78bdd21d20b145df805302b6198c33486650c3a11b435e862117622eac6468bcf221e0bd422f910322260c5402b8485027e035430d809f016602d432d86e521512efe0b883030c7610fc0ad8171060618ec21f86690d7a0c1c5db833d192d2ebe0b883030c7610fc5d78c3502b6199c7b98367177d2ebe0b883030c7610fc0ad83030c7610fc8674171860600a4017803717ba080c1088baf02e20d845db417182e22f742f382d30bea0b5402590ff02ee31ac63e8419084a0cdc2bc851e975f2ebc87f8bcc977f0c0c31d843f19423dec24e849b222118ee0b88bdd0c7643fc63c83030406317a31dc171177e18ec5eb8c2f193a2ec435f866b17ea0c0a617c3610c752f5e1818171220e11141b68cdc8c7705c431d8cdd17ae05c41af910697af05c431d8cdd06062efc014815b02e219a435e8bb106be32725d8c30300520c1a31dc17117ae0c0c5df8029088a18ec5d88cbb00ce30bc33186690cce1b0431f86bd1ee60d2c04284bd07d233541ae8307193930be181844517eb00a40ad4bb182e218ec1818bd7088a2efc01490ef185e056c03286630cd2199c33b863f1ee6065c04084bb097a133c05086011eba13c231dc49d093630bc8778cba86072ec4181863b178e00c41998bf0976318ec1818bb1004a2f1a31dc63b006a0c0e5fa83030c770d845f846318c7618c402b503d88be120a5fad10502e20b541678c07178e302c21c8bf517c212740de8be309ba2bcc58884bb03be445438a4bf582e2301c87d8bf4a04f021481e8f6097eb05c46038bdd21d22fd48778bf9093610e422f8483204e12ea88ac63f21e1443e5db804119194416181835f17e1311e33e863f21ad0c0e88283029387078c0f289c286070c0c0b88bdd21d2441c6038bf517c62ec422f80410e6a1afc35b86370c42015c241910f09ba0d9c605417197ba0b4c16a817102f6311c88a8be8988f2f7416982d502e205ec87c821b041e311a88ac20521f22f92889c06500ce444661390ef1921443e5f180a1178d4436867815aa217128433086fea21319dc0cc4c5fa1f2317a883d107087e10f45f85107993a112c60346598d2a1962340c1e320fa1a042784b4383ca078c5a15105867a2ffa881c04100b14406215851aa1ff05e40b750fd8b8e148287dc4dd17c543e616882d305aa43de0fc81f7084a43d600a8176a1e70b441698ca521b2313a878c065010143be16882d52063) (q (ReplayFast.packedGroup 6 0x11ec22c8df91c1a37946cc81851f921c1427983271c0513ce27990838a9214727e4c41b0cee19b47e48da700e206ac0e18c37064e01147014de5883610640bc8d010e6a1ad433b84d7038607443978da69bc711ec2f585e31bca37b426e8d4d210636440c28de31bc2115c1ae85cd1bde37a42d38b369bc700c4230841b086e106426b83270386378c022908982c218b63168306a10705e467b80a11275379621b836106aa37b426e8de11bca126c86d87150e221af4310873519ee05e46c8905b88c2120a642cc8520b541c624d84ae990b321454e84dd1aae04045094fe79fce2a4282ccb2120b228ca833c0a1123132162f585e306ca17446428e211542284c1f78a9aa0b732146f64fd580723f5282cc0c11371415e59b82b1146540060f184829ff716a459b40758bd60a5414b81d100ea06aa7f2c1d103513f6651990ad166d32f60188cbc9f730bdc8854fa9a17e419a7bccfb721713d562188f5498e714f4639440587be101263cc5ff18f13d9e21c8f788d030f847dc4219899e1a02027c04f04311d3e09e90aa88130a9c204416f82de1d3a626c46918991f0609e87c09827051c609473d87c61cf27b0c02f02b53d3621e8ff09e6b110c7b04cd5859a43aa665c3e3213d32ee0f2908a9963051c7ec474b87ce1d2a203c3f7080d310e06f8c42995b00a43764c0d806e3032655c53d2179328e15490b2992f04f47b3472f82a61cba359c6110d651cd621e8734990b137454e4c8380ca12740cb4c73886610c4070802106320eea638c54520e111ae234846b0bf9319e1f78fa8846f14b411b4c598336325a629cff920ea0dda628cf4d207a3cd2626c4a3089a10d2621c16b049530fe110820b1b9930de23081609847083c1138ebe983b083c1138ed0983713fc0fe47c187c63fe23dfc7bf0f8210d260cc13b028a05044744c17931e031453b4c15982a032405f89e4982b26040628a5e9827078c04790891fed2fde04884cd06ed2f7e2f185eb0b952eee3098572976713347bd473d81de1052202c73d0dd2101220ac13d0211104e304909687231bec3588f8684df089c1098be6812710540498ceb04de2f4c660835d199629c41a78cb684df0d84049c4150126032e62c820f1801024e137841317660e4420a80cb087a00d418486b70c42300410d8c77012615242794413882a032c1878412977313ec6174bb39932105619784151766328c2298bf30442320c2e3821b041e31b4628856b176b13ec28d4bb3882a0cbc5f9803d067a2ee40ec8c36975332ec5394b99842e2fba20acfbb082918de30490008bf717ec5f38221189917ee107820b17dd10560658391087a00f420a8beb1fe21afc35b86370c421214130833d176600ac8814415887a00f401b83090d6e188466a848484df30741378c2317be086c7dd8c1484df089c5ef40938bca04840258179047630fc137842503f20bb411d85fb0262024a1c8c41517320e44110821b175231b47dd8c98975333ac1d0839b1982330c6428be118e50e465cc84150722116e1138ca687232e6420a840107fe0e947ed83010722116a5ccc41517322fcc1d28c0e97332e646758bfa973310541cd8bf2882b0d7419784148c9b303c22dc20f18cd105620a8ceb19960e8c6694415999608761cb8cc08197032c10e441388f60d0210ec4011731032e065822719610766014843f1ef21c3433586ec8197086c6388fbb1959024e14281d8807b116c230845f007a2ed4621846108be00f45da845b18322fdc107821b0126306c638403d88be118401e8c531961024e2008c12807b117c2308cad1f76117c2308c7101ce117c230821d196232b41978c1700562ea42068413082a0ffc6758fcd177615241cd80b1061227d44f689f30d6a1afc35b80930c9a18dc31080cb00b2122407783e3007a1834363421d843a2fda629c22717ed2eb62b583c0975310045d68fef1751306e0bc804b187d304e6298fef18252eee2008c1b1fde32aa5dac40117763fbc5da4c71880231c47f78c1497ef10045fb4fc982a607143974fbf88a643f27ddc56b1f993e8e11d81f899e700dc8864b2d965a28da670c3e9171f0fbc5c74cdfa0ae3eea666c0251f7d331601f874c965b2ccc1f18b2c997b10f4050905a94070ffc5014c8f894e06b25fbc46108be2e665ef8fef17ed2e4e5cc8b92982f1004230845f182e3fbc6474b9387fe2e4a659cfef068132b62008c1d1fde32b2658c40118463fbc6594b9997320f8c53b4c1f983e3fbc6574c9f8c82416263dc4a709912f06306864e91f3131c5174095999a025447c8401078215ac63d80e7067a2f0247cc8f919c131867f08552988701347d14c098d6a3fc22b0c561069529c61ff8103078a0e5c53849cf87fe29e45ca83e3173512be22189ce869b0ffc03bc077095e0d325ecc4fb03f9280e2e483f491f3089c604465f8b3a0fd21bfc01301190256666837f197a02541918cb086ff0d44501409591f231846628cf3193e02545ec8a0306fe0d8c66f437f80ce00c417c844309360c1c35a86bd0d82310c1a5831106f60dfc3dc865e99e70d745014c619f92100427c8ce1071a084c630409586ca280a049c093012a186a66bc72d0aa528160f28cf29407302466b820f18c22804662839713e30ffc4f84a0188020ffc66e49ff849a09c24fec2ed04e126264c489fd1406) (ReplayFast.packedGroup 6 0x32b433486bd061a1c2c7284dc9820e070c6d4c437061a0d546d4815b006e00a469d4da98cc619a433b86bd0e5e1c2c78a4c5f88ce317a6d3caf503ca24ba6d2c20f1d8d368e05c84509b3b1a2c332815a9b2f04ec6cac2af0e6d1c163828a9c9a3700bc68d90f0800700bc0018d1ba1aa056a681c20f1d9d316e62d820f1a393406019815a99ff0f742e84cf9841e346a546ca8d153932f630184089563094c5584bfd8426370a4a8c95104c20954478495192a2094c47f4b139b3a084c6d449199c0a084c6e4480782861a02401c0fd053519460b282708a13316c681420785ba081c2a944df96e6126631a8b9688a30a1c0fe43fb828614b4069860908161bcc1bfc6950e5a08dc109854e810f17fc286854e8107012c024824c80ab18240a1840a8017002c1bf4031a0b200c404180870926178c7c7811b01061144227847b086e132c2f88993091e2a7c1fd86071bba0cec19283bb00a9021e01880870107137c04144599626386a1fdc99304c22a7a041ccbd0316264c04184dd01ce33fa041c0e71a0100c601884590106123c2498a9f0c0e1144227847b049e10dc265899304e60cec1928c7100ab200c4038919152e2a4c09f83fb0a5619445fe8e1d1be637f42a980550a1e1424188872b06121bf435a8499082d020e2278e29091e124c0418a9e88b3137c22c4b1389ba386222cc41b0832135c642826b030a074458984dd1b4a127467f8e19065e116467c851c9aaf106c20c84d6990b264c361c0bf142519e633c81608ce719cc3618f80951b24640f18a8c806332140184cf98b3a38946fb802b095d18d60a48634990b368c67c817f09bf321426e84de99f3368c24981070386368c0c281d119f2137467f8da5093a10dc1868df700560c1c25786b50b3a19dc15e8277032933e60838da3162706140e88e251a02369c1868df91bca38341aa8b131aad26a647681e3135132f66ee84dd1bb52a460138cf8935b031465e4845935a07944764841856a07f2382ca9103c22a322bfc60b058e137442088450996077c0a28af305ba059435786a716322bf436b83fd0a5a1bf424c809109ba0ddc22f8f670e0a1c2420b8f730afe12e26aac0c5164135360a08635165d32f649b81e516192cde7f68f8b0d6518d630890330d65015e31a80569627019465e4a359626079449e492d9376169605f8a34892300640464107820e078c0f08932820f2bbc0f2892c8107143c54a40318bc6041c2d2803105d217ac0418b1109220b646ed844f0b9a3fec6ef44918bc60ba458885eb1bd6113c2e68b37153a12446ca8b348107178c01882e9010e020a630cc610815169e07181650495021e2498da28107020c2f1803105d217ac6ed82d9010e2c542e68517162609844d640879bb60b642f182e9083610dc20c85ad1c3e0d741b28df71aaa2a440c180870386135a043caef03a236946418fd70cf9020e0188deb0926178c1748da280634164043844f1bd6178c2d3803105da04640418d5502022cb64bc8671818a28ba041c5eb0bc60d941aa85d11c3e0f6459640318ce2021c2278deb08ae37dc21b80831aaa00c40bc83271b2e38046a689330556241213cc63f189500c622b844f1bee35540188deb083a106c67f8185014201d47d18fe51b9e36948788fb104f1020e1b280870b4e17ac2f185d1010519c604385a7089e115c6fb85eb0bc62a842e883651aaa00c41a890711c15169e2ce85a70ce2327e135851c8ce3169c2278deb0b5a387c22b8df7086e327c0bc83271b2e38041b28d5508ce01146a6893303c20abc0b080030c7a19c26a6c03108ce01140f19088993f113c6f585ad1c3e115c6fb843719fe00ac1b283511aaa382c0508c9f1895169e2278deb0b5a387c1b28d5520ce33fc26fc33d1c31021e2f585e30b9a169c6a680871bc62cda043c5eb0bc617342d38d4d049e137c043826b05da099409a8de316722ccc580893f927e102a6f1c5a91bc5021e2f585e30b9a169c6f685a9010d335e2968552927f1bcc2968cd6810f17ac2f185cd010724fc58a4003810e000c0414ded9a9a378e2498e269a9b2a842d685a91c46389c1b2833f1ab2419c68145a78bd6178c2e68deb1bde124c55085a71bd20d946a6833f20ce33da6d1c91903ca2a422d5cfe10815169608385a5089e38922d2c1070b4a124c71245a58bd6178c2e681071bda38a482b8ded09962a8454d89190b4a16ac7fb862d8dea1c7427141078c5a041a6ccc1df15e53656286825f1dad041e2f1810705d211ec6f68ddd05b22a440c58c85867a386a49fc1e5127d30de0e884d680eb107420d84190bd601d411d81fb002a03d40bb81d105312c2661b8b0898c702dc0fd4c37854a28ca083cc85020e18b626e905889e7318c183410789e611ec21b8d57020e0d441ae8e0d1bf2019c0188de51b32061423083271c06011418386b50d7e1adc33686410c4230dc8008080820f13cc6f18d5708f617ac2f185d11c42041c6cc8185061a355c20d8437083237e401884d7064e070c70180450c5a30da083c10702f234040508025010e190435f87351bf2115c71485ab127d13ce6f1841b0bd6178c1b2836106aa174427984dd1fb22cdc13b85ad1bea382424d90db0e1e1c5433b866d0d7a1bfc39a8da319fa01c40bc81ab1b2a070c61b8327008a37fa279c5eb0bc60d942e8835506c2)))) (q (q (ReplayFast.packedGroup 6 0x178c2f883bf092a15e2068c92d0a920024642884b0be2169c0688437136e2c5c57d8afd127214b406982cb07fa181c2f584cb012204fc5fb86d30da21b6436a86950e5a1c9432d85dd046e03ac13e81e9160e0a5c15a8a31053a2ccc11a80ef0a9a2ca426e838707ae0f742db443781a232142f885a70c0e10dc4d789b111da11742aa44378c0e050c20586f30dde1cb4367843715ee316e12d8377212a415466b4af7886e093c1fd4437925e2fdc57b40d18c0e32142f885a70752070c0688c5b136e2bec57e852d213a2c7c348872b086d316e1d481c301a2181c2f88c850b4e316c6414c658a1e319262dc3771455212e2f885a70752134c26a81c3107e342c306884b1a1a341c0a180d116321bbc3678bf718b534363d187a50869212e424884b0869342e4198835086920fe41e883f0869341e6838fb7104a0ddc3d14d078f4a0ddc41345a784ca169a682c25919ad33be1128e1c99cb084c6e64cc78ce2320e4d880c912f1176607083ba8aab12e47ef814312f115462aa85d90aa1316e3b7876d0869314604e813298470fcc1ec4c1d8a1e14345694c0d8de61bc439687250a9e176c7de4baba09e16d2416c50d10592d7605f8a1c966b035430180e89663093c132854f0a5a23c2597c24f03152c66304840a961f038c12645a5a09e331a018c6090a1a2c42004c5a51372002458785a50062114c22681071376181c25989b71632130c4de4b198a1a25e4588c3ef192e0ac48524b0f8b4a264a584c0bf018a29d2338c0bf0ce12bf6598825b15f524ee12983fa926b409484a45a58b4a1b0e05f8a308b4b1b0c004803108a611340838935031624ec2d24935801200c4229844d020e24d42d28af3849e0fec515c0bf14552ace0698a3581aa2aca49ac41b083224d426b493b84c20cf47b749358062113400486c304ca05940c14933828604fc49249199f263fe2418ca7307f6292a186cc1d061a389a284cc5b0a1120b62d885db0a9d15d63928cc688bb41d45fb430d8426089c6e742358a1a2cca083c5e30be209ac2ba40d18ce6317a067c0bf182d030e30183eb1ff1028e4f480a28013002482c407587de0abc59b40099fce01d4018844d08a612cc422845d108a24d402985e3099617c4587860d001228d42ba8269049e0c32004c9330122051c3068831105a041c84a8235097241dc6d3847d0dde1bd40b286cf13d2060c5fb80a3049e019c84880d5019e034406180088d2f034c074407580ea3f9a346c12304991a2e06982368c5b0f641e980f71f8115fe304837782860dda25cc60d0815120e611891880eb00c422681850316093c2418b11137201d46a64483935a211222ec1e5018a24da21bc50f0a9d0dde34b909c86eb041c49d8d991621015e02b903c861b03a406980c516b90b16296825b0aa508d6306862d0815076605c813280eb0a7403a8b08806f03f407a838e8063321401882c5061a24ec0ec89b9027e014c249841b0832178c2f884d71632070c01b833d046a060c2bc8165166a2bf484a8b2e846b02440298493086e132c1278179175608d40518f610cce19947b9862108b908d632189e90d9e1ab41ba8377093640f438687090d1e3dcc0f390c3097100de2498437064e0cf4199803702b619943108c50806f00dc0178d7c83b310dc0188c85058a0c34249893b030a05740c5824f0836106426b8b1903a2059457e8235038607647b080a10cc6199c33286771ee618846418d0b08bb120c20884ba83b300c464282c5061a10dc249818b030a057420d841909ae070c0b2845d162224ec1278b1903a22bf411a8ded19ca357c65681d90cce19942088f730c4212e4244859d20ae15fa22ec2d70d1508d604881c309962bcc0ad86630cce199433b868d0c42079c11a80a11a92341424180650822065a11ac2cb07fa35846c6872f090612241ba841108ba182c36986d5032a1a542ee827b04692fb6071824a861b124c20d84370832135c0e1830d181a13745d581d117da3d8433186690cee1af46418dfe97db0ccc6798d7a975710dc5d58f610cc619b4193833319e638ec62f8f0c975710dc6ad83270666360c5d58bed18bd30361868437181a00bc0ad86690d7a0cf419983071e490c3620d8419061a135a606c33d1b0d2eae0ad8f61006e35ea585cbab0cc50c360e18493030a07441864af3805200bc677430d886e0c346798c0d02b6198c33486770d7a2bcc26e8dff190635ea579ce511afa34ec0508d1a926b2c2c0f28934858b00c41628af31aae0b5c21b81c30d17079c34586651a012bce6428031058a2bcc249841903160614132800b02ee10dc0e181d1061a341c67984dd1bca393a683c437061a36a46798e509a0b34340e88d04800b001425e42c5990a00c4162905915e72bcc26e8333067a124c21b8cf31e452bce21b830d19e60cf479242c5990a124c01881851b922c4449d81df15e607446f18ded086e0c341aa8d0702b619a433386bd1ee61c2c1624d07805200dc6834e01a196199a6f6c437093a12ec002c70f0e2e19dc335800502b5378e6f1893b1622077c6d44dc98926061421b810703a2372426e8ded1a1600a40ad86690d7a37fe186870b1c9d37b66e484dd0926041c0e18de5886e0c341aa8de502b600a401b8d389bcb198c33486770d7a1cbc3858f129b93124c083818503a237246f1ce531a1a) (ReplayFast.packedGroup 6 0x26da305c1e503be02fc52245518286182458c86fb0d6227242a8860a8ba3131c2e843778c1224d41bb44a993861b54338437f898e191a067c4a9019e038e4bc88fa819f12a42f180cf01c63e3c09a80d105d20ae4159829d00f6242c32b826106fd195e3048919131a277c50780ed07de160c32b874e9233078c4bd89c1081227321bfc47b1612078c25c80bf0de60dfc524490b8952241e4e186d592b62cc2254c5e3019e038c7c7813501a20ba415c82b3053a01ec33884a90b9a098447d45cd8c1209844748901123223ca254c4a90b6f173447d44a980f6178c06882e9053a0acc15c8f8f026a19c408d811908d211ec2f886d504923d94304840b09521bcc1bf8916895317ac31b85b712d612a41ed46d58bc6034417482b90ce211ec36a88e907f6242236ac5b7127e254a338c9c30bef02fc48a40e3928e038c228c26111dd081e304896c81c7081c4a380cf01a211a44ac847b11de25144b8896508d217c43388c4301c63db426b8437095606ec0a585f90bee28ac04e84508ce304fc33886ab817e28ea338c1e503be291c52282ab138d081e47a82068aa31b540f08906840f033c2f88207188615543bd80d1128a15445328c4c8aa323bc4a380d10aa2182e05f890a8aa311a423d84d7095606ec14e86b3135e1aac4a4837f8e5a14342a8420791de251c4a2860b08d211ec1bf8959040d0dfe1fd894a840f050c2f585e3128214b4103837f0ce20a74379894919fe3fe2532c5550112022c7aa495d81760e3a47aca6512ba098447a4a6584ba097c47f4a4783ca077c0a28b3f16b2291c522459f8dfa167c2a54a3b94ca078c51d4a679702078c5a54a47855e081e2968259040d28fe76c894f889633ca4a0c941129d27fe3018c52927f0fec49f49c7840e26bc2968b3c819f0cec067497992f2078c5be4979817e290a4adc1e3017e291a305c60b0c0e256a3c5c78b03c21de24a0c1e1128125264a481e112e5033e23480cf12b3128c26b494592b225124b2c96503c6077c5bb49718c12050c4b6c52b18c125664ac81e5138d25965a281e516a125164a2896c9287250c4ab81e112c925665bd81df16a5251e4ac894716fe077c5ab4947928e2d224acc97912e1033e067824f08f6256413288fb1386182449f814708161bcc3968cd7139727540f189be927f182447488f1027a24fa4e1ca0d1396078c47f4959819e23be4ac89c311ea078447749c992b61b5448949c783c62d1a4acc9e711fa077c4e448fb938e281c0f188fa928b25140f0895892f3251c4ae40cf819e0344044808b0be20c945aa85d8819f27fc132824f1612033c4bc81e310c927fe06884930ef627fc0dd829d08f6093c5338c15161202fc51f49ff84e2178c2fc85f70bd611ac2f88157095601c458b843503e22cac09189fe97bf3e3c08d824a913b211412c87ac90f3227412b88789757131c5074451826607642284ba387de2eaa350c71d0d4107662fc85f7016e07625bec0bf15012d56214842f09ad08ce0698232969b13ec0fd4a3f83c20504103852b147d2cc650680bf150d2bfe57f8c16840f182c103491981da2462595c5eb03620a5c58b4b299dc613747704b2788be3d9a58dc459041e2c6a4c0c13d02862602577cda51c31299e577863514cd27fe0bd89fe96373b1c26e8ec8962f12ac0d74b0787ce2de257fc0cf019227e257ec50f0a1a27ea57dcc431ea9176613e85d894bb0a7c15582ad14b9299e05f8a6695ef055c0de4af39f6611bc1a049af966e1acc1ee86ab17be1cb44d749b78bf217ac2fb85e3136d2bbe5d18b7d03c22d52515c5f90bee01be037806d026526ee05c828703ed26e60f5906a936f11d40bb49b58192262a075c0e301d609324d9c125053526be2838550935b0334126445d8a1a182422e49ab87c603bc363491987de24643a7497992f226a60628a3c92f303045a683fb1675148e2918f84925b02fc0628a4a90cb02fc062890c8b9b03144b1436f8bd6178c2e6836f0b9d0dfe069852d06fd212e598850f11ed21163da825b10c91c7e0ab815502b2420236ac13b05560b72369c1470815195e32b8fbc8da3146c10a46c38492091c06f81728ce3098c821850d17c918ae576829f15dd034606890588b6f17fc09e85328b4f128c264455582aa05641234533856214ca2a6c3231ed114ce1f7850d08bb30347fc4437884a10ac26b40d181a219c44d443cb8bfe142c2a740d181a226e40688d548687038c1a18c28870f0ac451643438a0a0932194c26903010346068884501a226b213ec30105fa0ed2083c329030903ae0ac83010a0a10d2068c5e3190a134c26a80090be20344851826b02320ba4075883f092a041c2bc851505823eb419e81d1031103ae64290a30232134c26a80090bd6132c3068671135e34344768979092a041c283851509f226f483b90b706860e1a068c0d10d8626da068c0d1190a08d426583f70c1a09f459389bb16362bfc06a8143059614cc20586f30dde1b8437e83af06f224f41fb85eb0996024483b862b06860f2c07583db165509f630680d1190a08d413e83f70bd6132c4d789ab11da26cc16580d90a5a051c048840b20ee1bcc37783430dc21bf431583af079603ac1bc838787b626d213ec60d190a08d40a1840b0de61cb413e8c5b145509f66428af3046b099483081650e3d034664280d104d6)) (q (ReplayFast.packedGroup 6 0x326a057c631193602bc1a78cb8815f0d345de8631193602bc21f8320815f2f54033834d177a18c464d802f029e056c057867886430ce404a40af8cd20c8465782f5015e189c0228339012518c65ea802f0896056c33486bd06120e9466d8ceb0736330a1a6cbd5005e3104050834d1972019c04086910c610d361a68c2d1a36112c2228c9b06ae3362348c401007e010460f4679844e336a057c0b1015e31745008cc28b4b180c2d2438589d60e120cbc0650d22103c2068679032d1a460ad86910cc6104433b81968e5710fc65690370cdd1a46585815a846f268c05f8a24810f160c0f58255046e14b43958086846f1a4434d823695130fbc09e906e950f270c7c582e095030f9c8324a7d82363e3a533c539076903ee16a84d50bf903de07d80f694cb41a42d940f781ee00822cbc0fd2035164e1f983d281e3164c2cb843480d319dc034819901e2186a530c61505d10ec625c9049076129661f782af196119860a9866094930b4c29d85fc948b089c5224a479aa608446b64a458426371a473c4ff03f122ee45d88bd0a1e239a45dc5110a1a22ea04dc1d70baa026c0ba44fd8a0213f42fe4a438a7a17f428083bc94830e546f84a3b8732384a51ccd9d03cd28ae27b84f50bf916be2c083e50b5d273630183eb0a22160c83684029397025c7e549c998ee31d409949c78a6e14d421a42e183ca0b824e0c48b1381270e30686d29383123c2c549438c26172a493c2631f0d017628a8bba80b714e41dd400180ba000402d491b92362ab449381df157d15462a8894288e711cc2fe49a9983a26a248dc9c103ca078448d49c1954e078c49049bf87260e7c7a449afa17e008404c804b03b526a6568851115d125e6560892903ca2b920eec15503b925ce0a2860a92e30bfc17d837092db0a9c1568b6692d7051416f496589920dc24aec4532202132249bc937161a0794590495b961a0a7c582486590ca3a0a485c90b1d0a0e9474c495987423a02211c419084613224a9ce8507363a424a8c4a509911d0e03d81be8127024c04a42db8c1e1d0c16d4497889a108c2528fa1092d015e02084dd0872015a4a5c49b21b5252650c8ac305522ada4a0c3ed07be298249fcadb15c60fa4511490787da241a027c0b7009d042e1ef810a88e312ac23848fb889623ea32bc4b30cad1a2e12d868a868715141a1493589a2407248cc4451ec1245e2a28bec922b037465545338a663eca489c53315e503ae0758f6892232dc452f83e316dd243e6dc82271d2d21e61d2887892170e8c1d08e8a8cc31284330872e8e4730a41e0447188e230da305d0090e46182a484c39f07263502483c3df144123f62238e2691f7110c21e8e2491eb10fc222844b1e5d11267bb844908963a2a44ec89d074a0e6c6a0489d9a7a0e7469a487987363852432c3a51d2d212e35a86c1069521161d083088e9f3a4c1ce83a51d011b566f8839d1bf51a7e0738dd68d2714144ae465788863e72327c60d0286193a254c65709510b8630782e08ce33a0c4a78db88caf227413188448c17183c27245b7829216ae308840b1f164012299c2fd05f60d02254c8790f9911a623784d688bb18242d58412846f08dc0878280881306f414281c087af195c0f28a6686ef142c1f5906e82c73e7c7de411582ae06e2088c04502c5028e06885eb0bc617c405180e304ca0ba47c7829d05660ae409a8119023609247b28111022a270c47d8609123226344ef8409141d045605f811506ee078c5448a59150214342c1906f07ba0f841eb8a7c86ef290c524826108ba0f741f083d71481045683d8a86822304444e188e911e6240447d850d0b060fbc8374111817e245448b891104c211741ee83e107ae243a051c0d10996028c14e80e305660ae41bb89070222272c165852d04aa11a44c689df141e07ac2c185ff022911a6303891911f50446088890b03c628e40648b3a8223132c165825b0a5a11a405f8a8914b217fc0f585830d161a4c34a869d0e020444140446983c602fc4d4437789962544338886511fa23c447488f31202181c165852d03d6160c08acca30d3e1a7434a8745022a08da071c0e30c1623ba071c8ef018a250a051c37701c60ddc23484a901a2028c0e084b30a6616dc4c68031175516de25981e312f600c426389cc8a671b54127884a86ef16dc06880a3038211a447a85e305da04d425484c70c121b54127837711d214cc480437786ee1d3a47ac46904e21b523a7c8f5121111a606880a30382128c23484d68b9b0a941538a688aa32d0c2e68b728147028c47d8551014625e232bca6703be2d622e6c1df169d154605185b686df3a7c1078dd48227052420540cf9292257a051c4a9019e01ec06885e30aa20dbc1748f8f053a06dc15982b9026a062c02985cd0cae0984304840b21221bd408980a28b9b17343a7833d16511d3e30489130a6625ca1b7c0d10aa21d3c1278265126a12a40a3860908161bcc396893f131a2754299852d141e153c15c850706dd24fe0a3860908161bcc39681e3137e14b42a7850f138924d642584a886ff0ae41bf484b87f6212c0f1890b817e293a425c3fb017e28e23a7c55109521d3c474813d0c12102c379872d109523d60a186090a660fec4a9474f84ca093c1fd86ab817e24222a8c8ef0aa2182e30586aa8aa323bc25488f50aa11b560c581830096) (q (ReplayFast.packedGroup 6 0x107c21684c887ab0bfc18083d507a604942f585d496930bfc18083d507a604642ef82ec948f291c6c54b4792e2131c291880891c70bfc1808c54911713345e045239116148c423488b8a4640a45a387f91116238c65e88d2968f131c4b8452385f60bfc29183711106131c5a2c801160702fc3e8496583d61962441c7a5017e1f62291c41f085a0bec17f859d12ca0bec17f830106e212cc5a0852307aa0f4c08c81250bbe17ac17681b30ba9148e8148601046a2c0c09c88831192221c43882a90a462cf2441cff90de21c9459e888305621a02581c7f50fc61fc40a38b02968340a45a04b4396860fa41f788c896871fd41f087f0968308d45a087f50fc61f7c1f0834d0fe21ff41ea811921452d061f483ef1192221c43883d5069a046485188d6967f2cfc1f883ef11692cfe3f583eb0fe9224e6c58d4701423a623f3c61b0c5e0162394d01120821ca23dac7e7112603043da4b3d855216d22c9c2ff0602163c2c94b3b9e823c841cc8f4a9663052415186809657411c81081ca9653024445040d385fa0c0406980d5163321a461488b0961f088c6e64b0597b23d9405c8f6285df099c29d824902360bba280c501071529166fd821b1db924fe49f82230d1524fe10582251ba5241e483893e926329144984ab1960a206a2bac25d15610abe1f78d95055e15d43544aab924a078c55544a5894612942fe407580ea240a586c06f18a12c2e4ca81e311d52c1640881e50ed103ae2a280ea8b4b14442d24b03854e1a0257ac4530f712bce26284c1086916961f585a495e32c24064898c95db43240ad4aeb9be60e6c7084adb91d6266c0f289a2954b037455248fb8be2178c2bc48f591ea23ec6fc84391bed279e28a851708690ce630b833893ab2754129825113cd2b0e0f28abc957f0ac45b44aaf955e078c4944ab78c2a30ea4eac9d504ba2d7a556c3a51e9d2a9e2ce9082954b14e41dc40098012169a039c4a700e529561058dce8c3b10ac30e49e5806a0c1a1c4c2fd062e03741dc8389086906a60df89e480e7323c0d4807303b527ee0a38b1893f3151458749d1841e39924c2ccdf0e6924c60ee8dfa8f77311c610461d833e1d421c0c04105f2187430d8381218d015e01280568d17083c1108eb0814b401c052465981a61964345410981da0aa408442bb883610ac29040058f76321c16882cf057e0aec00284c7199d001616787bb190e0b4415f859d013e24c45ff8445130a2f445ee8c2b187a0714002498597fe111416782d10f76321c15f89310b3a1c5e25e87170cd62462498c2d105aa127424d8c2b206232d23ddc7bb0416189462b48fd94ba173452a47bb844a33423dcc4f90a411ba615c82ec8c63100481d410d89fe07fa055c1e50c150296052810d0155174616580d30cb51056048901887a309d4125427f9ff21ba41e841bf93ee27d44d8898511ee04e430686310ba210547d3807b205a271481489db130a32f44fd82a5136218c413f89f90c2e0ba40df826703d62742318c98505720acc4fd8cbd13b5105647b89b1130a04e42e88fa718261bc44e286552052276c07682a50829174613f89f90c2e26141f785d113f509fe13f89b08ba30f741f189f30b1e174213fc99f11fa09944e8827f053a0ae4159863113f509fe13f89db205227144fa898511ee04e44fb87b903c6325c7d3810313f60f741b387138b22191a13fc8fd04ca27444c282a50e2607ac4fd89f7037f26144fa88f7098e06fc1ee83e30c8e163c4f941bf81da3fdc80186ef00f61a6c0df818d04fd1ee647b87bb0f7240a406b89c491fb1ccc4fd854911ee261428e8afd05621c4c4ed90290566271473e81e313ed1cce15c8a608e27261465e89f48d23084c6e04631810e276a30fc419084a14821a6c2a7010d0ce6133853b0af10c860f184cf0c1a3d744e143038d2630a20eeca45041e3aea0d3c43d11f906560ab81dc82c3187c0b0415f986a027c3488631176e00fc0d38303189e0d346508339184e12741908bf1088a00a40ad86630cee19b40ca81eb02bd1a460d38303189e30d419c8321069a328416882d305aa327426e8b4103d62cfa318cc3506720c8416882d50d2205fc3188aa48d232fc40d38303189e080c63546318672069c1818c4f186a0c8416982d503d62a8a0d3c339034e0d34831462b8142020219ccbf1186a18ac5e7863101422edc34882d505a240c4648834d1942126c04f89190cf2198c26e866d193a317c19c469185aa0b448188c91069a32843158bcf093630d431881e30cf22fc2080c02d0202021233cc44501662462318c62b179e0b54168903119220d346508bf1123200bc13cc2790cd118ae5f88bdd0c6232020d3c2d1186a1a44315867903be0b540d4842b05a6069c00c81ff189e24c40f5892e8cf30b3c34882d315ea0b4458182d5035210ac0d3801903fe19e2348cc35064218ae16982d515d60b44576862b0cf307ac627462b85a20b4c16a90dd0c4a324c652839d15e10d3661a82d105aa0b3c1a6867918220c84315467997e20d3416882d50cf2309c25381af00321ccc16882d303ed19e65f8829d031a06e4318c07b175d0d36640834d098e1c4a1a6cc8117e22f241138ca486730cb46464321813e071461341059e4a0e6c7a14103820604146b1414f82a6019430d40af815e301202bc0a100ad02be057894f06c2) (ReplayFast.packedGroup 6 0x1b8c09f8871185222fc1bd90a90f8904fe1fc808d05b21b4c32087490f12186c3e2813f0ba105d604681ab02e909fe295852d163105d62c483f905921b4c3c0810b0a4614b413f86fd0dde05d213fc4cd0efd06ae079858907f20b24369814713861bbc0d5852b080a09fa0d5c9c30dde0fe436982fd060206ac4588c2910d214b413fc6fd099a22820d5c9c30dde1b9c0a383f90b3a0f7c13f83cf06fa0e440d5875b09ca14b437e84cd114513964e186f50e3a1bbc178873d0dfa13947bd8529093611fe23f8f7c8723270c37d86ef028e0bf418083910e7a1bf429283bd019a196c04885d28e7b13342e9439193861bbc0a3852d0dfa133426788530022096454341138722044a37fc6090f811ba61278a608c6f085c31b46b3855a097c35946e585fe0c0437e90c10b020c4a363c6c70da71f3405f87fc8d8f143413087c50f360ac454485830b02183a329c431083e10b421382fd060214ac29687bf18521eb2320c2fd060214ac296873c8c370244454460f85fe0c0432945d385fa0c044338c291145148e17e83010a45104e30482fd0602153c209852d0ba516a617e83010a5614b43f6459f89a22f1a257ca8920de12860a1879a88871854374440f899a02aa1e2cdad129e39a21c1c2c7059a004442c43139192165c44343058c1e078427342d9899a22a213ec1e503c600443d441ab83ca078c008885682e3019c017844b09420c2488486b4816b004442a401b8862107c00d852102e1006e17d801b016a00cc13e8431083e05c42e3851f0a923f4c24a894f11ea3c947418aed1e4505c640487eb017e1ef205ac01b05f602d4776870b0d723dcc08083011df60bfc77b82fb1dda10c420f85210b3a0e6c79a8839098e3c02080c2271e0502d6110801b803610b405a8da1060a379c0d583050da6379c1808e1105fe381c17d8df305b2354403381010c72190436086bf060e103c0b886c71c2d0b6605a8da1060a1b4c6f382ff1c0e0bec6f98431083e06d46dc8e1b0886126c18384af0d7216742d48f731c3a12ec28d84590ad20b646eb41ab8356004415587d8860b0bec6f980351b720c1405a8da105fe381c17d8df304fa0cfc18981b30b3d0c4e70d84590dc90c1617d830115d502d617e8dfd0602384417f8e0705f637cc218801f05e2054c03584a1078a19f437f827703fa37343698aeb016a0c1435a86c10db6186c1a4831307051b4e17d80351be50f1617f8e07094201ac1808e1105f637cc35e86cd06960f1470b86c715d63fc2363c44306c6386a2cfc76f108e07940f180111045065e0178196816700a422280b302b50b6614e82d90f6a138e30b82e8858b117c4c2427d8ed609f417e82fb06821e3424a808d11a61b4c379872d028e237c23d83010f920b1443a8c2911820984103427d8ed609f417d867084fb0bf417d8341092a023423d86c70ef609f43c481e310b109f627183211386217437988230e5a167c292852b04fa215a2cfc5530a96093c399850d10bd138e1fb877f0f221dc426682cd0ede1dd40ba86f30dde1bd4396871d09c6154c2cf824f0e661e523bac5250a5609f43c146c785fa0c0400881e50f221e240a484b90de61cb4682877518521e0c36387628ed70bf417d834108f620643b5881d102618340a384b90642133437a880b0e3a00440f284e68223119c088482180d61284425480985f60c043dbcfeb1e4e0e6c7a246c784c6081a2e9c87d18522312043c7030dee100a008c011010d07fe113868a810f1e6c06287ea80231ed400885d3017e021a06cc0c11101021e0ff808701221eda043c6c7205207fc1ee80870f5a08d47e987b101da1f441548583027210c400f841f03fa0bbc3e6851b0bfe14342848a65014227446e0408781b240a404380ed0f6103661fe87b6810f40a416581390fa21ec41548087022e1a8c4b840878862107c216842705fa0c0406680d90f7e0ef429c80870f991f562f881d68d8f07fc09c8431083e10b42138835109e0ff40488809046a209c41f8c970df61b1c2e887a48f8717841de46c785fe0c0407780ed1076165c41546538f86165c3d845d38ba610c420f842d084e02fc68645d38f6a185415c82ed023640a400881ff02720f74218841f085a109c17e830107e61f541fb85d301221b1c3e187c9037e1ec420285890c1a13347fb82c90ca51b1e06088b31172220406980ef0c1a0b24363480f8572131c0e0473d90e230a445f46538f7e1bbc1de85250df9174e3db80c11141148e3ba8c290f05004600881fe87ab388c1078ecc83ff1d8c05f876682eb01543b1408d811a235c30688de811b181c30488d280231ed400d80110a4601ec046902903fe194c1ea873d02ea20821bfc431083e14820bac431002e107c2138615098e0dfc39982b905da17ac2e9811d03b605d4133851e8e7b2d0c39e43d5969206c41ea473d82721cf4084880e8e7b19543788c971031194e814807b0faa194c05f87b08ca708d40768cbd054a23341f1873d2006194c34d8f8510e923365a288e30e6621b43e1824f04d60fec466497183d6328a3eac0bf0f8907fe00d80110a4602343ea9029003e10c411a81ff0fbe1f8c3fa89710ffa09ac399879b1002094c0f58b411d4525c649d879a8fdb1f7c61487ec8a47148c3ea8b4712e212cc2918821169640a4407881d0552160c63388189697))))) (q (q (q (ReplayFast.packedGroup 6 0x3e3c12790a304ae05642f58125053617c438f81290c1a081c0c28053064e0eec18883fb2122035443543118d2e21da103c47b064a0eec1038877111a230c25c86991371081e1fd820710d5095e0aa833d06760612117c26302aa055c85f81d50be2178c08e871f10e608bc44b8f8f2146093c3e383fb11b908be131822f04ae0a843fb43018ec20fec3c742ff85721f4c65e881e85fb05540c08c7d00a61ecc84a84951135095e85f85f10e3e21cc31a82570f8d08be0ac815502ae42fc0ea85eb13662222116c27b045a08bc7cc42fb8ef21ddc150876485271f5c1508828832b05640ab8293052a04942f5819485e3051420742ef81da0b2409c83fd0b06180459e87410e721b5c08b86fd07562fda16ccdbf041e398a165c4b315ed098e13187da858f05640ab82b71fc509fe0ab84c7037509f612382450bc229f2131c0bf0f4d03f60ac868b1bdd034e07e80d284b315642b185fc835717c42f1857282eb14dc23c41379eb639f2081c3e707e20fb45d040e78206359a069c15902ae166c14d408d827604e43bc4087855a0aac53c401f959e2b0c491401b81ce344a00bc60d210d004600888b5018a1f12008c01b00a6220c0ba80110f6a005c3d080c51029005e0438017084e09ac00f8177021d006e00d808d010e0bec180833d01a61ef444e856b1a3e0e6c69140d3826e183404680e9018a034a0bac137011a052431a8a8705561d9a09fc26b0e65044e3088112826f1f2406288b8803f021c30b82e90566007a046c08d0ec61e9404687c904fa1ef412782fb060204dc3da873306fe1d3a09bc08d0f8a1f2413e8147042e16aa087c4950311007e0438431003e07f417740f38122408a06cc5eb0b9d02d629d824a811b031405f87ea810f1b4c0798087016a098c04640b586020bfc0438597016a03cc09b81430da618243f585a9021e31942034087816a021c3f140b581e6021c06c830105fe165c07980b501821b4c07982c7026e182445980d313562ca43c040b586020bfc2cb86d3026e18240798011027e02d445980d310aa26ac04b88a0827f0304079408d811a1ed415a86e8826f03cc45a80c10fe903ce046859301e6043c45987eb07c622d2087c10f07be0fb43f8410f8fea0f9c46440f3811a164c36980f3021e1f1430484071fbe1282087c6d311661fac37f88b481e71ef408780f306f6021c307410f826e1bcc39686d30f8a18240468431083e10b421382fd0602043a09bc0870f6103ce04387b10de61cb404686d30862107c216842705fa0c0407987c50c12043e3df86531852043c2a7824f09520ad4530410f821e1ef2079c6ef0dce1bcc39686dd0dc202342c986d305e214ac1d680f3116a1d743fa88c90e962a0424f85d70b0a04dc2a583a708be10f401a867e826f22d4087c50f0da503ce046859301e61fc40468593019222ca079c0f3021e0e941d482fb06020f0478b410f8dde1b9c37986e10da614ac1d7810f079e16141e6849f075a1cb4046859d05e20bec18087590fd604dc78c8f1706760d8c45c8f1b1e3a117c23f41378eb21b4c304852b05e2111c7f886b50d82105c22f83110aa60d24033863681e71bbc37386f30dc21b4c29583af021e0f3c2c283cd093e18241d6872d05e2152c22f80f30eb204dc21e8174826f10c420f82fb0602147c78f40f38da614ac379872d0c121b841d6854b08be1bbc37383af021e0f3c2c283cd093e1b7417883a7006a10f418386b5082e03243a9408d81e6236c09b808d0da6142c2ff80f303560ff4218841f0a32021c17e82ff0602221c1c186410b2e23241f285af04b21ce43728373027e0d8c79f413781e6023404382ff060204dc1f28312826f04dc04686d30a1617fc07981ab07fa021c17f8301110e0e0c3208597119216042d9873f0e721cb437283cb09a2216412f8010826f023436980f303560ff42d1801b04fe0e0c438813711a509fe17e83010e45096679b83631e7103ce369808d04b20fac07986f30e5a22ec04382ff060209fc16588610b2e21b485b87de859714b412a83ca84ff0bf41808c29011a10c420f85190782202212cc8bb011a021c36982ff0602223c2cb88cf07be03cc379872d082609843e841ab811a1b4c0d5850b115d06ae04680870da60bfc18088af10fe22a42ff859707ee0fac07988a50de61bbc37886f70b021b8439686e70e4a16bc0d585d30a560dec1d7810f1f8d06ae2ff82cb0a5a152c38184d91155023645080b5117a0c0417f80871102165c459858107f21b4c2ff808d116a0f8407986ef0df61ac437e84d110aa1acc0084175882e302205ac2c7059a02d209fc2fb05fe0c047888f3b07323cf2079c6090805021e043858301e61b4c3fa87eb167e142c15384ae826f19042ff82d90e021cb41e5825b0f89021e043880101e7021c5818b3f01e61ef4079808d05521b4c2ff858301da0b2409b80d3027e215445083fd0b3d04fe369801104c62cdc45a40f385521b4c28585ff0b0616cc39f872d017e1b1c329854e810f164c043408d8da60bf4180827e810f1b4c17e8301011a03cc45c88d31196042c1ef88c1185221d4043813f0022216c26888aa827f096459b82a10ff1021e17e83010216230461488750a5a16241fb83df0592021a079c0f3116603243f840f3811a0b2436982fd06020fe42c480f302ea190445a82d90e06) (ReplayFast.packedGroup 6 0x149c383408d8d4603f414e80ab059a053401287bb21ae160c31c870300d2035203fc4b5028e1bdc32486d7215e02a405380251ffa019c2b0407d8dee270a021c7f30f0e20f407e80430572031c44a80ab011e078c26780fd053a01fa021c0c700fa010c064889e808705041fe81390156078c26782cd02b20554300888501da160c3af804300f62bdc2598219214240fc390852519aa0334118824d10dd01fe4b98207203101f603e883d058e050203ec07d019220da03ec0c70c02034c13b80ab099e03f414e82cd05660644046807d0efa1e143bc83fd012e03bc2c083e90d8a0b7c39484b70d5e1a9c35286d71f2a1bf47e389350396118c03f407d84ee01f4150407f89de054a03ec0ab011e180426780fd053a05344b9901912d612d403e807f0d5e1a9c32486d71f2a02f43758fab039a00fc7da867d0c4e0bd45fb87568213034c3c283e301fa0a7415982c70ef21e4c59b821f216d031e3fb88d101fa0a7408480c711c2063c44b8fe907da22da0c7c0fd0572210a063c0fd053a0fbc7f48843112e0acc063410981fa064442182b905662384063ccbd1111010e076813907fa02ac04782cd029a029c32e86430c8a3e5434d86cf0caa072c4e58ca3207204240c7804303da0fa406386230d9643921d4c18510090e9e6f782131b890dde0a383768737172427c80371f890e660a38f9a84f30284014827912310e461da8c710a7a07ea146c28d057d0e0e339811086ff1224206848686fb11bc23940118022279a1bdc01115e50dce008861c81e3004407840f7802203da1a4c011135d0c4e00889c0862300444e343058022407a180c0111f510bfe0088f7885fb00447db42fb80221d42175c0111f490b86008858a859700447af42af8022275a070c01101c100860088020854b004421a429383a206f406842838d2236aa13fc20f1cc1085609e821484f7133c1824263853a24fa12dc149150d077e21981de84af163c61141a78896069a0a2c14505c1017629a805c813300440e180ab0131091e1308830845f17fc41642158c062e8a0efc53f15f507263018b1082a7054c7dc41c7853e17320c8c0ab0322077c0f1889683231e2c055413ba00a3e5c0e640fd827606440ac815701fa3f8c0558155045e20a43eb883d01da04f412b825b1c5a09ec0e481c703d6209410a882f048e201212bc15902ae03f47f182a4842b0fdc05582cd02b2055430890050d5e1a9c08b82150df908be3b680ab03c6210a0c8c15902ae03f47f180ab059a064430a82ed05d204ec3b681350f4620a43eb883d011e03b41fb8805048e09ac4128965109106460ac815701fa3f8c055813b105e1db414981df1c7d04ee13f80fc81ab0a0406a828281fb03f409d884d055a096c1078262827703f40c8813b045e095a131c0ab02aa055c1318dae827704ec3ff8141817e1f3a09dc24f055a050412d8157037602ac0ac815502763d6c10882639b3e07146c8413b9b2e1aa4392813b0c0a12cc15782cb0b610506156825b0c0a093c0ab81bb0966098c13487dd028207ac39b87e10d52034c39287ef20fe0f843f94263815610cc210815502ae146c13187fa828305140a08760859705640ab857d0b060a5444240fd81fa1f94150c0bf0f65098e2868e7d1c6e0714724425b815605640aa81571c86395c0e28e2e845f125463e42158a4a26b207ec0fd08660564210821509c6146a07ec19104d61084219851b02b224fc0c8822f04d61084219851b01fa14343fd80bf0f9508be0c88247045e21ea12bc43302b21084368424782b205541328247048a178408d82ea845f1f3c0ca88e504b60fec46c419584d6138a0c8c805102e1da440d881f032220343e9858302ae0aa41f780ed18ce400c259874283231d54055814d01ae325c3e940d583221192055c0d5107a035413190bf0bd6055c0aa81d5024a02ac44a822f032a0d541b283d9118e056414d88850be21c7c4378257057223643f983e903d6397a117c0d502b2055c0aa826303aa049485f85eb053622142f8871f10de0474055889504ae034440b82b9214623641a688d4832b035441e80d502b2055c0aa826303aa049485f85eb053622142f8871f10de02ac44a825711a2229c15c8af711b21fcc259860103d642843508ca28157065406a88a7107a1e1c0a288d1099a1054055820780f60b2a0cac0d504c60a740ca888505f6225415087f281ab035417e8207045d0bf606a8769028e0bf44088ab10b5508be131822f10210bf606a8207840e201217dc263053a095a152c829054a1f5a12bc15502ae42fc0ea85e3208908be14e8195101a0a843e9420784c603540aa8157205242fc0ea880d0bc6047417f82ec822b08146e840d581aa055408a8635049e060419f8c7c822b08bc13180d5022a0b5c14e819505f504560a484b90dea18340ab81e5150e16ac127829d040e045441942078e3a27a40aa84cd1efe139c0299052822b06ec1b3811481ab08bc3068263217e17c438f80d510c60bf43d98263217e17c438f8863049e05541388495030a014c34b40d584c642fc2f8871f02ae05540ea811d0bc63e3c851824f01aa0c043b940d582ae055413181d5023a42fc2f190a305da05642f58125053617c438f822f086610842178429028e03543d787ab0f960d343e782b91a1903560ab815504c6075408e90bf0bc6)) (q (ReplayFast.packedGroup 6 0x1664152400181420002206c5430a7e0a921ecc0f101ef03dc1ec40ab8c26070c055855b01f60042203c20f1d4910165568f248803156c2b280ae87ff0cf40d543fb9be60e8470b43f981423542162c48312620b1428443e196120f7657881be879f16f42e180ae879b09c41e5c55f0ade02ba1e4c3a11dfd0b9e17382e9023a40d21e3c2251bbd0eee0a58096876b089c76b41f583ea0a92065c31101950ebe2df8132875b04cc15243ab887a13ca1d4c23b00a10bd610f8dee85070bd414143a788ae1ee21c1c383018a0e4606488e8870723dc05f890c8703086c10f8dc086fb10ac0fc437981e20f4a1a3c21b043e38721a2c0ff012d039605b80e485eb089c4e842eb805e312a16fc49b0cf10b2e09081fa858f36e41078e5c85433d948058cdc84f703e4010426f844e083c7654259842e36b2123c20f04363a82116c0f500410876012862a843301547c58926840f07fc1d341ed850a3d920f0c0bb0a0a30ba0e5c43b1d4d06b62c882b50b9d064629c83bf0af1063e193833d0775061e34f8cfa807b00f41be416f807a09620aac03d11cd054e01e8b0c829f00f4252410d807a043207dc03d01f5052601e8a42828300f460d406f807a01ba09dc03d09f904ce01e8a2a826300f424b412d807a2922093c03d08d5048601e84fe81e700f423a40d3807a05ba065c03d05d5031e01e8556817b00f416540af807a17f204bc03d02650256058814e8127109428f403d824e032c05e80c701a6303c0798571012a025c2a4803d065e2fca01ec39d012600f405783ff1e9a1aec38c865f0a2503ce7e6812681a7089c0908127017a100406980cb025a02540798fdb1e9a1afc3358cad178a0cf4093412d8196116a093c0cb19a6089c60040cb819600f450180ae824300f41ae80ae8197032c09080bd080208845d68c888197048406580bc82430484607822119150486112822717dd03ce1bc8ceb018d02f607980bd18fe089c5f540ef803206b205ec0f3017a312401e80af01de2fac2e489ef08ae253c63640cb9f76300205ec1e90bf6083c0798beb03d200f405780bd17c2032a079c24f01de00f40578a030436087c60740ef81de086c1108c6881df2e645f540d587c22882063c3ff080202f466e80c6812713ac2768bfb14022f9a01ec0f301de3eec01e80ef01aa024c0ae85f3025a092c0a98253125900f606a80f3012a00f40a0813b080231b421e83c10a920c2a079c1411932253c60040d581de03541ff813b0bca04840aa8f8f122203cc24a814881e703cc82680ee81e7055407780f3026204b409081270a2a061c12f89c8830f04ec5c94155867603bc2278569211a032a0a0c141069e0d840778ceb198232dc5388bd282a704ec4f8414d817e29ca0a4c13b07fe287456683e3159505067e680ef066e0cd4049815d027615ac0c38b5d133d04ee1cb80ef19d604ec1d08c94827703bc675832f043903be2f285ed07ba03cc07785ca81e704ec07989ce82770ffc081813b07be0f94542413b87fe040c53f83eb14f503be07783a307420d7c6534109848e29da077c0f301de273a079c3ff01e632a453940f387fe3382077c4c7163e131c1ff88f907c62c7206ac5671f99034e2b883c0818f33241138bfa817b09bc32640a995c614345704097887610fc607408d801a3e3203fc8210e1501f61c880dd076d01ae7c1859680d3051c053404381fa0a7405582cd018e133c02183f70c1a01ac04681e3011e051c03e806912e64064802813b0d5e1a9c35686491f2a1c743758fab04f6009401f849d0872118425e870f0e2a1c4433b866d08da18fc3108c211872016486b848501da08b432c407d828e023c0f1860d07ee133c36c86cf0d12192c38d8fab039a02a4053907d09ce00fc012849d087212f438787150cee19b4236863f184230e402c90d701da1742034c0c700d6023404b8043028e02ac0f184cf1ffa2fdc03e8bc1015601fc1a2834705ee023c0f1814d017a3fdc1cc8c1317661bbc01280410872117c37384bd1efa1c3c2c2806907020f3a05ec0ab00fe051c0f183e3078e0f2405e904713d21bd425c40bd85ee051c055808f03c618341fb84cf01fa0a741668321097203cc21c86ef004a01047ca869b0dfa1eec06a81cc80ff0d1c0a3808f03c618342678fab16561a1c7ca86f70c921c6c3e080a920fa139c0128439204d01f604680c700d6025c7fe80430156078c30684cf00fa1a1c3908fab20fa139c21c807e812f03f44568891057220ca046c06b01fa1e4c046877905721db2046c06b0efa010c05580c7099e03f414e81e11fd240140a4860b0d5e1a9c35686d71f2a1c7481c81cb04f610e43b283e300ff43943608f5880d7010c03587650eda042465e877680d7010c0a380c7015601ac0f184cf178101ae03584b301560fbc609807b011e078c1cc8053099e3dec23d815515ee0ea2035c0ab03c6133c047860d0fd201fc80680ab03c6023c267814700fe1a1c0e68fab096a12dc30683f702aa11ec03586d90c9602a40538053007e02340c2875480d702ac0f1808f099e01fc34381cd1f5612d425b860d07ee0b340a68ffd17ee0bdc0358045012e02348238c130c860f842d086fd205e14c42978382812f02ac3438fab1ffa01ac17b81e3011e133c0e68461096a12dc30683f7059a05341cc83e10b42439481787030d92) (q (ReplayFast.packedGroup 6 0xb1c58d82368093011c03f86170106106c16785290595011e199807f008e23ec01180390a9619c2023c02306aa0d9c1b28251066601fc041814b004600e4031804d0092016c0238529011a01ec100809704da14ec12682a1039206ec1478bd901fe15841e941c9850e368c02e82be82272af40898acc81073f54011407f866601fc13980230072014c031804b008e020c12881c9048a0b9c0ed4245836207540ed41c9867a19c2041c5b3010504461058e548107128403f8273078901fe03f8327004600e4029808d0a52018c02581110392091419e836506ce31c404185ab0a3a1c4c5ec4083804600e40418598848b0c142f082e884530c0c1e041c980fe0444011803900c6011c0258529011a0c9c12882d300a606c415c82b3036e0754298859703920b9419e8c7102822c6c29741c984fa41cc182414183fa10dc0a0411184ea072203fc25105a6008c01c8043011a14a403182af0096044403f8245060a17842f882e90566050203fc07f067a39d41108db880ff094408880230072018c0238043011a0abc29481b1068a0f0c19e83551c8236e4746807f1d0507764a781dc8223008c01c8063009601341148275094239bc7348e2b1cd610f44f286b50cda0442128c489004502de05b84ec83b714d429841c9804600e4031804b0092156412540238666008a08ec427074613ca074c53b0ae5024604889a081a7265c128899a812302444bb40238b420cfc19e802301d23ebc47d85b30672185c7c780d3023a076c2cc40e980460cf419f85290b4216cc16780e90a3a1654399861514c20344099884107c103a62d98c850e660d1c4d48ee48123266465e89a6804712f42e58617067a0cfc19c82d7059e16bc1278529011a168402982cb0ab62d340118aef01222c6c2e140918c2e08dc26d84e1098e0b3c0a784530966141c0218af51786109427b835306c602f41e9902903921344074899d134e23ac4bb898901222662011c55b06922a340688023038610040998fc109922bbc58d8b210a062baa264c453029e16e426442cb83560b2c13745cb8b4216ce56d80c5003d16be25e833d067e16841938c710a72299c02d826d1f06046c30b82ed0ae613e47df83e196360f820e4cad915aa072450f44bd849e0cf402185a1064e014c13a8273059e31c42d7851d0c2a16c42d984bc8b63131c23185b90b61170e29785b3857207022d8c0d1015d16be19e832704e631c402985ab8b1616aa109ce0f0426372a2d5c275049e06fc5688acd21262b222d4c4dd1e4916968058f6484af016c533812309f2095c57a45a38442167a2d0c33d066619c21a2c2cf05c60acc1a2459f841e395a2cdcdaf179639ca2ccc237161602fc48181e31429165e1308b0b134516562e38a608afb131c0de81c1056e40c2295c57d0a55164e10d82051b550e064a7850a83470e040d1458b895e09ba2c4c1f3049916162b281328b0303145ae4225844a370212bc257071d12a62548dbc8943128412e82611581106e30b853b083512ae25684ab080115f61d283a11ea1159e30985ce81370b4c04d45598be2152a29ac5350ab10d260688349151915862f485df0ae5156655a8adf212a268a041c529011a018c1a485f10105155e1c98f4485470a8c55e863515990a8e55c8abd05462b4a2aac3631215154e74b8e83073e3a522a5c08d0a520d2448d40e981d21a5c51a4541883a132229acb0b1556425448e81e3154514c65578ae48a5f2b5c5738adf166a268a295cf3107463ca2294c00f1fa1149e110820f1d59148e6e3820b1bc109fe13f8dbc8a37382c1078ec08a0710fc51c44bd953e264c54d9093152d106e1338bde86e7106c1b942ff80860bfa17dc04305f5121628184bc85df181c24241ad8c2a06b20b0c06100be010c01040f382ba03ca048c09105dd05460a8816085ef0bdc33044a3854e2732098c4a30261068e6d682271ce103d607a81a28a333c841d18f268a27083c718450b9b62083c72c45059b5a083c72a44ff9d16089c6d844fd837a10240d744f3872e0e8478f44ef96ea0ac452f43058aaa0c1224bca0913ba125c50541a381fa068c14c44ed8172025a275c26b057d1396526834d14ad13464d08acd0182288a0facc3f1bce083c7554013962e004c4db41a3834607d414b41c7838e2afa1c4c4d11a5d007600e8388884f3d1c21386de89b329744a444d19e0a37a43958ef488433b644a78dd6870f108405742ab85560e1c58a4215855208520ecc1d903ed12f614481f8855b04cc82642ab855a0aac51b439d874a0e747754465a16a0e3423240f3813e03ca25cd0a7143912d60918079055d12be1c687b68953089c74d44a587da0fac51443df87be29fa250c99b04be269224fcdaf044e39f224bc34d13a5122601c8f8d0df1121e63983891229121630485ff174911fe06280c912f5111e223844b0cae38a2207c29b0b2a103a23ac1330a3511ce3db81be88df09544be446d862215ca235c14f099111962cd88028323185c0c84463898612fc206445b84d6062a21dcb0915e227da21ac051030910ce132818a886302fc51e442fa1ea07ea04dc40d015d00262118009013510b65fe8dde880f101c6ee4429827a04e4492407d9f0601f2213c3a51e8d108631885410549107e1078eb884df09bc6728e1c8827050c2d24377828e0ddc2ed8c78881f) (ReplayFast.packedGroup 6 0x131c28e80fd02da26a4449892881fb131c1b1801d01f9084e25284b881fb1474139805b06a6307424883c10646013e61485a50451007601084c1098a131c28e8213003a099407e82cf0372061402d83231f0611c40b590290522013c3e1838682d73e8c48a81f6803b008410984c1098a03f41a0831706320dec29e801d02d5026604c81d482d706e40c2803b02d607441804213878208461a08fef030906d62fb88fe834f131c2598ae915c22aec10a8a2682db2ba457083ef144d05ae132843482cf34240508d5c829325bc4a6834d12a904ee47888ff11e60d3448040ff8c12153a078c20f1a1d03964fb88f703ca06a206fcba7170607944ba40cb92a60e5c4ac409582ae05a40e880ca80430084072809501e2178c2fc85eb0be2088c1df856b0a92129c0c6824f08d2037c48d835306c610dc31684db07160e5407f40f184ea039401080df88e2061204ac02101ca07440c284d50336131c25381b302ae093c262836306f603c42a480df0646025206fc18509aa17c40d584fb01be09b2078c0e50042074413d4051830a09a402840e581ca03c409d83630042246c0c6824f01fe09d42b5890a827703c419183630042066c07284c70366093c26c813b0a92025209dc51d135212ea04ac2a309b2134404a838881e30394078816a81ff2aa455e8acf1976248a078c02103360b5407284c703660d8c26c84ed096a14742c28bc281cb00840c2815d013e131c0d980e501e203fc2b583cb04d204ec148805a827743dc02d40ff8646055c30c815d013e09c41e0823f02da05241bd40f181ca00840c2815d013e131c0d981570966066c0b48165098a0d8c1bd82710ad615bc1e58155027603c4108842701fd03960108185094e06d40ab83410af611dc072826900a20674262831b06f60c4401d848681ff0a7c07c813681cb06141a084c70a3a19441d4826e8083082c2d18daa80430d9c02080210ad60f7a020c0210372010417d818501ca03fc14e84b3049e131c17940ff80420c8c0dc804105f60614072816506c6047429581e104e2152416240e582ba027c0218551038605940b4816706460dec1a984e901fe26ec2428851077e0f2c07281d3077503fe241830d01fe24c422f81a70c520bdc10942fb837200ec020829d0042093c00f891b064613141b1811d0a560c140f082fb1f050c1624189310a12117c4c28305129e143c0508d5885e72514477863508261382020c021076a06142aa8ce308921404191828309fe07841798bcb061236dc6cd8cf1008236ca1dac55507d90e561ca83b5084e1cac4a78e7e8a0737044a78e8a87db093c08940958c6a0fb41f58a688083010404a45019a962f2c6b244f384ea13be0b2818489c30f5c4af42fb8faa0bea143c57b02ed05ae48d867081f312f40b580f9049b2dc45cb81e512c503e640380f882d72e144b08b6f05e22e4207cc9db03522cc44f94021898e010c0b584c509820c440dc803b057e0a1c7df8fad202e03e4010824d0af60612126c26d0af60932143c1b9098e0afc0b5803b008606ac143818504d2138414dc16902ce0dec80b8300850f05ac0d585610372131c15f826d053608ec14381d7123613ba14dc1b9057e0a6c09285d512360a0a0b5c16b04f7061413a416b837200ec263804304ea131415f827110a205ac0b6837b081e405c13d424d82460a1c12644ef857e13b44328fad1f7d13b65698acd159e248c55e8a5914391386028834089b736ec4a78e8485f70bec0ea81290b120262111c2230681072e35b86210395071e47e8a5d038d0fa61f783e9173e2de45c682f112d10f1650883ef131d025604a86b485df0bbc301860d174d038607080ae8447053c23480ae8423088c4a7821081b3178c06c40eb9f9e385a06fc0eb049a037c29943b9878a0ee226bcabd158a248c5028ace81c303cc26b407980f2038225ac4b51dfd08466f08ea904223bca266ca7514be24341788a6a855f0abc12644c98b1e140225ecb75173a2e2c1788966897737bc4a78ef2884f12ec21384bc872b26fc1ca439f873e2cea25eca411bf50e5678d83951e6112ee7118a3b1be90ed64848d35072a34f214fc96d16ea0a7c5b5439f89760e7c1da44bb8aae3c9a25cc4b9159912d6781839f1dd912b654283e514f5124670e894f1e4d088e10482230913253c75d4427873e0e4c70a43e18d2631647b243df898e14721edcf8300b508361ed820d161d0f6e76582091c390f162f485f10bea0e1a1dac3951e2d00f601e82a486070c0c25d410d951e2a8454d84a3152903be256829101de04321d8c0f107b5003e0078490813b005404e80b6874702fc48143499a6e02846bc4345924a240c4958215123d0c164908635124901d6490892500ea24aa181cf75060d0ba609484b4827b051c09e88e881ab0fbc06a42e7811600ea165ce0102b5006e00d8e6c8533222c50d42979266222a14ac4cd170d098e8508f9117ed0946064899e848b118c1e7422d861e0ec2069c57501a5081e1af8d28817302e414c4201876a37520d2c295052e069411641db82060fac1ef4087810e13ba0e4c20f1d5103fe589820f044e391a046c42b0a81020e1078d6e80ff21e436a40639bea3cb41088eb480b7098c103404d8a4e37aa024c60d0c022e6a023c2271de5008e19f833d0046011c03f83670106106c2948049169a)))) (q (q (ReplayFast.packedGroup 6 0xefc276819312160474150806280eb052404340558a3a021c0db805500ea0d7c0e940758942021c15f80cf065e0d4c1b181ab20160a5c03a80a907c6035456e4055810e0acc048829d034e098402a40f5925608a44924087898e021a069c0d31ce903ae079817681a7082c72e408786be034c07a8495019e138c021808705aa0804117818b0306017c030837b09f213dc27d81a506ce06e40e8816f06c6080c075829e81eb1474100408781a6033c10084530966010c0d78357074e0aec28e8bc30c3e0db41b484e3092a13dc27d83790372062c07a81611806071c04382aa835f034c0678201096614745e1861f09c6125427d81af0316060c030828703be300c0e38087012d06be069812b819e04aa088c53b03ed034e1b380cf040214740698bc309ee13ec39d84e309660d8c10940f5803203d40d740d3819e080428e8bc309c613ec0e5891b01a60444733422f891a05a40c142138046084c117415183060cfc0c040e781ce0542155c0e7038e048473b42a386923a0a14cc2991d2908be1a284d9045d0a666a180a11b0908be73b8d2f014235d2109c21309a101e603c83b68407108475582031bcd03ae075894f045d0a5e6ec894f1db502f60a784530c3e02f214ac2b5156d0a46021837283b700ac1d541219752076c256411f852a0b6a035c05b09660234155806b023e0482144c1bf16462c7c49d8af8820f041c4de42238172040210cc9ed170e08645c4420d96da2dcc4458b70834f12cc10681a7205214c20a8ca2305322892091ca9d13262a6c14b8a9280f3048c094807882130d8c14440b986c602e40ba827306460d4c111410796722c0449d8b328173041c1b4831f06ae02e406c815100b6013c13882cf0c2a06b40aa40b9820e0f041008455011a169c4a88c7b02120544132805b03f602e40fc41098c32054413882d32025041e08382cf02ea09941b1810901b218540d6828d82aa016a084c201020e05d41b18265096604240a1c3db023904260df8109164a2c8c0188b1e820f0d8c0ba8271049e08040a1835b00b6013c428832b020d050e14489370192050a144c0e7028508061af82008447016c027c04f078108364d28ac715ca0a5c5704201803a05d20fbc2e90491050e5168a311466096c48240ef81de02ba09ec143027907ce07281f1963e2be42bf8b228397109429f86c28357377c4a78edc82eb05d410d821705e905d61008221078d054619a8337031504ce6c08d891aa61cac676412f88a2251a095c33d0676062a05bc0b703ed0406080822119dd04866f482271e0d04060808de6823f13341f484bc80eb01d45118a2504b6286207cc8510505033e1af801c810f154406788ef0826251200ec01d010e02b60bf8022812f167c6d74087803a008c2638087193e025a043c01d0046007407c80ad010d03e600e8023010e00741118179012e0184135826505460cf400c85f1008617642c58120812f03e40438097098e10dc5e140f9803a008c00e8087012e02b619e81ab014619c204bc4c5010e007402182fd0386088c263802302f20a8c056836301f213e428e85490ad60d9c1a9811f1b2637cc70c80eb08c2025a08fc94f1e2e3c2c6bc8e391e1e0be42338045005e019c0a840f981f200741ff808681f3021c00e802302f20a8c262804305fa0cf413881f304dd021e00e833d003a021c0114097887a0c2a043c223010e0f7c2ad8565003a0d8c02184c702f209ac23c837b02660b5408f812f05a204ac0af8291012e071c1e44087803a131c0118087059e09ac13280f903e20acc0aa826e81f303e4090c2c5037d03e63db90511f060832043c01d0046018402f8179044613141a983630982010c26384b302421524134817508da0f6404381b303ae0a32043c05b1f061edc04381cb1cea405407c4121803a008c0bc8223098a130402184c704e21864169840d08f20dec090826e847b08f414480ae858b02fc08442a380c205840cec19d01310a465e1855102662f8c5e5815e851b0a340e5c551089213fc25485031796072c7f8428d8f6e08ce7c1826e845f37cc75982091dd9072e0e58d8e84470c9c00e4097857e0b4404b4215841e3ada0f8c2e50c31064e48384b8812f025c14680ae82e300bc0c9867d0cee18fc366866321ae43c437680a11a7e34e46a2817107ce4392067c3d7019d00761b3801c80c7018c523894f014233f2035c06b03f1076608d83bc83a709ec07e401d803a0cec13d8382836b06d41e040df8a22143c06f41b5868609c20b6c40d03e21a347e2413ba1ee05540e981d8804334f40508d7e803b008409d801d05720526159822280ab12cc26882ef00aa06d40a3840b0de21c940b68ae90b6a2aea02ac09100aa1bcc378872d0e4a08bc05f8a28827700740c2802104d6099415982b9053a093c0ae84b3042a04ec0a48497052202fc2724215836a085450480bf15050856177814708161bcc34a82a3046602fc10a89e08467263c5288a5b03d608ca151ca11017e2a2a148c0bf150905264fd86f30de21a543968725045e052405f89e3217627620a4c9911276294a09dc13b029224ec355427b8ce20d244a783f919f500761b3801c8453240c0188928803b008400e826b098e0d8c1119029045216640734229943a03144bb4223812202fc50b8a1d1452128c51140fd874623aa00ec01d06c6) (q (ReplayFast.packedGroup 6 0x512069c58d0961033e7ff8faa817b01540e040478442011a05cc445059502de0ae809f0b76412c07040a98306008a017c02f21c23d8204dcf83216a41e2049c49d033100261af8008808f011c6f0408d88321074217404f9282013a03ec4450e2d01d622b856509560eb2035ce851e5213747954061898e15f41b8403d893a00f202fc4471f39017620c8092809f2c1c531404d8b523c8a024c28f016d00f6220863a807707246f040378a4e29540264031803a06f2010c40906fa13f2004c04300aa00240108179006200f401b803b0a720c9c0c780dd06a6095a01dc45312ba423428f85c70b7e00ea01bc021007a00c4193803704dd00f619e8020806f31c403e403180aa00240108031006e0cf4309803d0b7209ac2ad80870ce100f6010833d001200dc135805506c600f41cf838d04dd00f649b890e806f008419e803100aa001401b84530a3e0ebc0688670806f0024010833d00aa00dc487858b126d00de13280748063008419e800900c2017c0bf805500860234018826904d60d4c1b18bc30ac203dc1c5839f126e00da018c055011a008419e9085096609bc2578030807710ac27c89f90772046c4fe40378966093c035829d0076137a010c055006e114c0108049007a147c27c842b0b8a16fc2e380090086013c16982650b623da402e8e831cea3a54747816d0726256a01ec5b90b7e114c004805500861254135855b0a2a0d040438c3d0079013e0248021006e015413884530a3e42342e382cf075e03440694049804200dc2df85c708a60c8c2b5851f09ea13e4024804e810f03441ba82d5015d013e0da83c104e208fc1de404985da07641e040378012008401b8495009e0d045dd85390a6e01240c2404f804200dc004826b04d20154127855f06c6013c1df849500aa12cc485818502ba027c043829d079e137c26582db16e2193c0d440878c2603642b3859109920554043404f84d609a449b804f0b7a050a043c74f12b604da027c0d106ea0b541e540498af60c6a01dc04916e2255c0a3820c806f0d8c127804f007600da027c04f00120d8c02a8265051201e61fd894f0a3101d62c58288809f0cec004818507820c8c0108363009e03e413281ad02d60a0a027c33b001206140ae809f0782088c010836300aa034401d83cf04ca0ecc08e804e80bb05ec659403b80aa0dd416a80d10042010c111824504e1008602a808d1786015401082c30075012631a811e8077008401d8009092a06140ae809f0092093c03a4049801209a402a8363011a24dc068804904660e7a024c3bf0796050c15e828b00b900ee01d802106c6093c01bc90b006d00ee02a8021126e037c02a8375001209c4277833b092100de2598223053a026a010c00904d6088c1728265059e01541b1835306ce108c04684b3008600ec04380490042124c1928c7b00f20b047c18037081d012602a800904ca09ac1b3836309660cec010c18502ba00844858030804307cc0838049023a14440108f8307420f52043c423011a0f042a3808708d5026e04d8c1913022dc204dc4df041a18d410c82f112c5021e226821080bb04747c1838b00b6119415e4049925e24f402488ec809f07c44d840498afe24e2004c023009e00242b8824f08f615a402480551fce0d8c2a984d68093013c02180090ae215742b680490626122c2268055059e04c415284e90ada157416780af01a216742b485710a920d9c1b1890b19c63a0c3938e968093113402a800508d500260118055009e0024024856b00ba16e42e3855b0aca114c0218341007a0b3c16a86250e0a30cc618820917c500f60a7803c809301540468bc30013013c004861300920174074826d06c606b40fc826e8093013c0048055049e157c0248fe706c6021a024c61304ce43b41b181ad0092242c5ae81be809303441e7828c8013015425983630012026c7f380230aa60d0418780488137013c004856100aa0d8c1a9808d04ce185c2b985250a7218b41c5839f037e008c5678341159a2b2455989330459002602a8363009e093c0048fe7010f242c08940098966048c133856f0abe43b454680d100120f2c077805b05160432024cacf158a248c024826280eb01541b3810880632c8c5178b1f00622c92027c04f04e9018e2a180fa809f0154031804f0b8e2572027c05500c6013c13982e5059e010c03a85bd08c602bc0688865152901d6027805506c612cc1b3835300460b0480580f503260a62031c05504460d9c1b182cf0966010c139895d0c2a0bb42d8813501cd013e1b3827500c60c8c30a807506c6171c2de8353098612fc02a804304e6026c068804f050501d630a82cf0966010c17680b9026a171413985b101cd018e1b1835300c60154160900b053a12cc5098a9b15422a64214868080c70154046908501710156263835f00aa021c03a8495003a062c0308043098a130418881830366018c47d85790c2e02a414d82be815301d402a8495008600740318353010e062c0308183036e06cc2bb8fbf0c3e13ec088828680eb018c067835f07be0d1c21040638256015601180550662018c04381b703a5018e19d80558046131c04381b706be03f413d8087036e033c02a835f06a60d8c02184c509820c4403a82bf201603f403182d104ee15240d983230ac62bd427680bd03263f0c0e184db02ce05c409940638aee) (ReplayFast.packedGroup 6 0x40e24a826b032103e602a8cc681e70b8430a8f8881bf38a406f821b1dcd037e199833d015a3d4c79984050c51001e2c080068133042410f8098803b160400e40db88fe044a06bc00b17690016092800480eb055c03a400582320012065ca2701922b42063c0d71fed030606f8374816f160c0f582a7050102d61b7821b040a3712057c4fb00161482055c7330a39015e06b89c28057375c51f802b06663492015c02b1dc20cc4210402b9cda02ac7718057063a00ac76c405781563b8c23d80531dbe0d0402b8d72815712cc210835f1dc502961c18c1503ca10ea01ac03500662a42016c1c11909009e016802719d1028e09180d8813b051c09c898a81330004102810880930a4c05140398b0209444bb401f9e1e1cbc72640199a9e083c6b44011874a3872007c6930735002e663800f056e172458285c7001603540de400f865e170427d800f03f216ec22b8011025a147a008c33109f6003c0fc84570b82056417e80190a3e0ce40a5400f856e331a005c00b0a2e0d8400882b7001e13ec0fd82b5050a01ec2e485c10b760a7400f823b048602dc82f80870092032c1c783552015007e28b844f056e003c27d81fb056a0a1403d85c90b820a7400f809d03ae040c2a2837503063f040658048803f113c00785f11aae02640ea8039025206141e8400b86c213ec00882b7001e07ec00582b51b4617242e085bb053a147c29d808706aa13ec0ac81fb0a3e04b417e900b0d26032c00f8241018d007e03d801f004603a40a8401f86520122008c0a509f607f41b0800f057207e406d80150b922c147b2807b0b8216ec14e80ab002202bc05a8917003d004627d81fd001e0d841aa80a5057207e42e48b051eca01ec2dd829d02b203040088127003f012400f80ca815713ec0fe800f06aa029415c81f901b600546d185bb018e03040558274803f007c4bc80c901f102be0798172814b13ec0fe800f057206c40fc80db0b923d946d1829d0b3a02bc0528165002a031a052c35506c201ec0c18185049e014c19e8105070630540528498820b3f0c082894f0066392c08640af89f607f41aa800f057207e406d80151b4617042dd8159089e02bc15280c1018f052c06340eb96c2270a025c1830316012c0754123a1b2010208bc123022d04ce09185dc8263048c3a2409d8b8216ec04e412b87423882054c033006a36c204bc0a901fd01060208096824f1534614412387fa0fdc53683fd07ee03245c341219a3e047e4a78cf48237091c575411388622712088c14d13e90436222900f02b5042e06885d506e904262168227041e0002050c0a10e8d041e11d848480932b145678abd082a248a002c005009101d600280748207001411e40ff800a0ab207ec00508e903ee00283cc81df001420040c7800a054a037c00500dd02be002812681530014063409d800a02ba040c1211996040c5c78b94803300140a08019013900360068080813f066c0dd408180320672039c1e3011e01a2022c0ef122500760df8007819225da002c109000e027c0ae801d030a0cdc002401d821a03f2003c081000e0072017c52d01fd007605480fb05aa0b440229031013e11840af843d05a60b3c00e84dd04e21524240870d0e1219ac7b98bd7020d0076022809f02ba0b442fc802f003a01ca017c0fb05aa0b44022903102be10f45ed8c0b197e00bc0648bca808b011412780a8808b01140888c24808b027c0e2811102162f345f48327032e011463741118bde179c2fa82cf0062021a054c0fb08f6027c0ae80a90215043616a82cf1235042e07d847b013e057416a82cf0312246a07dc0fb021303f416a82cf1236027c0ae82d302a2125486941079ee22fe207ec0fd0c4a31141138be281fb30c41078be2810302045f140fb82be253c60340f9942e288450f810b144503de1ce8efc81eb133c0e640ef954a3da40fd40e984d2008a073c2b50e25004e0e8801281c30314162409585aa0252028c0510315018e87c813a80830a7402040118c26018c008894281bf13cc13840d3844e3cc2060c4d301a500ae01580de8103253c0af400786c2057c03d8bbe8007161c0f7905c800339946e980811d762f2c0008ed306c6000a000cdd301023aec5e5800106a2000e1d08ecc8003374c0408ebb17ae199c7b986630d822f2c0038ed11d863cd400083651d9a16b41f883e51d62439472381b1165900066e980011c662f5c3338f7308963b0c7b886690c7e198c3368d71000609e40f18d1d18be0cb475f40819ba60d841af834f06ba35c47698ec31d9a01f648c84450936019c017866300fa1b0484740079ba6001c75d835f06c20d3c7698d711d86137416f4007929e374a000cdd31cca0004768800709ba3b4c1af8488800f374c0008ed1087e0204003835f1da5001e060834f1d86126c6e98679000d03066e980011da210fc040ccf31d75001e1b08d70800339940038d710102000468e40039ae2000c6e9408182fa008a003cdd306c21222000cdd300021222001c2eb1d85000600180071da602846e980010c6618f417583571d85000e0038ed30142000c1af8eba8007374c2258bcb0182000a003c0a11ba600a422289190cd218fc04080070e99037e26e843903b61044181408580ca3d5c31e8f73184202141548bb081bb127486d40d9893e088411240d580ee0dc2052c1e5014a))) (q (ReplayFast.packedGroup 6 0x23d400b82211a0219943108f0109ba08dc82d81791c6900ee4a78017044239ca019c01704420ccc023833d20a22f2a00bc333002e0cf407c8089007609bc006894f042a015c386866b00661bb202bc8f5083e085426e823720b605e4289403b8702005e4a78017011200ec005851d0072015c00b8089007613ec037806d02c202ec19e80e9154a10ec242800d09f6002c07c836506aa01f4035403b81f210ec056803a80d3006c7fa4057802e022402b800b01f2147407480bf0aca156c86c84850812021a02bc33d01f202b402b8cc6802f253c19e80f9010a1114054815b0cd21af400b8089001a3a1c00586650c420c9c73f90830cdd015e2048f650f6e10ec5e5803b81a6137411380de802f02a427f88650611003e110803a800740a406d400181b6003c04780010b3208dc4d0879d0f3e133c09e8073000e032c04589c3002e01a402b8bc1087211f400186ee80e7000403982b3012101ce00080db046e003c4d0879f0f3a06fc25280c70121000606d80c307ba000405e80db01860f7407c800f03c6021416b829d056601cc03d80c91322260c4bf84b70b0602741f581a8813b078c267808f18263dec08789ff0226333203dc073001e078c267808f059a282c4c589dd0c02160c076807b01ea057404e86a30d3a044409880cd0a4a08c44e982650495027605b90b113a607a4132827c80f703b42c186870d061a14088869d0266033405b90b10a4a274c0f48265049101ce04e800e8003003c03982b3013a01ec00781e3011e0b5c053864306ca0d847ca84db01ea05740a8826504d6125c00083c480e701ec00781e301f206540dd818d1f561a1c3248073141628244c5850d0562147473e40c9819206a2061c2d7000e030c5038a0d000300040d440c381f20ae40dd818d01b6003c7d586870c92078c2218135011e029c03d880e80ff016c7c1802e80371254011849502420cec00d84950242068c003833b091e0cc403f89ef0a4206a427c811a80ff125409081a3000e0cec247833105ae27bc290850509f2046c07f4059841e345a02bc0cf138500be03f822101ed003e1c888f68003000406486090a1e23a409e898d130e045c4e18c1508ba1bdc127846f007208d4081897a80030324287800111d226344e186f30dde1cb4367810b12fa30a41878bf71305000600080c90a1e23a44c689c3022e1bcc60a872d021625f40078f651eda099400e400f81f2039c14a83f3001d0006064802f0722030c37d86b100023d944c8898d0f2e1e643598c15165a0acc814805712f50006287839101861bcc396810b023e1bec35881470a921474304800100b23db4102837705ba27ac13289a6805f18242878127023e095401787310dee030c48083eb0805030e0a389c30186283a08fc0c912f9045e12f825a82170954017410383c6133c343872109e2139c0ae847b030503160d1833d01f2022422c843a8113086c01f407180e22d6c5278b65197a2d8a038c253131a283c5038cbd13bd01b6038808900da042a001cf950d36000c07a40af801608aa049c1c1198d02166df8085129e3a22042cdbf044e3a741108e7b015e0b62037c26505c6318c0fc806f018901f6316808080cb0d6408b40598a1e082c0004025804a00fe19e802a804b047c68f820719ea047c68f802506c2339a012c11f1a3e040c690807d06ba349a001c03f093a019401280590fce18bc3198677082e0214001809281d7062c01c40bf84d6008a003c0bf024a331c09f8006817f02fc092404381f2010a034c0eb00d1045e08b83f4824b018460a8383087602942db821704b5048e6e0894f1d160cbc74b411980d6253c08c4121803a029208cce2109ba387a05cccad206e02e2079c1cf05fd010e02180f2822f010c1d8411580860b82088c2c902210436203821b0219009e08a8d2b004e0d7c69940279a22045c01684dd08720454695811919d20d741a78d2d1ee21c5431f8fdd004e438a033c06709361ad435c86c11ee60d2c79a83c30cbd046608c83611a55046667b8117005a34441b38d3317ae199c7b98355129634b208bc3311a5604564a78cf68227058c815404f809e2442016cdeb022a39e41a78ef902260ccc698802d1daa002478482791bd5044e0898d76805b00b408b8b2e805b0464016811386c2044c7774119822e0d9c6f5835f1dde112c6988d771ec219a431f83531df2019c10e8e78822f37ac1998115929e3bba089c94f1bd502be22b80ae816b02d410b82210416370a010c021037a068418a411181da045a008c0111be501860308110817310e433a80b881671044059410f811e078c1cc410d822a377207fc99f04ba2af2068c0090381031615986f8812f086c015408b932a0c844754061818a26d2006c33b001a15a4227908d03e900362b4851d0ad20cec2e0800d089e035c07f80d1058d00362b4800d05721472006c569089e035c138827502f60034044808b00860abc2f085e90be2025a006c56904ea05ec0568271089e035c33d800915ee15a4227851d066201841738291001a10341574109841e3452081c34f024102fe1c1843b0206042405f8a6f143a270c3778f950de61a5430682d7035209ac0868a4b04a61a5c11c805302ba043a086c2350836044c0ae84cf03c613c2084c2d7029a06a2081c0bf0206287205fc2d7017e06a2082c0bf14f1) (q (ReplayFast.packedGroup 6 0xacc7b2833b009a11ca002c001067e015400281bb0002000c19d8175089e00e40c0800700be009a003c0b5009a13ec0294005800a0004001801b0676013456d80470302018c01540058002000c00d80050926001c06b85930041001e00181a2800b0004001801b09420082001c001000615c424a81210059000e000833b00060004198800d002206fc00e826501c1000e000833b00020034052890e800300040038005067a000c01180090c2e0ce47d7804a8013000400280070e661474062400380020014062803f000e015400187330046011486c8059021a01c426e8205007500160758001800a001c01c826504d6038400040058012001c001805500720994135800b000a4364007833d03e9003e00380030072099400290d900aa0024135800b017a017428e800f009e23d401b82d7006a0c1c35f868f03ce0d9426e80e100ae0392007c36b08ae04543234005800e0154004803904d6002c05e81bb04ca000c02d8051000a07e4212841d0086019421d809b01020d8408c400b8572147421d8029002e13740054009800e000c004826504d6028c15c851d0052048a004c01d000f00240248007001204840c5833d00aa0094030801300822752004c00700d600e2003c0a500660024003856b0059001e0178055010a048c06c8283001e0d940d88007007a007a007c02f1ed61ad436d83a500aa0214018801903da003c05883850786035403b8067002901662c9802480670cbc01680550065014e0238058801301a40048053049e1284035c5a1031501a6004824f00c2018e2508013113101860c180388067010421d402995fe143457e850f0209009601f8021005200cc0c580248003070c0004007800e3fca02fc00704b1016607980da8023001c008404b8386012a02bc0070255014e0e1812e80a30f8406d404f800e148a026c007030d01260e180e2808f070c4774045846a036a020c00708b100ee0038dce8067001c6ed402f800e36c2016c0071b7100a60038ddc804f001c6d74021800e36b200fc0071b3500660038d4a802f001c7144015800e36d2009c16501b5003e0038db68017001c713400980c20e0c21d825b1829001e01c801700260024003800f0016001c4a78214801f00340ee400986c2002400583310032001c13f8015001d00660038d02802b0cc4010800704f20d3c28d400f800e020a005c00b001200a2005c019065e002c172802d06c2002c22b847b002e116c0c28009001e331c024880f01f9003e00382c68017002400a801f000e005c02081ff001e002c01a820f17ae00bc33284dd0c42009a00fc361003d00a61078029005f001c1108eae8053002c65686650c42001c020802903fe1374013c37f154e02e200fc01f002b005400cc009004e005c01a86ed0cca188433486bd000e1cd4285802f083d005600a8019041e002482c847b000e2c6c0038e5c802b0d8400c802d002e11ec0c28009037a0054277816903a201d41384015803200b4004820f002a005c67186ed0cca188423d8007006619ec2a480510e560dfc72d84dd1d7900ce00b8ce30dda19a431f80071cba35ac0508ec4805f13740598f66805b001c1374019802e11ec197802d0ad600bc060832f003100be00b80350dda19a435e80070a161cd40784019805a2f8400b80350dda199c7b986690d7a002400c81b1041e005c01a843f000e00cc39a802e8067001c285841f01ba391200cc20f0031009e4a780268033005c01a86ed0cd21af421f80070032009c017c8451a31006600b80350dda19a431f894f000e142c00c80a11d6900b600381dc804f001c00b81088043001c00b8cf8802b001c00b80588017005c1108026800f00e400a80070662005c0c5800b003f0344663400b8016001c1988017031610cc02b8184801700e4005801586c2001a005c0070662005c0c580090126001c1b08cc7000e0cc400b818b030a08ec0048021037a10240cf8fa3083a214404a84ea800f00e40058007002a002400f800d002e13bc86c809f198d007e005801f0676040200fc01f0071009626e8236803f001c005801709de01fc012400780720054005801f000e005c0c2800d00fe00b406c400783c208ec046802f211a001c4f7402d84ca038a00fc0150016007c00680259796011a00fc017006a0054004800b030a23d41d4815b0cca2f2c3108221005a166c7788b271dd1005601c80170027062c19d8096801700e40098025001a007c0058017030a041c28e800d002e06145dc801503c213ec02280ee804b004c27d800b002e00e4034818a803f004c057833b002e03aa009c94f198e00ec00980250072007c1b282d704ca09ac03c80e10351007e0d884ff00120d941aa807900be00cc5fa86630cee15440e1801e8077025c012ccc7004a0cec029803b04760b8c17282b300c500ee0128013129e13fc004824f053a014c08381e106ca0d5408e83d3049a10ec31a804f0231004e4a780250012017c01984ff00260134035803b02f60482035c01705463312026c33b0027009400484ff00a6004c026843a802708ec083801300af0b8c17280630566331a009c23b0012331c0188409002603ea029c017030a00e201dc2271c7900ce00b82271a7900964a782271489005e1998017043600cc0298025001a00ec110802c807700ec10d8053004a0cf407c8033001a) (ReplayFast.packedGroup 0 0x331c000833f000e0004001801b01560012003c0030002001419881750132))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21497 : (runProg 6 (evenMask 217) (s21497,get4 s21497 0) p21497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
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
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h22 h26 h44 h76 h78 h82 h88 h90 h100 h102 h104 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21497 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4188 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 Z1289 26),(R (R Z5044 u76 76) u120 120),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6216 u44 44) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7262 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4488 u106 106),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1470,(R (R (R Z5187 u78 78) u112 112) u120 120),Z1470,Z1470⟩,⟨(R Z2669 u20 20),Z6494,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3536,(R Z7525 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4750 u72 72) u76 76),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5351 u22 22),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2955 113),(R Z6762 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3773,(R Z7725 u44 44),Z3773,Z3773⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z4910 u76 76) u78 78),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2099,(R Z5751 u120 120),Z2099,Z2099⟩,⟨(R u63 Z3127 63),Z7005,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4252 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 (R u10 Z1305 10) 26),(R (R Z5068 u20 20) u78 78),(R u26 (R u10 Z1305 10) 26),(R u26 (R u10 Z1305 10) 26)⟩,⟨(R u113 Z2529 113),Z6290,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R Z7288 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z365,(R (R Z4624 u103 103) u106 106),Z365,Z365⟩,⟨Z1503,(R (R Z5207 u20 20) u22 22),Z1503,Z1503⟩,⟨(R u49 Z2719 49),Z6562,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3594,(R Z7573 u44 44),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4773 u20 20) u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1848 100),(R (R (R Z5400 u22 22) u106 106) u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6821,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3831,(R Z7759 u44 44),Z3831,Z3831⟩⟩,⟨⟨Z1057,(R (R (R Z4933 u20 20) u76 76) u112 112),Z1057,Z1057⟩,⟨(R u10 Z2154 10),(R Z5865 u112 112),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3185,(R (R Z7197 u44 44) u82 82),Z3185,Z3185⟩,(R (R Z4056 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4301 u22 22) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1381,(R Z5097 u78 78),Z1381,Z1381⟩,⟨(R u49 Z2546 49),(R Z6388 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R (R Z7406 u44 44) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u10 Z472 10),(R Z4684 u120 120),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5266 u20 20),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u102 Z2789 102),(R Z6656 u44 44),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3642,Z7609,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z764 15),(R Z4800 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1868 100),(R Z5451 u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u127 Z3061 127),Z6873,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3878,(R Z7833 u44 44),Z3878,Z3878⟩⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R Z4954 u76 76),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6020,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3216,(R (R Z7214 u82 82) u88 88),Z3216,Z3216⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4424,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u26 Z1410 26),(R Z5143 u78 78),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2598 49),Z6440,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R Z7498 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z556 79),(R Z4726 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1631,(R (R Z5308 u20 20) u112 112),Z1631,Z1631⟩,⟨Z2877,Z6708,Z2877,Z2877⟩,⟨Z3719,(R Z7679 u44 44),Z3719,Z3719⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4884 u72 72) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5606,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3108,Z6944,Z3108,Z3108⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨Z1191,(R Z5000 u76 76),Z1191,Z1191⟩,⟨Z2351,(R Z6174 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R Z7238 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4192 u20 20) u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z1293 26),(R (R Z5052 u76 76) u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2478 u40 40),(R Z6224 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3270 63),(R Z7268 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4502 u120 120),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1480,(R (R Z5191 u78 78) u120 120),Z1480,Z1480⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6516 u44 44),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3543,(R Z7529 u88 88),Z3543,Z3543⟩⟩,⟨⟨Z695,(R (R Z4755 u72 72) u78 78),Z695,Z695⟩,⟨(R Z1736 u36 36),(R (R Z5360 u22 22) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u26 Z2969 26),Z6789,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3795,Z7730,Z3795,Z3795⟩⟩,⟨⟨(R Z1021 u88 88),(R (R Z4916 u76 76) u78 78),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2125,(R (R Z5821 u103 103) u106 106),Z2125,Z2125⟩,⟨(R u63 Z3140 63),Z7031,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4036 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4266 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,(R (R Z5072 u20 20) u78 78),Z1341,Z1341⟩,⟨(R u113 Z2533 113),Z6314,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,(R Z7292 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4636 u103 103) u112 112),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1510,(R (R Z5215 u20 20) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2738 113),Z6570,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,Z7578,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4782 u20 20) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1852 100),(R (R Z5408 u22 22) u112 112),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u63 Z3023 63),Z6827,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3854,Z7763,Z3854,Z3854⟩⟩,⟨⟨Z1071,(R (R Z4937 u22 22) u76 76),Z1071,Z1071⟩,⟨Z2189,Z5890,Z2189,Z2189⟩,⟨Z3195,(R Z7201 u82 82),Z3195,Z3195⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4306 u22 22),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1390,(R Z5101 u78 78),Z1390,Z1390⟩,⟨(R u49 Z2550 49),Z6404,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,Z7443,Z3397,Z3397⟩⟩,⟨⟨(R u26 (R u10 Z478 10) 26),(R Z4696 u112 112),(R u26 (R u10 Z478 10) 26),(R u26 (R u10 Z478 10) 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5292 u20 20) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2801 u120 120),Z6672,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3663,(R Z7625 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z768 15),(R Z4812 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),Z5462,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3071,Z6881,Z3071,Z3071⟩,⟨Z3882,Z7841,Z3882,Z3882⟩⟩,⟨⟨Z1142,(R (R Z4963 u76 76) u120 120),Z1142,Z1142⟩,⟨Z2304,(R Z6046 u88 88),Z2304,Z2304⟩,⟨Z3222,(R Z7218 u82 82),Z3222,Z3222⟩,(R (R Z4112 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4444 u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1429,(R Z5147 u78 78),Z1429,Z1429⟩,⟨(R u113 Z2621 113),Z6452,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3495,(R Z7502 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4733 u72 72) u76 76) u78 78),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1654 u88 88),(R Z5312 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2912,Z6720,Z2912,Z2912⟩,⟨Z3735,Z7688,Z3735,Z3735⟩⟩,⟨⟨Z950,(R (R Z4894 u72 72) u112 112),Z950,Z950⟩,⟨(R u102 Z1967 102),Z5662,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3112,Z6961,Z3112,Z3112⟩,(R (R Z3982 u20 20) u72 72)⟩,⟨⟨Z1235,(R Z5010 u76 76),Z1235,Z1235⟩,⟨Z2358,(R Z6186 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R Z7244 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4158 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4210 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1297 26),(R Z5056 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u49 Z2514 49),Z6242,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),(R (R Z7278 u44 44) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4522 u103 103),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1491,(R (R Z5197 u20 20) u22 22),Z1491,Z1491⟩,⟨Z2688,Z6538,Z2688,Z2688⟩,⟨Z3572,(R Z7553 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4764 u72 72) u78 78) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1782,(R (R Z5370 u22 22) u120 120),Z1782,Z1782⟩,⟨(R u26 Z2984 26),(R Z6795 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3811,Z7744,Z3811,Z3811⟩⟩,⟨⟨Z1038,(R (R Z4920 u76 76) u78 78),Z1038,Z1038⟩,⟨Z2135,(R (R Z5844 u106 106) u120 120),Z2135,Z2135⟩,⟨(R u127 Z3154 127),(R Z7177 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4271 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1361,(R (R (R Z5084 u22 22) u78 78) u112 112),Z1361,Z1361⟩,⟨(R u113 Z2537 113),(R Z6350 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,Z7322,Z3352,Z3352⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4652 u106 106),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u26 Z1519 26),(R Z5236 u20 20),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2750,Z6592,Z2750,Z2750⟩,⟨Z3619,Z7587,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4787 u22 22) u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5413 u22 22) u112 112),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u63 Z3031 63),Z6836,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3863,Z7767,Z3863,Z3863⟩⟩,⟨⟨Z1110,(R (R (R Z4945 u22 22) u76 76) u106 106),Z1110,Z1110⟩,⟨(R Z2214 u44 44),(R Z5962 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3199,(R (R Z7205 u82 82) u88 88),Z3199,Z3199⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4328,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1395 26),(R Z5125 u78 78),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2570 113),Z6412,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3437,Z7451,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4710 u112 112) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5296 u20 20) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2826 63),(R Z6686 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3682,Z7631,Z3682,Z3682⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4836 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5496 u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z3095 u44 44),(R (R Z6912 u44 44) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨Z3886,Z7850,Z3886,Z3886⟩⟩,⟨⟨Z1168,(R (R Z4984 u76 76) u106 106),Z1168,Z1168⟩,⟨Z2319,(R Z6082 u44 44),Z2319,Z2319⟩,⟨Z3227,(R Z7225 u82 82),Z3227,Z3227⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4456 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5173 u78 78) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2633 113),Z6460,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,(R Z7511 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4738 u72 72) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1659,(R (R Z5320 u22 22) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2927 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3759,Z7695,Z3759,Z3759⟩⟩,⟨⟨Z965,(R (R Z4901 u72 72) u120 120),Z965,Z965⟩,⟨(R u102 Z1975 102),(R (R Z5734 u106 106) u112 112),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3117,Z6970,Z3117,Z3117⟩,(R Z3992 u72 72)⟩,⟨⟨Z1274,(R (R Z5036 u76 76) u106 106),Z1274,Z1274⟩,⟨Z2367,(R Z6194 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R Z7251 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4240 u20 20) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1301 26),(R (R Z5062 u20 20) u78 78),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u113 Z2525 113),Z6260,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z7284 u44 44) u82 82),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4544 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1497,(R (R Z5203 u20 20) u22 22),Z1497,Z1497⟩,⟨(R u49 Z2705 49),(R Z6552 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3579,(R Z7563 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4768 u20 20) u22 22) u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1800 100),(R (R (R Z5394 u22 22) u103 103) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z3012 u106 106),Z6814,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3823,Z7755,Z3823,Z3823⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z4925 u20 20) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2144,(R (R Z5848 u106 106) u112 112),Z2144,Z2144⟩,⟨(R u127 Z3165 127),(R Z7186 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4051 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4288 u22 22) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1366,(R Z5089 u78 78),Z1366,Z1366⟩,⟨(R u49 Z2542 49),(R Z6366 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,(R Z7357 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4664 u106 106) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1541,(R (R Z5251 u20 20) u106 106),Z1541,Z1541⟩,⟨(R Z2775 u22 22),Z6616,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3635,Z7595,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4795 u22 22) u72 72) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1860 100),(R Z5417 u22 22),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z3050 127),Z6845,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3873,Z7796,Z3873,Z3873⟩⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z4949 u22 22) u76 76) u120 120),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2238,Z5992,Z2238,Z2238⟩,⟨Z3208,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3208,Z3208⟩,(R (R Z4093 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4356 u112 112),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1401,(R (R Z5135 u78 78) u120 120),Z1401,Z1401⟩,⟨(R Z2593 u82 82),(R Z6432 u44 44),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3460,(R Z7491 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z531 15),(R Z4718 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1617,(R Z5302 u20 20),Z1617,Z1617⟩,⟨Z2860,Z6696,Z2860,Z2860⟩,⟨Z3688,(R Z7647 u44 44),Z3688,Z3688⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4855 u72 72) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1959 102),(R Z5507 u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3100,(R Z6916 u82 82),Z3100,Z3100⟩,(R Z3946 u106 106)⟩,⟨⟨(R Z1179 u88 88),(R Z4990 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2345,Z6092,Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R Z7234 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4128 u22 22) u78 78)⟩⟩,⟨⟨⟨Z244,Z4464,Z244,Z244⟩,⟨Z1452,(R (R Z5177 u78 78) u106 106),Z1452,Z1452⟩,⟨Z2645,Z6482,Z2645,Z2645⟩,⟨Z3519,(R Z7519 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4745 u72 72) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5345 u22 22) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2946 113),(R Z6754 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3763,Z7709,Z3763,Z3763⟩⟩,⟨⟨Z1004,(R (R (R Z4905 u22 22) u76 76) u78 78),Z1004,Z1004⟩,⟨Z2083,(R Z5743 u112 112),Z2083,Z2083⟩,⟨Z3122,(R Z6996 u44 44),Z3122,Z3122⟩,(R Z4006 u72 72)⟩,⟨⟨(R Z1283 u90 90),(R (R Z5040 u76 76) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7255 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R (R Z4180 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4189 u20 20) u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z1290 26),(R (R Z5047 u76 76) u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6218 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3267 63),(R Z7263 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4496,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1471,(R (R Z5188 u78 78) u112 112),Z1471,Z1471⟩,⟨(R (R Z2670 u20 20) u36 36),Z6496,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3538,(R (R Z7526 u44 44) u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u10 Z689 10),(R (R (R Z4751 u20 20) u72 72) u78 78),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1712,(R Z5352 u22 22),Z1712,Z1712⟩,⟨(R u113 Z2956 113),(R Z6763 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3774,(R Z7726 u44 44),Z3774,Z3774⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z4913 u76 76) u78 78) u103 103),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2107,Z5752,Z2107,Z2107⟩,⟨(R u63 Z3128 63),Z7006,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨Z35,(R Z4256 u22 22),Z35,Z35⟩,⟨(R u26 Z1306 26),(R (R (R Z5069 u20 20) u78 78) u112 112),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u113 Z2530 113),Z6292,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R Z7289 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R Z375 u40 40),(R Z4628 u103 103),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1504,(R Z5209 u20 20),Z1504,Z1504⟩,⟨(R u113 Z2727 113),Z6564,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3595,Z7574,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4777 u20 20) u72 72) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z5401 u22 22) u106 106),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6823,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3832,(R Z7760 u44 44),Z3832,Z3832⟩⟩,⟨⟨Z1058,(R (R (R Z4934 u20 20) u76 76) u120 120),Z1058,Z1058⟩,⟨(R u10 Z2155 10),(R (R Z5869 u112 112) u120 120),(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨Z3186,(R Z7198 u82 82),Z3186,Z3186⟩,(R (R Z4058 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4302 u22 22) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1382,(R (R Z5098 u78 78) u112 112),Z1382,Z1382⟩,⟨(R u49 Z2547 49),(R Z6394 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,Z7412,Z3392,Z3392⟩⟩,⟨⟨(R u26 (R u10 Z473 10) 26),Z4686,(R u26 (R u10 Z473 10) 26),(R u26 (R u10 Z473 10) 26)⟩,⟨(R (R Z1552 u78 78) u90 90),(R Z5267 u20 20),(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩,⟨(R u102 Z2796 102),Z6660,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3649,Z7611,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4806 u72 72) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R Z5457 u106 106),Z1871,Z1871⟩,⟨(R u127 Z3062 127),(R Z6874 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3879,(R Z7835 u44 44),Z3879,Z3879⟩⟩,⟨⟨Z1129,(R Z4955 u76 76),Z1129,Z1129⟩,⟨Z2295,Z6022,Z2295,Z2295⟩,⟨Z3218,(R Z7215 u82 82),Z3218,Z3218⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4426,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1413,(R (R Z5144 u78 78) u112 112),Z1413,Z1413⟩,⟨(R u49 Z2608 49),Z6442,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3488,(R Z7499 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z557 79),(R Z4728 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1644,(R (R Z5309 u20 20) u112 112),Z1644,Z1644⟩,⟨(R Z2880 u40 40),(R Z6714 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3722,(R Z7680 u44 44),Z3722,Z3722⟩⟩,⟨⟨(R Z941 u20 20),(R (R (R Z4885 u72 72) u106 106) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5647 u112 112) u120 120),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z3109,(R Z6948 u88 88),Z3109,Z3109⟩,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨Z1192,(R Z5001 u76 76),Z1192,Z1192⟩,⟨Z2352,(R (R Z6178 u82 82) u88 88),Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R Z7239 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4196 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 (R u10 Z1294 10) 26),(R (R Z5053 u76 76) u112 112),(R u26 (R u10 Z1294 10) 26),(R u26 (R u10 Z1294 10) 26)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6226 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3271 63),(R Z7269 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4504 u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1482,(R Z5192 u78 78),Z1482,Z1482⟩,⟨(R u100 Z2681 100),Z6532,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3546,(R Z7530 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4757 u72 72) u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1737 u38 38),(R (R Z5365 u22 22) u103 103),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2977,Z6790,Z2977,Z2977⟩,⟨Z3799,(R Z7736 u44 44),Z3799,Z3799⟩⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z4917 u76 76) u78 78) u112 112),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2130 u106 106),(R (R Z5822 u103 103) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3151 127),Z7033,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4268 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1343,(R (R Z5075 u22 22) u78 78),Z1343,Z1343⟩,⟨(R u113 Z2534 113),(R Z6330 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R Z7308 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4640 u103 103) u120 120),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u26 Z1512 26),(R (R Z5218 u20 20) u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2739 113),Z6580,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R Z7583 u44 44),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4783 u20 20) u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1853 100),(R Z5410 u22 22),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z3024 63),Z6829,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3858,Z7764,Z3858,Z3858⟩⟩,⟨⟨Z1072,(R (R Z4939 u22 22) u76 76),Z1072,Z1072⟩,⟨Z2209,Z5915,Z2209,Z2209⟩,⟨Z3196,(R (R Z7202 u82 82) u88 88),Z3196,Z3196⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4308 u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1392,(R (R Z5120 u78 78) u106 106),Z1392,Z1392⟩,⟨(R u49 Z2551 49),Z6406,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3399,Z7445,Z3399,Z3399⟩⟩,⟨⟨(R u10 Z481 10),(R Z4700 u120 120),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5293 u20 20) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2806,(R Z6676 u44 44),Z2806,Z2806⟩,⟨Z3665,(R Z7626 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R Z4827 u72 72),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R Z1896 u38 38),Z5463,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z3092 u44 44),(R (R Z6903 u82 82) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z3883,(R Z7845 u44 44),Z3883,Z3883⟩⟩,⟨⟨Z1153,(R Z4964 u76 76),Z1153,Z1153⟩,⟨Z2315,Z6050,Z2315,Z2315⟩,⟨Z3224,(R Z7219 u82 82),Z3224,Z3224⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4446,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1438,(R (R (R Z5165 u78 78) u103 103) u106 106),Z1438,Z1438⟩,⟨(R u113 Z2622 113),Z6454,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3496,(R Z7503 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z618,(R (R (R Z4734 u20 20) u72 72) u76 76),Z618,Z618⟩,⟨Z1655,(R Z5314 u22 22),Z1655,Z1655⟩,⟨(R u49 Z2920 49),Z6721,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3739,Z7691,Z3739,Z3739⟩⟩,⟨⟨Z951,(R Z4897 u72 72),Z951,Z951⟩,⟨(R u102 Z1968 102),(R Z5692 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3113,(R Z6966 u44 44),Z3113,Z3113⟩,(R (R Z3984 u20 20) u72 72)⟩,⟨⟨(R u26 Z1236 26),(R Z5011 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2360,(R Z6188 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3254 127),(R Z7245 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z4164 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4224 u20 20) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 (R u10 Z1298 10) 26),(R (R (R Z5057 u20 20) u22 22) u78 78),(R u26 (R u10 Z1298 10) 26),(R u26 (R u10 Z1298 10) 26)⟩,⟨(R u49 Z2516 49),Z6244,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3291 127),(R Z7279 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4528 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1494,(R (R (R Z5200 u20 20) u22 22) u103 103),Z1494,Z1494⟩,⟨(R u100 Z2689 100),Z6546,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3574,(R Z7556 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4765 u72 72) u78 78) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1783,(R Z5371 u22 22),Z1783,Z1783⟩,⟨Z2986,(R (R Z6801 u44 44) u88 88),Z2986,Z2986⟩,⟨Z3813,Z7745,Z3813,Z3813⟩⟩,⟨⟨(R Z1044 u22 22),(R (R (R Z4921 u20 20) u22 22) u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2141,(R Z5845 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3162 127),(R (R Z7183 u44 44) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4282 u22 22) u103 103),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1362,(R (R (R Z5085 u22 22) u78 78) u120 120),Z1362,Z1362⟩,⟨(R u113 Z2538 113),(R Z6358 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3353,Z7331,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z423 1),(R Z4656 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1528,(R Z5241 u20 20),Z1528,Z1528⟩,⟨Z2753,Z6600,Z2753,Z2753⟩,⟨Z3620,(R Z7592 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4788 u22 22) u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5414 u22 22) u112 112),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z3037 63),Z6837,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3864,Z7768,Z3864,Z3864⟩⟩,⟨⟨Z1111,(R (R Z4946 u22 22) u76 76),Z1111,Z1111⟩,⟨Z2218,(R Z5964 u82 82),Z2218,Z2218⟩,⟨Z3200,(R (R Z7206 u82 82) u88 88),Z3200,Z3200⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4340 u103 103),Z141,Z141⟩,⟨(R u26 Z1397 26),(R Z5126 u78 78),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2572 113),Z6416,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,Z7486,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4712 u112 112) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5297 u20 20) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2847 127),(R Z6688 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3683,Z7632,Z3683,Z3683⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4837 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5503 u112 112) u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z3096 u44 44),(R Z6913 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨(R Z3902 u78 78),Z7852,(R Z3902 u78 78),(R Z3902 u78 78)⟩⟩,⟨⟨Z1174,(R (R Z4987 u76 76) u112 112),Z1174,Z1174⟩,⟨Z2342,(R Z6084 u44 44),Z2342,Z2342⟩,⟨Z3228,(R Z7226 u82 82),Z3228,Z3228⟩,(R (R Z4122 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4458 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5174 u78 78) u106 106) u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2634 113),Z6472,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,(R Z7512 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4739 u72 72) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5324 u22 22) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2932 49),(R Z6751 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3760,Z7696,Z3760,Z3760⟩⟩,⟨⟨Z966,(R (R Z4902 u72 72) u120 120),Z966,Z966⟩,⟨Z1989,(R (R Z5735 u106 106) u120 120),Z1989,Z1989⟩,⟨Z3118,(R Z6977 u44 44),Z3118,Z3118⟩,(R Z3998 u72 72)⟩,⟨⟨Z1277,(R (R Z5037 u76 76) u106 106),Z1277,Z1277⟩,⟨(R u102 Z2382 102),(R Z6196 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3258 127),(R (R Z7252 u44 44) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R (R Z4174 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4242 u20 20) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 (R u10 Z1302 10) 26),(R (R (R Z5065 u20 20) u78 78) u103 103),(R u26 (R u10 Z1302 10) 26),(R u26 (R u10 Z1302 10) 26)⟩,⟨(R u113 Z2526 113),Z6272,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R (R Z7285 u44 44) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z343 79),Z4546,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1499,(R (R (R Z5204 u20 20) u22 22) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2706 49),Z6556,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R Z7565 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4769 u20 20) u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1817 u103 103),(R (R Z5395 u22 22) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z3013 u90 90),Z6815,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3826,Z7756,Z3826,Z3826⟩⟩,⟨⟨Z1051,(R (R Z4926 u20 20) u76 76),Z1051,Z1051⟩,⟨(R u10 Z2145 10),(R (R Z5849 u106 106) u112 112),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u127 Z3166 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4052 u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z4296 u22 22),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1369,(R Z5091 u78 78),Z1369,Z1369⟩,⟨(R u49 Z2543 49),(R Z6370 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3373,Z7359,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z452 65),(R Z4668 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5256 u20 20),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6618,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3637,Z7596,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4796 u22 22) u72 72) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5436 u106 106),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u127 Z3051 127),Z6846,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3874,Z7804,Z3874,Z3874⟩⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R (R Z4950 u22 22) u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2240,Z5996,Z2240,Z2240⟩,⟨Z3210,(R (R Z7211 u82 82) u88 88),Z3210,Z3210⟩,(R (R Z4095 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4360 u120 120),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1404,(R Z5136 u78 78),Z1404,Z1404⟩,⟨Z2594,Z6434,Z2594,Z2594⟩,⟨Z3463,(R Z7492 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z550 79),(R Z4720 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1628,(R (R Z5303 u20 20) u112 112),Z1628,Z1628⟩,⟨Z2866,Z6700,Z2866,Z2866⟩,⟨Z3697,Z7648,Z3697,Z3697⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z4856 u72 72) u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 Z1960 102),(R Z5595 u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3101,Z6929,Z3101,Z3101⟩,Z3950⟩,⟨⟨(R Z1180 u88 88),(R (R Z4995 u76 76) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2347,Z6094,Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R Z7235 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨Z247,Z4466,Z247,Z247⟩,⟨Z1465,(R (R Z5183 u78 78) u112 112),Z1465,Z1465⟩,⟨Z2647,Z6484,Z2647,Z2647⟩,⟨Z3521,(R Z7520 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5348 u22 22) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2947 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3764,(R Z7718 u44 44),Z3764,Z3764⟩⟩,⟨⟨Z1005,(R (R Z4906 u76 76) u78 78),Z1005,Z1005⟩,⟨Z2084,(R (R Z5747 u112 112) u120 120),Z2084,Z2084⟩,⟨Z3123,Z6998,Z3123,Z3123⟩,(R Z4008 u72 72)⟩,⟨⟨(R Z1285 u90 90),(R (R Z5041 u76 76) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3262 127),(R Z7256 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩,(R Z4182 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4190 u20 20) u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 (R u10 Z1291 10) 26),(R Z5050 u76 76),(R u26 (R u10 Z1291 10) 26),(R u26 (R u10 Z1291 10) 26)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6220 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3268 63),(R Z7264 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4498 u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1478,(R (R Z5189 u78 78) u112 112),Z1478,Z1478⟩,⟨(R (R Z2671 u20 20) u36 36),Z6512,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3540,(R Z7527 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u10 Z690 10),(R (R (R Z4752 u22 22) u72 72) u78 78),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5356 u22 22) u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),Z6777,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3793,Z7727,Z3793,Z3793⟩⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z4914 u76 76) u78 78) u106 106),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2108,(R (R Z5818 u103 103) u106 106),Z2108,Z2108⟩,⟨(R u63 Z3136 63),(R Z7027 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4262 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 (R u10 Z1307 10) 26),(R (R (R Z5070 u20 20) u78 78) u120 120),(R u26 (R u10 Z1307 10) 26),(R u26 (R u10 Z1307 10) 26)⟩,⟨(R u113 Z2531 113),Z6302,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3322,(R Z7290 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R Z376 u40 40),(R Z4632 u103 103),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u26 Z1506 26),(R Z5210 u20 20),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2731 113),Z6566,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,Z7576,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4780 u20 20) u72 72) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5402 u22 22) u106 106),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z3018,(R Z6824 u44 44),Z3018,Z3018⟩,⟨Z3847,(R Z7761 u44 44),Z3847,Z3847⟩⟩,⟨⟨Z1063,(R (R Z4935 u20 20) u76 76),Z1063,Z1063⟩,⟨(R u10 Z2156 10),(R (R Z5870 u112 112) u120 120),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3190,(R Z7199 u82 82),Z3190,Z3190⟩,(R (R Z4060 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4303 u22 22) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1388,(R (R Z5099 u78 78) u120 120),Z1388,Z1388⟩,⟨(R u49 Z2548 49),(R Z6398 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3393,Z7413,Z3393,Z3393⟩⟩,⟨⟨(R u26 (R u10 Z475 10) 26),Z4692,(R u26 (R u10 Z475 10) 26),(R u26 (R u10 Z475 10) 26)⟩,⟨Z1553,(R (R (R Z5285 u20 20) u103 103) u106 106),Z1553,Z1553⟩,⟨(R u102 Z2798 102),Z6664,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3651,(R Z7623 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4809 u72 72) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1885,Z5458,Z1885,Z1885⟩,⟨(R u127 Z3063 127),Z6878,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3880,(R Z7836 u44 44),Z3880,Z3880⟩⟩,⟨⟨Z1130,(R (R Z4959 u76 76) u106 106),Z1130,Z1130⟩,⟨Z2300,Z6028,Z2300,Z2300⟩,⟨Z3220,(R Z7216 u82 82),Z3220,Z3220⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4428,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1425,(R (R Z5145 u78 78) u120 120),Z1425,Z1425⟩,⟨(R u49 Z2609 49),Z6446,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3489,(R Z7500 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R Z562 u76 76),Z4730,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1645,(R (R Z5310 u20 20) u120 120),Z1645,Z1645⟩,⟨(R Z2883 u40 40),Z6716,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3724,(R Z7681 u44 44),Z3724,Z3724⟩⟩,⟨⟨Z948,(R (R (R Z4886 u72 72) u106 106) u120 120),Z948,Z948⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5651 u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3110,(R Z6949 u88 88),Z3110,Z3110⟩,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨Z1202,(R (R Z5005 u76 76) u106 106),Z1202,Z1202⟩,⟨Z2354,(R Z6182 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3251 127),(R Z7240 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4206 u20 20),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1295 26),(R (R Z5054 u76 76) u120 120),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u49 Z2509 49),(R Z6230 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R Z7270 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4506,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1483,(R (R Z5193 u20 20) u22 22),Z1483,Z1483⟩,⟨(R u100 Z2683 100),Z6534,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3547,(R (R Z7541 u44 44) u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4761 u72 72) u78 78) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5366 u22 22) u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u26 Z2978 26),Z6791,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3800,Z7738,Z3800,Z3800⟩⟩,⟨⟨Z1023,(R (R (R Z4918 u76 76) u78 78) u120 120),Z1023,Z1023⟩,⟨(R Z2133 u106 106),(R (R Z5828 u103 103) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3152 127),Z7034,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4040 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4269 u22 22),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1355,(R (R Z5077 u22 22) u78 78),Z1355,Z1355⟩,⟨(R u113 Z2535 113),Z6336,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z7309 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z406,(R Z4646 u103 103),Z406,Z406⟩,⟨(R u26 Z1513 26),(R (R Z5219 u20 20) u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2744 113),(R Z6584 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,Z7585,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4784 u22 22) u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1854 100),(R Z5411 u22 22),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z3025 63),Z6831,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3860,Z7765,Z3860,Z3860⟩⟩,⟨⟨Z1074,(R (R Z4941 u22 22) u76 76),Z1074,Z1074⟩,⟨(R Z2210 u44 44),Z5918,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3197,(R (R Z7203 u82 82) u88 88),Z3197,Z3197⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4310 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1393,(R (R Z5123 u78 78) u112 112),Z1393,Z1393⟩,⟨(R u113 Z2568 113),Z6408,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3420,(R Z7448 u44 44),Z3420,Z3420⟩⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5294 u20 20) u106 106) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2814 63),(R Z6680 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3668,Z7629,Z3668,Z3668⟩⟩,⟨⟨Z811,(R (R Z4834 u72 72) u112 112),Z811,Z811⟩,⟨(R Z1923 u103 103),(R (R Z5490 u106 106) u112 112),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3093,(R Z6906 u82 82),Z3093,Z3093⟩,⟨Z3884,(R Z7846 u44 44),Z3884,Z3884⟩⟩,⟨⟨Z1154,(R Z4965 u76 76),Z1154,Z1154⟩,⟨Z2317,Z6054,Z2317,Z2317⟩,⟨Z3225,(R (R Z7222 u44 44) u82 82),Z3225,Z3225⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4452,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R Z5168 u78 78) u103 103) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2624 113),Z6456,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R (R Z7507 u44 44) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4735 u22 22) u72 72) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1656 u88 88),(R Z5315 u22 22),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2921 49),Z6727,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3756,(R Z7692 u44 44),Z3756,Z3756⟩⟩,⟨⟨Z952,(R (R (R Z4898 u72 72) u112 112) u120 120),Z952,Z952⟩,⟨(R u102 Z1969 102),(R (R Z5725 u103 103) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3115,Z6967,Z3115,Z3115⟩,(R (R Z3986 u22 22) u72 72)⟩,⟨⟨(R u26 Z1241 26),(R (R (R Z5029 u76 76) u103 103) u106 106),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2361,(R Z6190 u82 82),Z2361,Z2361⟩,⟨(R u127 Z3255 127),(R Z7246 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4228 u20 20) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1299 26),(R (R Z5058 u20 20) u78 78),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u49 Z2517 49),Z6248,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3294 127),(R Z7282 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4538 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1495,(R (R (R Z5201 u20 20) u22 22) u106 106),Z1495,Z1495⟩,⟨(R u100 Z2693 100),Z6548,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3575,(R (R Z7557 u44 44) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4766 u72 72) u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1789 u36 36),(R Z5372 u22 22),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2992,Z6808,Z2992,Z2992⟩,⟨Z3816,Z7746,Z3816,Z3816⟩⟩,⟨⟨(R Z1045 u22 22),(R (R Z4922 u20 20) u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2142,(R Z5846 u106 106),Z2142,Z2142⟩,⟨(R u127 Z3163 127),(R Z7184 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z4284 u22 22) u103 103),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1363,(R (R Z5086 u22 22) u78 78),Z1363,Z1363⟩,⟨(R u113 Z2540 113),(R Z6362 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z7348 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4660 u106 106) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1530,(R (R Z5244 u20 20) u120 120),Z1530,Z1530⟩,⟨Z2755,(R Z6610 u44 44),Z2755,Z2755⟩,⟨Z3632,Z7593,Z3632,Z3632⟩⟩,⟨⟨Z758,(R (R (R Z4791 u22 22) u72 72) u103 103),Z758,Z758⟩,⟨(R u100 Z1858 100),(R (R Z5415 u22 22) u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u127 Z3045 127),Z6842,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3866,(R Z7789 u44 44),Z3866,Z3866⟩⟩,⟨⟨Z1112,(R (R Z4947 u22 22) u76 76),Z1112,Z1112⟩,⟨Z2236,Z5968,Z2236,Z2236⟩,⟨Z3201,(R (R Z7207 u82 82) u88 88),Z3201,Z3201⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨Z152,(R Z4344 u106 106),Z152,Z152⟩,⟨(R u26 Z1398 26),(R Z5127 u78 78),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2573 113),Z6418,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,(R Z7489 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z519 15),(R Z4714 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5299 u20 20) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2850 127),Z6690,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3684,Z7640,Z3684,Z3684⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4845 u72 72) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5504 u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z3097 u44 44),(R Z6914 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z3907 u20 20)⟩,⟨⟨(R Z1176 u88 88),(R (R Z4988 u76 76) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2343,Z6088,Z2343,Z2343⟩,⟨Z3229,(R Z7227 u82 82),Z3229,Z3229⟩,(R (R Z4124 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4460 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5175 u78 78) u106 106) u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2635 113),(R Z6474 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,(R (R Z7517 u44 44) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4740 u72 72) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5341 u22 22),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2940 113),(R Z6752 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3761,Z7701,Z3761,Z3761⟩⟩,⟨⟨Z967,(R Z4903 u72 72),Z967,Z967⟩,⟨(R Z2001 u40 40),(R Z5737 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3119,Z6988,Z3119,Z3119⟩,(R Z4000 u72 72)⟩,⟨⟨Z1280,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1280,Z1280⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6198 u82 82),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R u127 Z3259 127),(R Z7253 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R Z4176 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4244 u20 20) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1303 26),(R (R (R Z5066 u20 20) u78 78) u106 106),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u113 Z2527 113),(R Z6276 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R (R Z7286 u44 44) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4548,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1500,(R (R (R Z5205 u20 20) u22 22) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2707 49),Z6558,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R Z7566 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4771 u20 20) u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5398 u22 22) u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6817,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3829,Z7757,Z3829,Z3829⟩⟩,⟨⟨Z1052,(R (R (R Z4929 u20 20) u76 76) u103 103),Z1052,Z1052⟩,⟨(R u10 Z2146 10),(R (R Z5851 u106 106) u120 120),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3177,(R Z7189 u82 82),Z3177,Z3177⟩,(R (R Z4053 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4298 u22 22) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1371,(R (R Z5095 u78 78) u106 106),Z1371,Z1371⟩,⟨(R u49 Z2544 49),(R (R Z6382 u44 44) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,Z7361,Z3375,Z3375⟩⟩,⟨⟨(R u26 (R u10 Z465 10) 26),(R Z4672 u106 106),(R u26 (R u10 Z465 10) 26),(R u26 (R u10 Z465 10) 26)⟩,⟨(R Z1548 u90 90),(R (R Z5261 u20 20) u106 106),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6620,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3639,Z7603,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4797 u22 22) u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5439 u112 112),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u127 Z3056 127),Z6847,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3875,Z7814,Z3875,Z3875⟩⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R (R Z4951 u22 22) u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨Z3212,(R (R Z7212 u82 82) u88 88),Z3212,Z3212⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4364,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u26 Z1406 26),(R Z5137 u78 78),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2596 49),Z6436,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3464,(R (R Z7496 u44 44) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z551 79),(R Z4722 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1629,(R Z5306 u20 20),Z1629,Z1629⟩,⟨Z2872,Z6702,Z2872,Z2872⟩,⟨Z3710,Z7651,Z3710,Z3710⟩⟩,⟨⟨Z917,(R Z4857 u72 72),Z917,Z917⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5601 u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3106,Z6942,Z3106,Z3106⟩,(R Z3958 u112 112)⟩,⟨⟨Z1181,(R (R Z4998 u76 76) u112 112),Z1181,Z1181⟩,⟨Z2348,(R Z6170 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R Z7236 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨Z249,Z4468,Z249,Z249⟩,⟨Z1466,(R (R Z5184 u78 78) u120 120),Z1466,Z1466⟩,⟨Z2652,Z6490,Z2652,Z2652⟩,⟨Z3524,(R Z7521 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5349 u22 22) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2952 113),(R Z6760 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3765,Z7722,Z3765,Z3765⟩⟩,⟨⟨Z1006,(R (R Z4908 u76 76) u78 78),Z1006,Z1006⟩,⟨Z2089,(R Z5748 u112 112),Z2089,Z2089⟩,⟨Z3124,Z6999,Z3124,Z3124⟩,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨(R Z1286 u90 90),(R Z5042 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6213 u44 44) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7260 u44 44) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4184 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4191 u20 20) u22 22),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 Z1292 26),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2477 u44 44),(R Z6222 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3269 63),(R (R Z7267 u44 44) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4500 u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1479,(R (R Z5190 u78 78) u120 120),Z1479,Z1479⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6514 u44 44),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3542,(R Z7528 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z691,(R (R Z4753 u72 72) u78 78),Z691,Z691⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5359 u22 22) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2965,Z6783,Z2965,Z2965⟩,⟨Z3794,Z7729,Z3794,Z3794⟩⟩,⟨⟨(R Z1020 u82 82),(R (R Z4915 u76 76) u78 78),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2121,(R (R (R Z5819 u103 103) u106 106) u112 112),Z2121,Z2121⟩,⟨(R u63 Z3137 63),(R Z7029 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4034 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4264 u22 22),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u26 (R u10 Z1308 10) 26),(R (R Z5071 u20 20) u78 78),(R u26 (R u10 Z1308 10) 26),(R u26 (R u10 Z1308 10) 26)⟩,⟨(R u113 Z2532 113),Z6310,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R Z7291 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4634 u103 103) u112 112),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u26 Z1507 26),(R Z5211 u20 20),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2733 113),Z6568,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3614,Z7577,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4781 u20 20) u72 72) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5406 u22 22),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u63 Z3019 63),Z6825,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3848,(R Z7762 u44 44),Z3848,Z3848⟩⟩,⟨⟨Z1070,(R (R Z4936 u20 20) u76 76),Z1070,Z1070⟩,⟨(R Z2157 u44 44),(R Z5872 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3194,(R Z7200 u82 82),Z3194,Z3194⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4304 u22 22) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1389,(R Z5100 u78 78),Z1389,Z1389⟩,⟨(R u49 Z2549 49),Z6402,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,Z7422,Z3395,Z3395⟩⟩,⟨⟨(R u26 (R u10 Z476 10) 26),(R Z4694 u112 112),(R u26 (R u10 Z476 10) 26),(R u26 (R u10 Z476 10) 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5290 u20 20) u103 103),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2799 102),Z6670,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3661,(R Z7624 u44 44),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z767 15),(R Z4811 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1886,(R Z5460 u112 112),Z1886,Z1886⟩,⟨Z3068,Z6880,Z3068,Z3068⟩,⟨Z3881,Z7839,Z3881,Z3881⟩⟩,⟨⟨Z1141,(R (R Z4962 u76 76) u112 112),Z1141,Z1141⟩,⟨Z2303,(R Z6034 u82 82),Z2303,Z2303⟩,⟨Z3221,(R Z7217 u82 82),Z3221,Z3221⟩,(R (R Z4110 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4440 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1427,(R Z5146 u78 78),Z1427,Z1427⟩,⟨(R u49 Z2610 49),Z6448,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,(R Z7501 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u10 Z579 10),Z4732,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R Z1653 u88 88),(R (R Z5311 u20 20) u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2884 u40 40),Z6719,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3733,Z7687,Z3733,Z3733⟩⟩,⟨⟨Z949,(R (R Z4888 u72 72) u106 106),Z949,Z949⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5656 u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3111,(R Z6955 u88 88),Z3111,Z3111⟩,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R (R Z1204 u20 20) u22 22),(R (R Z5009 u76 76) u120 120),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2355,(R Z6184 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3252 127),(R (R Z7243 u44 44) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4148 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4208 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 (R u10 Z1296 10) 26),(R (R Z5055 u76 76) u120 120),(R u26 (R u10 Z1296 10) 26),(R u26 (R u10 Z1296 10) 26)⟩,⟨(R u49 Z2510 49),(R Z6232 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),(R Z7271 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4512,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1490,(R (R Z5196 u20 20) u22 22),Z1490,Z1490⟩,⟨(R u100 Z2687 100),Z6536,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3551,(R (R Z7552 u44 44) u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4763 u72 72) u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R (R Z5369 u22 22) u112 112),Z1765,Z1765⟩,⟨(R u26 Z2981 26),(R Z6793 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3810,(R Z7743 u44 44),Z3810,Z3810⟩⟩,⟨⟨Z1037,(R (R Z4919 u76 76) u78 78),Z1037,Z1037⟩,⟨(R Z2134 u106 106),(R (R Z5843 u106 106) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3153 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4270 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1356,(R (R (R Z5081 u22 22) u78 78) u106 106),Z1356,Z1356⟩,⟨(R u113 Z2536 113),Z6338,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,Z7321,Z3351,Z3351⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R Z4648 u103 103),(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨Z1516,(R Z5220 u20 20),Z1516,Z1516⟩,⟨(R u113 Z2745 113),Z6588,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,Z7586,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4786 u22 22) u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z5412 u22 22) u112 112) u120 120),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u63 Z3030 63),Z6835,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3861,Z7766,Z3861,Z3861⟩⟩,⟨⟨Z1075,(R (R (R Z4944 u22 22) u76 76) u103 103),Z1075,Z1075⟩,⟨(R Z2212 u44 44),Z5954,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3198,(R (R Z7204 u82 82) u88 88),Z3198,Z3198⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4312 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1394,(R (R Z5124 u78 78) u120 120),Z1394,Z1394⟩,⟨(R u113 Z2569 113),Z6410,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3434,Z7450,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z513 15),Z4708,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5295 u20 20) u106 106) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2815 63),(R Z6682 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3680,Z7630,Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4835 u72 72) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5491 u106 106) u120 120),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z3094 u44 44),(R Z6907 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨Z3885,(R Z7848 u44 44),Z3885,Z3885⟩⟩,⟨⟨Z1167,(R Z4980 u76 76),Z1167,Z1167⟩,⟨Z2318,Z6062,Z2318,Z2318⟩,⟨Z3226,(R Z7224 u82 82),Z3226,Z3226⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4454 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1442 u90 90),(R (R Z5172 u78 78) u106 106),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2632 113),Z6458,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,(R Z7509 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4736 u72 72) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1657 u88 88),(R Z5316 u22 22),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2926 49),Z6729,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3758,Z7694,Z3758,Z3758⟩⟩,⟨⟨Z964,(R (R Z4900 u72 72) u112 112),Z964,Z964⟩,⟨(R u102 Z1970 102),(R Z5733 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3116,Z6968,Z3116,Z3116⟩,(R (R Z3988 u22 22) u72 72)⟩,⟨⟨Z1254,(R (R Z5030 u76 76) u103 103),Z1254,Z1254⟩,⟨Z2364,(R Z6192 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R Z7247 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4170 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4238 u20 20) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 (R u10 Z1300 10) 26),(R (R Z5061 u20 20) u78 78),(R u26 (R u10 Z1300 10) 26),(R u26 (R u10 Z1300 10) 26)⟩,⟨(R u49 Z2524 49),Z6256,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),(R (R Z7283 u44 44) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4542 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1496,(R (R Z5202 u20 20) u22 22),Z1496,Z1496⟩,⟨(R Z2695 u120 120),(R Z6550 u44 44),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3578,(R (R Z7560 u44 44) u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4767 u72 72) u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1799 100),(R (R (R Z5393 u22 22) u103 103) u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z3002,(R Z6813 u44 44),Z3002,Z3002⟩,⟨Z3817,(R Z7754 u44 44),Z3817,Z3817⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z4924 u20 20) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u10 Z2143 10),(R (R (R Z5847 u106 106) u112 112) u120 120),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨(R u127 Z3164 127),(R Z7185 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4049 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4286 u22 22) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1364,(R (R Z5087 u22 22) u78 78),Z1364,Z1364⟩,⟨Z2541,(R Z6364 u88 88),Z2541,Z2541⟩,⟨Z3359,Z7352,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4662 u106 106) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1535,(R Z5247 u20 20),Z1535,Z1535⟩,⟨Z2764,(R Z6612 u44 44),Z2764,Z2764⟩,⟨Z3633,Z7594,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4792 u22 22) u72 72) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1859 100),(R (R Z5416 u22 22) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u127 Z3049 127),(R Z6843 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3868,Z7793,Z3868,Z3868⟩⟩,⟨⟨Z1122,(R (R (R Z4948 u22 22) u76 76) u112 112),Z1122,Z1122⟩,⟨Z2237,Z5990,Z2237,Z2237⟩,⟨Z3203,(R (R Z7209 u82 82) u88 88),Z3203,Z3203⟩,(R (R Z4092 u76 76) u103 103)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4348,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1400,(R (R Z5134 u78 78) u112 112),Z1400,Z1400⟩,⟨(R u113 Z2575 113),(R Z6430 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R Z7490 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z524 15),(R Z4716 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1606,(R (R Z5300 u20 20) u120 120),Z1606,Z1606⟩,⟨(R (R Z2855 u103 103) u120 120),Z6692,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3686,Z7642,Z3686,Z3686⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4852 u72 72) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1956 102),(R Z5506 u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3099,(R Z6915 u82 82),Z3099,Z3099⟩,(R Z3943 u103 103)⟩,⟨⟨(R Z1177 u88 88),(R Z4989 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2344,Z6090,Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R (R Z7233 u44 44) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4126 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4462,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1447,(R (R Z5176 u78 78) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2636 113),(R Z6476 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R Z7518 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5344 u22 22) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2943 113),(R Z6753 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3762,(R Z7707 u44 44),Z3762,Z3762⟩⟩,⟨⟨Z969,(R (R (R Z4904 u20 20) u76 76) u78 78),Z969,Z969⟩,⟨(R Z2002 u40 40),(R Z5740 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3121,Z6989,Z3121,Z3121⟩,(R Z4002 u72 72)⟩,⟨⟨(R Z1282 u90 90),(R (R (R Z5039 u76 76) u106 106) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7254 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R (R Z4178 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4250 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 (R u10 Z1304 10) 26),(R (R Z5067 u20 20) u78 78),(R u26 (R u10 Z1304 10) 26),(R u26 (R u10 Z1304 10) 26)⟩,⟨(R u113 Z2528 113),Z6280,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,(R Z7287 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z354,(R (R Z4622 u103 103) u106 106),Z354,Z354⟩,⟨(R u26 Z1501 26),(R (R Z5206 u20 20) u22 22),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2717 49),Z6560,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3593,Z7567,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4772 u20 20) u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1846 100),(R (R (R Z5399 u22 22) u106 106) u112 112),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6819,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3830,Z7758,Z3830,Z3830⟩⟩,⟨⟨Z1053,(R (R (R Z4930 u20 20) u76 76) u106 106),Z1053,Z1053⟩,⟨Z2153,(R (R Z5863 u112 112) u120 120),Z2153,Z2153⟩,⟨Z3182,(R Z7191 u82 82),Z3182,Z3182⟩,(R (R Z4055 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4300 u22 22) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1375,(R Z5096 u78 78),Z1375,Z1375⟩,⟨(R u49 Z2545 49),(R Z6386 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,(R Z7400 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u26 (R u10 Z471 10) 26),(R Z4680 u112 112),(R u26 (R u10 Z471 10) 26),(R u26 (R u10 Z471 10) 26)⟩,⟨(R (R Z1549 u78 78) u90 90),(R (R Z5265 u20 20) u120 120),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u102 Z2787 102),Z6622,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3641,Z7604,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4798 u22 22) u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5440 u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u127 Z3057 127),Z6860,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3876,Z7817,Z3876,Z3876⟩⟩,⟨⟨(R Z1126 u88 88),(R Z4953 u76 76),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u100 Z2276 100),Z6018,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3214,(R (R Z7213 u82 82) u88 88),Z3214,Z3214⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4368,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u26 Z1407 26),(R (R Z5141 u78 78) u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2597 49),Z6438,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R Z7497 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z555 79),(R Z4724 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1630,(R (R (R Z5307 u20 20) u112 112) u120 120),Z1630,Z1630⟩,⟨Z2874,Z6704,Z2874,Z2874⟩,⟨Z3718,(R Z7655 u44 44),Z3718,Z3718⟩⟩,⟨⟨(R Z938 u20 20),(R Z4858 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5605 u120 120),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3107,Z6943,Z3107,Z3107⟩,(R Z3959 u112 112)⟩,⟨⟨Z1190,(R (R Z4999 u76 76) u120 120),Z1190,Z1190⟩,⟨Z2349,(R Z6172 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3248 127),(R Z7237 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨Z258,(R Z4484 u103 103),Z258,Z258⟩,⟨Z1468,(R Z5186 u78 78),Z1468,Z1468⟩,⟨Z2658,Z6492,Z2658,Z2658⟩,⟨Z3525,(R Z7522 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4749 u72 72) u76 76),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5350 u22 22),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2953 113),(R Z6761 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3769,(R Z7723 u44 44),Z3769,Z3769⟩⟩,⟨⟨Z1016,(R (R Z4909 u76 76) u78 78),Z1016,Z1016⟩,⟨Z2095,(R Z5750 u120 120),Z2095,Z2095⟩,⟨(R u63 Z3125 63),Z7000,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨Z1287,(R (R Z5043 u76 76) u112 112),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6214 u44 44) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7261 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4186 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21497 ok21497)
