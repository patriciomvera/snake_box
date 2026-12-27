import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s22095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214463991860) (lf 57349) (lf 57349)) (node (lf 88859811120685952419553314) (lf 123157516812342) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832738501) (lf 1004423675799896124) (lf 14832738501) (lf 14832738501)) (lf 17249018089)) (node (node (lf 13624270987) (lf 131956429316208) (lf 13624270987) (lf 13624270987)) (node (lf 133602945179827) (lf 981897974504915022) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526426882133) (lf 747674507715854348) (lf 66526426882133) (lf 66526426882133)) (lf 3457297)) (node (node (lf 10182836931262867980292) (lf 102258474057768) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1548349) (lf 747678908379611156) (lf 1548349) (lf 1548349)) (node (lf 9445746397716005191840) (lf 765702100364902436) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162443)) (node (node (lf 8117414155484147122316) (lf 981896874993221676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834057990151) (lf 122606687223846) (lf 47834057990151) (lf 47834057990151)) (node (lf 16108044492) (lf 7231970451485188653106) (lf 16108044492) (lf 16108044492)) (lf 837759150552727568))) (node (node (node (lf 1204363) (lf 102265520816186) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 123158725656640) (lf 58827831877675) (lf 58827831877675)) (node (lf 8781650092016033906830) (lf 1004423676336767044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 14020102025499227422780)) (node (node (lf 112710479093893) (lf 123154966675472) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 1008926177660452950) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 1044912086343680012) (lf 1794139) (lf 1794139)) (lf 3309861)) (node (node (lf 12282159251) (lf 109964048203816) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 1004418175557320724) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 7231970443788607258660) (lf 1925315) (lf 1925315)) (lf 3178841)) (node (node (lf 1564827) (lf 918844286823923758) (lf 1564827) (lf 1564827)) (node (lf 119310502125765) (lf 1004411579963850794) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911023) (lf 1044942872669356088) (lf 16040911023) (lf 16040911023)) (lf 878307490923020316))) (node (node (node (lf 10000375941) (lf 1080969474624847936) (lf 10000375941) (lf 10000375941)) (node (lf 33538124849165) (lf 123158188228672) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020455122562727954) (lf 1004421477716131914) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2056431)) (node (node (lf 13892722831) (lf 900818891990007836) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 1004384090159480844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 1044912086343876620) (lf 1810525) (lf 1810525)) (lf 3195187)) (node (node (lf 6107389979) (lf 131956428636200) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 1004410480049553444) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 765703199876530214) (lf 16040911015) (lf 16040911015)) (lf 3211625)) (node (node (lf 1581217) (lf 963880283500363828) (lf 1581217) (lf 1581217)) (node (lf 99740291233316286277107722) (lf 945860937054306354) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990867) (lf 7748515319844572790844) (lf 1990867) (lf 1990867)) (lf 13423108136))) (node (node (node (lf 13356032135) (lf 123158994116684) (lf 13356032135) (lf 13356032135)) (node (lf 16174669969) (lf 1117012567778066522) (lf 16174669969) (lf 16174669969)) (node (lf 51133264076821) (lf 990910678095855704) (lf 51133264076821) (lf 51133264076821)) (lf 17249018081)) (node (node (lf 1204243) (lf 1008918477186629660) (lf 1204243) (lf 1204243)) (node (lf 11511308765289750364200) (lf 1004411577950584844) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 123160135155916) (lf 1044916484390191124) (lf 123160135155916) (lf 123160135155916)) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 837769590141796396) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 860280998456541222) (lf 1614019) (lf 1614019)) (node (lf 136905372803273) (lf 8560280133385698639910) (lf 136905372803273) (lf 136905372803273)) (lf 3375485)) (node (node (lf 55528357437477) (lf 9150666023434607001652) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 122609640030264) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130803) (lf 990900775847329862) (lf 16712130803) (lf 16712130803)) (lf 15033720876)))) (node (node (node (node (lf 155655) (lf 864791194952532022) (lf 155655) (lf 155655)) (node (lf 819750800901554310) (lf 900825491073138746) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990904631520952460) (lf 909834889686761540) (lf 990904631520952460) (lf 990904631520952460)) (lf 2056315)) (node (node (lf 7453250302387237781643) (lf 136352529088632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 9150548944137946316878) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 189124053770324) (lf 765688906225369100) (lf 189124053770324) (lf 189124053770324)) (lf 3277077)) (node (node (lf 10182981059645553156100) (lf 117653515894824) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 33539064504365) (lf 860285395295158292) (lf 33539064504365) (lf 33539064504365)) (node (lf 876645) (lf 801730897383931940) (lf 876645) (lf 876645)) (lf 3293515)) (node (node (lf 778273) (lf 981902372551442476) (lf 778273) (lf 778273)) (node (lf 12027736550504384708614) (lf 972868785353195558) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1966284) (lf 7748515314347014651954) (lf 1966284) (lf 1966284)) (lf 123156242235408))) (node (node (node (lf 7158066364012550996100) (lf 102265521143866) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 7600977398250670227520) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843418129) (lf 108858027147334) (lf 62127843418129) (lf 62127843418129)) (lf 1056891)) (node (node (lf 918820095555379338) (lf 85764860084252) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 99517816152213) (lf 1117015867252473942) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608357357895706) (lf 7748479264659274694668) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3309863)) (node (node (lf 14429905047) (lf 13422460968) (lf 14429905047) (lf 14429905047)) (node (lf 103916399665309) (lf 1044957719029415956) (lf 103916399665309) (lf 103916399665309)) (node (lf 1089999768120737954) (lf 8117414159328276348964) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3473755)) (node (node (lf 1826967) (lf 6863008549512073887796) (lf 1826967) (lf 1826967)) (node (lf 15638012103) (lf 1004423674591936554) (lf 15638012103) (lf 15638012103)) (node (lf 1657395039200723048) (lf 972888576092618808) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 981874339434151964))) (node (node (node (lf 13221666949) (lf 107215269625920) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 963883583377424462) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970954113218) (lf 115455096930384) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2023647)) (node (node (lf 13892706439) (lf 900822190524940316) (lf 13892706439) (lf 13892706439)) (node (lf 1107989974220161190) (lf 1004393985764278284) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725718605901) (lf 6567788569145960087572) (lf 68725718605901) (lf 68725718605901)) (lf 3326259)) (node (node (lf 14698127515) (lf 136347764326440) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 1004413778584485924) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 846767993437749286) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375473)) (node (node (lf 15101075617) (lf 109963243388980) (lf 15101075617) (lf 15101075617)) (node (lf 129207314784459) (lf 1004423675128807474) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846315731) (lf 8117477222917199183932) (lf 16846315731) (lf 16846315731)) (lf 15033983016))) (node (node (node (lf 1646725) (lf 117660831105108) (lf 1646725) (lf 1646725)) (node (lf 16107552912) (lf 1117024662405972080) (lf 16107552912) (lf 16107552912)) (node (lf 48934106587207) (lf 6567707499954620760076) (lf 48934106587207) (lf 48934106587207)) (lf 17248821441)) (node (node (lf 10134659219) (lf 1008919576698273820) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 122604942393356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510666272924) (lf 882786896194338836) (lf 121510666272924) (lf 121510666272924)) (lf 3547567)) (node (node (lf 121506572230797) (lf 123157785034796) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 105014500982822) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 972870983906426922) (lf 1925227) (lf 1925227)) (lf 3473789)) (node (node (lf 88255274414891845003001860) (lf 837769594571014198) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336231399437) (lf 127556167467064) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880279) (lf 990902974870585418) (lf 16577880279) (lf 16577880279)) (lf 819750800632234030)))) (node (node (node (node (lf 1138821) (lf 981884785264377910) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 109963646042170) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 107758515519556) (lf 131405532717255) (lf 131405532717255)) (lf 16846315739)) (node (node (lf 42334217707533) (lf 123154966347792) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538930286643) (lf 1080987069696573518) (lf 33538930286643) (lf 33538930286643)) (node (lf 136903762043081) (lf 7231925394598193938444) (lf 136903762043081) (lf 136903762043081)) (lf 3473693)) (node (node (lf 12147990677) (lf 1116988373152940072) (lf 12147990677) (lf 12147990677)) (node (lf 68723570860061) (lf 1004406080929234964) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 801730898994544676) (lf 942183) (lf 942183)) (lf 3457359)) (node (node (lf 86441664369572614215221262) (lf 136354475212844) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023060679) (lf 1044940128051331110) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 909830483788398648) (lf 7449731119) (lf 7449731119)) (lf 89620666974236))) (node (node (node (lf 4630618117) (lf 927847087293972544) (lf 4630618117) (lf 4630618117)) (node (lf 837765199679471754) (lf 7896134310629814681664) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618231379) (lf 1004423676470984774) (lf 50033618231379) (lf 50033618231379)) (lf 974943)) (node (node (lf 3154255887) (lf 837755296490553372) (lf 3154255887) (lf 3154255887)) (node (lf 12685058213) (lf 131956428734576) (lf 12685058213) (lf 12685058213)) (node (lf 138003542139035) (lf 882782498147827724) (lf 138003542139035) (lf 138003542139035)) (lf 3309867)) (node (node (lf 1319061) (lf 1117004865827602472) (lf 1319061) (lf 1319061)) (node (lf 864795044787683484) (lf 1004396186398179364) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1892455) (lf 8560172045895129923620) (lf 1892455) (lf 1892455)) (lf 3244381)) (node (node (lf 2214830097) (lf 9150422829054728552500) (lf 2214830097) (lf 2214830097)) (node (lf 15638143177) (lf 846774592856358962) (lf 15638143177) (lf 15638143177)) (node (lf 1657395039200673872) (lf 990907372917112888) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 1116999920441557020))) (node (node (node (lf 1171591) (lf 117661167542358) (lf 1171591) (lf 1171591)) (node (lf 16040452267) (lf 15034024020) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 120952655151184) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105473)) (node (node (lf 1224996691971784716) (lf 1008911880116764700) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772813353) (lf 1004400582834143244) (lf 31339772813353) (lf 31339772813353)) (node (lf 51132995575837) (lf 7231925398996240449556) (lf 51132995575837) (lf 51132995575837)) (lf 3277113)) (node (node (lf 14698111115) (lf 123156979630124) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 945860936114782244) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044900) (lf 990883183661088806) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3539313)) (node (node (lf 417827) (lf 123157382594612) (lf 417827) (lf 417827)) (node (lf 129206509461643) (lf 122608700391480) (lf 129206509461643) (lf 129206509461643)) (node (lf 2031858) (lf 8117477227315245695044) (lf 2031858) (lf 2031858)) (lf 98966985670700))) (node (node (node (lf 2885787659) (lf 13087244372) (lf 2885787659) (lf 2885787659)) (node (lf 32439284441139) (lf 963882476215369804) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 738667308461096972) (lf 135804116164807) (lf 135804116164807)) (lf 3219847)) (node (node (lf 12013723795) (lf 8043744272225569259548) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 1004421473555382284) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 8117540251321749930004) (lf 778327) (lf 778327)) (lf 3260741)) (node (node (lf 103914386137229) (lf 113263120072748) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940565910645915652) (lf 882810541465698342) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925323) (lf 8560136020396645777450) (lf 1925323) (lf 1925323)) (lf 3383707)) (node (node (lf 98967120789636) (lf 918844287360794678) (lf 98967120789636) (lf 98967120789636)) (node (lf 51132727140365) (lf 1004411581171810364) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577650871) (lf 990907372917112912) (lf 16577650871) (lf 16577650871)) (lf 109964250431534)))) (node (node (node (node (lf 1138823) (lf 864793393975787578) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 1008923976758116410) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998051014) (lf 1004418178778546244) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16846119099)) (node (node (lf 86321394720907) (lf 123158725263376) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538661834773) (lf 123159932780628) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101272265) (lf 882782497342423052) (lf 15101272265) (lf 15101272265)) (lf 3178789)) (node (node (lf 1237139) (lf 123157382332456) (lf 1237139) (lf 1237139)) (node (lf 35738221912093) (lf 909832138022010900) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990887) (lf 90165322645540) (lf 1990887) (lf 1990887)) (lf 3195219)) (node (node (lf 1564833) (lf 7084360467899201519662) (lf 1564833) (lf 1564833)) (node (lf 7896134315035445444742) (lf 860290894329774122) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194287) (lf 909834881834975288) (lf 16175194287) (lf 16175194287)) (lf 819744752848519196))) (node (node (node (lf 1155205) (lf 981890282822516800) (lf 1155205) (lf 1155205)) (node (lf 8633913991695749628042) (lf 1080969471202066496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 122609103142986) (lf 50033618214931) (lf 50033618214931)) (lf 2105583)) (node (node (lf 5301985295) (lf 1080949679992438812) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 107764958093380) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 909804095912099852) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3408175)) (node (node (lf 118757994446996) (lf 136347495596072) (lf 118757994446996) (lf 118757994446996)) (node (lf 532543) (lf 122606552809508) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 1044925280483409956) (lf 16040927463) (lf 16040927463)) (lf 3162467)) (node (node (lf 10805813393) (lf 9150449850652492824628) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 1004411580500721714) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 1044956066809086008) (lf 1990771) (lf 1990771)) (lf 98966985670696))) (node (node (node (lf 11208351879) (lf 136352865214584) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 981902379933450326) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995625029) (lf 972892981051457618) (lf 51132995625029) (lf 51132995625029)) (lf 8658034801)) (node (node (lf 1187983) (lf 123158725361692) (lf 1187983) (lf 1187983)) (node (lf 66524279136297) (lf 882810539720867852) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890977997) (lf 882786895388934164) (lf 123709890977997) (lf 123709890977997)) (lf 3506491)) (node (node (lf 51129237020685) (lf 109963242799148) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 990896932388569124) (lf 565315) (lf 565315)) (node (lf 13282196226605860044840) (lf 1044926379995037734) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3449251)) (node (node (lf 1466531) (lf 1008926175378751540) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 122609103093816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2031796) (lf 990899676335702084) (lf 2031796) (lf 2031796)) (lf 105564055535660))) (node (node (node (lf 10403029131) (lf 1117010368419266646) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319406406334308386) (lf 1008926176989364300) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798002144061571222) (lf 738667310071709708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244301)) (node (node (lf 14161436819) (lf 123155772309532) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 1044957718492545036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 7231871364596804927524) (lf 1827031) (lf 1827031)) (lf 3211591)) (node (node (lf 6936696433977169445004) (lf 131954818023468) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 109964384813188) (lf 909832139229970470) (lf 109964384813188) (lf 109964384813188)) (node (lf 16846250187) (lf 8117540263416377835562) (lf 16846250187) (lf 16846250187)) (lf 89619861667856)) (node (node (lf 30239321546759) (lf 8043699250522946633782) (lf 30239321546759) (lf 30239321546759)) (node (lf 13758980293) (lf 1004418178241675324) (lf 13758980293) (lf 13758980293)) (lf 13872528070710259417144) (lf 1116988376039227438))))) (node (node (node (node (node (lf 90117) (lf 123158390014004) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 8043744286519220420662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793800333) (lf 1044957721713770556) (lf 121509793800333) (lf 121509793800333)) (lf 17249018073)) (node (node (lf 11476885643) (lf 136354475827320) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 123159127425102) (lf 133603213598867) (lf 133603213598867)) (node (lf 189121973370964) (lf 6936723446222775697420) (lf 189121973370964) (lf 189121973370964)) (lf 3490065)) (node (node (lf 10182981046450943836164) (lf 105557411594280) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738222026797) (lf 1004393986301149204) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564941984) (lf 6936741473815424745508) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195211)) (node (node (lf 8117414157133615890572) (lf 123158993141804) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736550504854511682) (lf 945860936248999974) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1966314) (lf 7748479285549995622450) (lf 1966314) (lf 1966314)) (lf 864780748316999696))) (node (node (node (lf 1335435) (lf 981886984287633466) (lf 1335435) (lf 1335435)) (node (lf 32438747488267) (lf 1080973874617516096) (lf 32438747488267) (lf 32438747488267)) (node (lf 62127843434573) (lf 1044942878508122180) (lf 62127843434573) (lf 62127843434573)) (lf 14020102025499227422780)) (node (node (lf 702640716170477700) (lf 1008923973939544080) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661720085) (lf 9150566962934502342742) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 7231970430594467725324) (lf 51133398278219) (lf 51133398278219)) (lf 3326245)) (node (node (lf 14429642899) (lf 918839882200645672) (lf 14429642899) (lf 14429642899)) (node (lf 68723570745373) (lf 972882532805312532) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 7305757420083579682852) (lf 1925283) (lf 1925283)) (lf 3211609)) (node (node (lf 1826971) (lf 1008919577906233390) (lf 1826971) (lf 1826971)) (node (lf 13490512069) (lf 945860936517435434) (lf 13490512069) (lf 13490512069)) (node (lf 16040714415) (lf 108857020432440) (lf 16040714415) (lf 16040714415)) (lf 927831143905607708))) (node (node (node (lf 11074117765) (lf 1080971125838446656) (lf 11074117765) (lf 11074117765)) (node (lf 1351112876580225060) (lf 112163608494156) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 102158438020456222074355730) (lf 990902975072010314) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2056415)) (node (node (lf 11745222795) (lf 9150395794262824747036) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 860277698176778252) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294605) (lf 6567779561946705330196) (lf 51133398294605) (lf 51133398294605)) (lf 3227955)) (node (node (lf 10537361555) (lf 136354475212840) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 891817740586237988) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 6936741474914936373286) (lf 16577781959) (lf 16577781959)) (lf 3309929)) (node (node (lf 1843361) (lf 981894682009878580) (lf 1843361) (lf 1843361)) (node (lf 99740291233317385788735498) (lf 1004418177570586674) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990835) (lf 8117450201319434911804) (lf 1990835) (lf 1990835)) (lf 13423370280))) (node (node (node (lf 1187975) (lf 1117004870861127756) (lf 1187975) (lf 1187975)) (node (lf 16174817425) (lf 131956429357168) (lf 16174817425) (lf 16174817425)) (node (lf 48933972254741) (lf 1004423677678944344) (lf 48933972254741) (lf 48933972254741)) (lf 17249018049)) (node (node (lf 3422724115) (lf 927827290783072284) (lf 3422724115) (lf 3422724115)) (node (lf 11511308769138242388008) (lf 909832137485139980) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1008927827197264028) (lf 7231970434992514236436) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3473729)) (node (node (lf 86322065875085) (lf 100061195714604) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 1004396186532397094) (lf 1630403) (lf 1630403)) (node (lf 136355549880550) (lf 7748434245155675324458) (lf 136355549880550) (lf 136355549880550)) (lf 3391869)) (node (node (lf 88253503491431971867082756) (lf 1116991671956865076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140427) (lf 118760074313784) (lf 51132727140427) (lf 51132727140427)) (node (lf 16712130791) (lf 8117513257211776352326) (lf 16712130791) (lf 16712130791)) (lf 15033983020)))) (node (node (node (node (lf 155659) (lf 878307492667850806) (lf 155659) (lf 155659)) (node (lf 1035927981531652258) (lf 1008911882130030650) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695823) (lf 909834883244310596) (lf 1695823) (lf 1695823)) (lf 8389615707)) (node (node (lf 1155085) (lf 1008892088101863440) (lf 1155085) (lf 1155085)) (node (lf 8929061900174174208146) (lf 963883578277150798) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709622509769) (lf 6936741460621285212172) (lf 123709622509769) (lf 123709622509769)) (lf 3293461)) (node (node (lf 10537312403) (lf 15032746024) (lf 10537312403) (lf 10537312403)) (node (lf 33539064504349) (lf 1004400583371014164) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 7231925407792333471780) (lf 942181) (lf 942181)) (lf 3342667)) (node (node (lf 221199) (lf 123159664312364) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 1004421475300212774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 8560172053591711318066) (lf 1957999) (lf 1957999)) (lf 123158389719056))) (node (node (node (lf 1089541) (lf 109964049014848) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 7896125303430559924288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716465226540220432) (lf 122608834707526) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1056879)) (node (node (lf 918820095354028164) (lf 810733698323644444) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12148170917) (lf 123159664623702) (lf 12148170917) (lf 12148170917)) (node (lf 121510733439179) (lf 8117414146134136815628) (lf 121510733439179) (lf 121510733439179)) (lf 3162411)) (node (node (lf 1237141) (lf 15034023976) (lf 1237141) (lf 1237141)) (node (lf 106115557138589) (lf 860278799299035172) (lf 106115557138589) (lf 106115557138589)) (node (lf 7047258181) (lf 8560136017098110894116) (lf 7047258181) (lf 7047258181)) (lf 3490139)) (node (node (lf 1564815) (lf 7084369478396991160372) (lf 1564815) (lf 1564815)) (node (lf 128107668906181) (lf 1044940128319766570) (lf 128107668906181) (lf 128107668906181)) (node (lf 1657386792662138960) (lf 118753162035256) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 123156242333724))) (node (node (node (lf 13221798021) (lf 112163609141324) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594819598) (lf 981897981886939214) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 981902380672499858) (lf 122609640030288) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023615)) (node (node (lf 13892968591) (lf 1008908581581832220) (lf 13892968591) (lf 13892968591)) (node (lf 1107989974220161174) (lf 860280996711710732) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398229021) (lf 8560036929110215540756) (lf 51133398229021) (lf 51133398229021)) (lf 3359031)) (node (node (lf 12550627475) (lf 810743593928343596) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 105014366961700) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 882796790993584166) (lf 1908841) (lf 1908841)) (lf 3408241)) (node (node (lf 303139) (lf 8043699249423435006004) (lf 303139) (lf 303139)) (node (lf 120410282221707) (lf 1044957721042681906) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846315699) (lf 990895278289190972) (lf 16846315699) (lf 16846315699)) (lf 131954482479144))) (node (node (node (lf 1646737) (lf 15033720916) (lf 1646737) (lf 1646737)) (node (lf 131954281660560) (lf 131954818121840) (lf 131954281660560) (lf 131954281660560)) (node (lf 65426915254343) (lf 6125057699778824273932) (lf 65426915254343) (lf 65426915254343)) (lf 1157561459784024256)) (node (node (lf 10403094675) (lf 963856087936303132) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 945860934504169484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123160135041180) (lf 7748515297854340235284) (lf 123160135041180) (lf 123160135041180)) (lf 3178821)) (node (node (lf 88521223348365) (lf 109964048203820) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940565911115702338) (lf 122606687027238) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7181262891) (lf 1044928579018096682) (lf 7181262891) (lf 7181262891)) (lf 3506557)) (node (node (lf 88255274414894044026257412) (lf 900825490804703286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 51132458688525) (lf 127558314950712) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880247) (lf 1044946171204337738) (lf 16577880247) (lf 16577880247)) (lf 837765199141748782)))) (node (node (node (node (lf 1204357) (lf 123157517459510) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 1008919578711539770) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813078204559) (lf 122608700489796) (lf 113813078204559) (lf 113813078204559)) (lf 16846315707)) (node (node (lf 81000833945388945089052676) (lf 900818891184701456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638579237) (lf 123159127752782) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384969) (lf 7305712370893166362636) (lf 14564384969) (lf 14564384969)) (lf 3490077)) (node (node (lf 12147925125) (lf 837768490630152232) (lf 12147925125) (lf 12147925125)) (node (lf 35738221977645) (lf 882810540257738772) (lf 35738221977645) (lf 35738221977645)) (node (lf 942187) (lf 7748434241857140441124) (lf 942187) (lf 942187)) (lf 3211601)) (node (node (lf 1319067) (lf 15033401388) (lf 1319067) (lf 1319067)) (node (lf 118210990497927) (lf 1044957720237375526) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194347) (lf 103359462211640) (lf 16175194347) (lf 16175194347)) (lf 89620667007004))) (node (node (node (lf 2483200005) (lf 927848738507571264) (lf 2483200005) (lf 2483200005)) (node (lf 1053944579064422562) (lf 8043708263219759530048) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63227757764691) (lf 1044957722384859206) (lf 63227757764691) (lf 63227757764691)) (lf 115457138689183988937637950)) (node (node (lf 5301739535) (lf 864776894657429532) (lf 5301739535) (lf 5301739535)) (node (lf 12685058197) (lf 105015306608690) (lf 12685058197) (lf 12685058197)) (node (lf 138003407855819) (lf 8117450174931155845132) (lf 138003407855819) (lf 138003407855819)) (lf 3375405)) (node (node (lf 14563942549) (lf 981897974504865832) (lf 14563942549) (lf 14563942549)) (node (lf 105565801365660) (lf 860285396368900132) (lf 105565801365660) (lf 105565801365660)) (node (lf 7047274567) (lf 891802891542118436) (lf 7047274567) (lf 7047274567)) (lf 3277149)) (node (node (lf 4362346525) (lf 900825490670485556) (lf 4362346525) (lf 4362346525)) (node (lf 1044953874296258756) (lf 1004406082942500914) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1974511) (lf 1044950569250865208) (lf 1974511) (lf 1974511)) (lf 89620667662364))) (node (node (node (lf 1237127) (lf 15034024099) (lf 1237127) (lf 1237127)) (node (lf 11745419407) (lf 131954818023508) (lf 11745419407) (lf 11745419407)) (node (lf 51133264076883) (lf 122610311200848) (lf 51133264076883) (lf 51133264076883)) (lf 8658067577)) (node (node (lf 10035389081661512728588) (lf 864776898684125212) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524279136309) (lf 105012756152332) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556701) (lf 7305712375291212873748) (lf 68725718556701) (lf 68725718556701)) (lf 3359035)) (node (node (lf 14698373275) (lf 819754091852234796) (lf 14698373275) (lf 14698373275)) (node (lf 12953559201) (lf 1004418176631062564) (lf 12953559201) (lf 12953559201)) (node (lf 108807751488355205487820840) (lf 8560136018197622521894) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3252619)) (node (node (lf 1351843) (lf 1116991671688134708) (lf 1351843) (lf 1351843)) (node (lf 129207314768011) (lf 108864469516344) (lf 129207314768011) (lf 129207314768011)) (node (lf 16644980916) (lf 8560199085085080240196) (lf 16644980916) (lf 16644980916)) (lf 98960543219756))) (node (node (node (lf 5033271307) (lf 981902379597906006) (lf 5033271307) (lf 5033271307)) (node (lf 32439284424723) (lf 981896874993287244) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211661586583) (lf 6936714439023520940044) (lf 118211661586583) (lf 118211661586583)) (lf 3285391)) (node (node (lf 14161207443) (lf 1008923974744850460) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393259) (lf 990896930777956364) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 6272640672762163413028) (lf 778319) (lf 778319)) (lf 3293509)) (node (node (lf 121506572181645) (lf 13422460972) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115943859833552900) (lf 1004410480183771174) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925291) (lf 882798990822244394) (lf 1925291) (lf 1925291)) (lf 3408255)) (node (node (lf 98967120789636) (lf 109963377279030) (lf 98967120789636) (lf 98967120789636)) (node (lf 51132458639373) (lf 1004413780195098684) (lf 51132458639373) (lf 51132458639373)) (node (lf 2039929) (lf 990910671452045392) (lf 2039929) (lf 2039929)) (lf 95668451049518)))) (node (node (node (node (lf 1204359) (lf 878307492936286266) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 123157785575482) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 972885284470063172) (lf 999912930287337614) (lf 999912930287337614)) (lf 1130536563082215610)) (node (node (lf 112710479093899) (lf 1080973871396290576) (lf 112710479093899) (lf 112710479093899)) (node (lf 29140480991253) (lf 1117012562409111636) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950553) (lf 909804095509299212) (lf 16711950553) (lf 16711950553)) (lf 3195173)) (node (node (lf 1237127) (lf 837769590141796392) (lf 1237127) (lf 1237127)) (node (lf 68723839311917) (lf 1004413777510744084) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892547) (lf 972867685371543588) (lf 1892547) (lf 1892547)) (lf 3227987)) (node (node (lf 1826977) (lf 9150395804158429397038) (lf 1826977) (lf 1826977)) (node (lf 8486430125394151096454) (lf 1004406082405629994) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943823) (lf 107757508788280) (lf 16040943823) (lf 16040943823)) (lf 837759151358033948))) (node (node (node (lf 1220741) (lf 981891934036115520) (lf 1220741) (lf 1220741)) (node (lf 33538124898341) (lf 8043744292016778559552) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020456222141603906) (lf 945866978798223434) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2105567)) (node (node (lf 9731956875) (lf 85770228826140) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 115461539487826) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 8117477196528920117260) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440943)) (node (node (lf 1269787) (lf 1117010363385823272) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 860290893927120932) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 8560235096289913225252) (lf 15638257863) (lf 15638257863)) (lf 3309923)) (node (node (lf 12953329821) (lf 918844287226576948) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385855918146) (lf 1004413779524010034) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7718199347) (lf 7305793462074738245692) (lf 7718199347) (lf 7718199347)) (lf 100066497314856))) (node (node (node (lf 13355835527) (lf 13423370364) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 123159665246294) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 1004421478253002834) (lf 51132995624981) (lf 51132995624981)) (lf 8658034753)) (node (node (lf 1187981) (lf 1080973872201596956) (lf 1187981) (lf 1187981)) (node (lf 35737953542185) (lf 882782499154460684) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709890977949) (lf 81369229623316) (lf 123709890977949) (lf 123709890977949)) (lf 3350935)) (node (node (lf 51131384569877) (lf 98961684070444) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 1004423674189283364) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 8560235097389424853030) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3539321)) (node (node (lf 1351717) (lf 9150566944242804670516) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 12818448440) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147479) (lf 1044942872669454404) (lf 8121147479) (lf 8121147479)) (lf 107215269134380))) (node (node (node (lf 11476770955) (lf 117660831416406) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 1080987069562355788) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061472918) (lf 8117306059743079727116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293453)) (node (node (lf 7748434236364146507923) (lf 95660598984744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 860277698713649172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 747687703466000420) (lf 1827023) (lf 1827023)) (lf 3227975)) (node (node (lf 8117288054694580748428) (lf 136352864600108) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 112163408068740) (lf 1004413778718703654) (lf 112163408068740) (lf 112163408068740)) (node (lf 16846250155) (lf 882803388063350834) (lf 16846250155) (lf 16846250155)) (lf 783715955024183312)) (node (node (lf 56628540153895) (lf 9150503894947532996662) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 972882535489667132) (lf 112713566560397) (lf 112713566560397)) (lf 13872528070710259286072) (lf 95668451377198))))) (node (node (node (node (node (lf 155653) (lf 1116999922052169780) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 1008923976489680950) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758931085) (lf 891820491177246788) (lf 13758931085) (lf 13758931085)) (lf 16712016089)) (node (node (lf 13624369291) (lf 15033720956) (lf 13624369291) (lf 13624369291)) (node (lf 6863008549520194945170) (lf 8043744299713359953998) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1549304248486510676) (lf 8560036924712169029644) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3522833)) (node (node (lf 10182981059645083369476) (lf 13422133288) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738222026781) (lf 860280997248581652) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564909216) (lf 8117333094534983532580) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244363)) (node (node (lf 270363) (lf 123159127375916) (lf 270363) (lf 270363)) (node (lf 12027664488512300269574) (lf 1004418176765280294) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16108044492) (lf 7305793456577180106802) (lf 16108044492) (lf 16108044492)) (lf 878307490117713936))) (node (node (node (lf 1597579) (lf 123157785894970) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 1117002671636545600) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535523155985) (lf 1044957722250641476) (lf 44535523155985) (lf 44535523155985)) (lf 1711436586065559612)) (node (node (lf 7526974222789667537028) (lf 1080987065535823888) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915996995733) (lf 981902374833176662) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584825608357357961290) (lf 7305757406889440149516) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162407)) (node (node (lf 12282159239) (lf 1116998268757737512) (lf 12282159239) (lf 12282159239)) (node (lf 106115557187765) (lf 1004421474092253204) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990851) (lf 7453331372673524531236) (lf 1990851) (lf 1990851)) (lf 3277145)) (node (node (lf 1237135) (lf 1008923975952810030) (lf 1237135) (lf 1237135)) (node (lf 128107668906183) (lf 1004418177033715754) (lf 128107668906183) (lf 128107668906183)) (node (lf 8855513644349823500462) (lf 972886377069330488) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107212853379100))) (node (node (node (lf 13221601413) (lf 1116999922857476160) (lf 13221601413) (lf 13221601413)) (node (lf 1351112876580225036) (lf 123158994157644) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 120410953375891) (lf 1004423676739420234) (lf 120410953375891) (lf 120410953375891)) (lf 2056383)) (node (node (lf 13892706443) (lf 819740899725983772) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 1004392886252634124) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 738671708118220820) (lf 68725718605909) (lf 68725718605909)) (lf 3277107)) (node (node (lf 10537361547) (lf 15033401384) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 1004411579561197604) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 8560054953404329705510) (lf 16577781927) (lf 16577781927)) (lf 3342697)) (node (node (lf 12953329809) (lf 123158725558324) (lf 12953329809) (lf 12953329809)) (node (lf 120410416455883) (lf 972882534818578482) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880275) (lf 7453376421863937851452) (lf 16577880275) (lf 16577880275)) (lf 119857706909736))) (node (node (node (lf 1646727) (lf 123159128072270) (lf 1646727) (lf 1646727)) (node (lf 12886327440) (lf 136354475868280) (lf 12886327440) (lf 12886327440)) (node (lf 51132995510293) (lf 1044957723592818776) (lf 51132995510293) (lf 51132995510293)) (lf 17248952545)) (node (node (lf 5570207763) (lf 7896134290838605381660) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 1004413776973873164) (lf 1531963) (lf 1531963)) (node (lf 123160135155868) (lf 7305757411287486660628) (lf 123160135155868) (lf 123160135155868)) (lf 3506497)) (node (node (lf 103914386186389) (lf 123157516566572) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 860285396503117862) (lf 1663171) (lf 1663171)) (node (lf 131957033582792) (lf 846770192461004842) (lf 131957033582792) (lf 131957033582792)) (lf 3416479)) (node (node (lf 88255274414894044227608610) (lf 7084387493895012302902) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535388921869) (lf 122610042732600) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130775) (lf 8117540278809540624454) (lf 16712130775) (lf 16712130775)) (lf 10939760684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109963377926198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 864793391358541882) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523139655) (lf 1004413780731969604) (lf 44535523139655) (lf 44535523139655)) (lf 8389615675)) (node (node (lf 24740957921293) (lf 123154966315024) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273685835922) (lf 1008926177123582030) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136904298930391) (lf 8117333081340843999244) (lf 136904298930391) (lf 136904298930391)) (lf 3326229)) (node (node (lf 12147925139) (lf 136347495268392) (lf 12147925139) (lf 12147925139)) (node (lf 33539064438813) (lf 122605479067668) (lf 33539064438813) (lf 33539064438813)) (node (lf 827459) (lf 7305712384087305895972) (lf 827459) (lf 827459)) (lf 3490125)) (node (node (lf 778267) (lf 123159932780588) (lf 778267) (lf 778267)) (node (lf 118211393167559) (lf 990896932522786854) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 7453376416366379712562) (lf 7584211023) (lf 7584211023)) (lf 1080971122617221136))) (node (node (node (lf 1409392645) (lf 109964250579008) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 1008918479602548800) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271052884082704) (lf 1004418178912763974) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 1056863)) (node (node (lf 918820095555379332) (lf 1116978477548240924) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12148170901) (lf 1117015867520909402) (lf 12148170901) (lf 12148170901)) (node (lf 138003542139091) (lf 8560136003903971360780) (lf 138003542139091) (lf 138003542139091)) (lf 3244331)) (node (node (lf 14563860629) (lf 136352864600104) (lf 14563860629) (lf 14563860629)) (node (lf 864795044787683484) (lf 1004393987374891044) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7047258149) (lf 7453367401470543560740) (lf 7047258149) (lf 7047258149)) (lf 3539291)) (node (node (lf 1826959) (lf 819754093865517108) (lf 1826959) (lf 1826959)) (node (lf 14564270277) (lf 1044957720505810986) (lf 14564270277) (lf 14564270277)) (node (lf 1657395039200723024) (lf 127550328799288) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 123158389817372))) (node (node (node (lf 1105927) (lf 113263121031246) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 123159128375374) (lf 11745452199) (lf 11745452199)) (node (lf 1089988771729391762) (lf 118753631862864) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1958079)) (node (node (lf 7600842263877932630150) (lf 837755300919853084) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1107989974220062870) (lf 1004396184787566604) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718605853) (lf 6567806583544469602324) (lf 68725718605853) (lf 68725718605853)) (lf 3424567)) (node (node (lf 14698111123) (lf 819750793317302316) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 90166329475108) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642341) (lf 91264834273318) (lf 66528037642341) (lf 66528037642341)) (lf 3482023)) (node (node (lf 319523) (lf 9150503893848021368884) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 122608163455032) (lf 129207314800843) (lf 129207314800843)) (node (lf 16309182643) (lf 8117513251714218213436) (lf 16309182643) (lf 16309182643)) (lf 10939760680))) (node (node (node (lf 109960827551876) (lf 15033983060) (lf 109960827551876) (lf 109960827551876)) (node (lf 16107700368) (lf 927853679062138956) (lf 16107700368) (lf 16107700368)) (node (lf 119311441748167) (lf 6272631652368769122316) (lf 119311441748167) (lf 119311441748167)) (lf 3162371)) (node (node (lf 12013707411) (lf 981870486714220572) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 1004418175020449804) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 8117450179329202356244) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 121506840682645) (lf 123158187737132) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953868503918561476612) (lf 860290894061338662) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1958123) (lf 7231970447087142141994) (lf 1958123) (lf 1958123)) (lf 3539325)) (node (node (lf 12080947362) (lf 7527136373262611120182) (lf 12080947362) (lf 12080947362)) (node (lf 51132727140421) (lf 882810542942093372) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577781975) (lf 8117540281008563880010) (lf 16577781975) (lf 16577781975)) (lf 878307492130979886)))) (node (node (node (node (lf 1335429) (lf 123158390030390) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 123157785247802) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717199) (lf 945863686705791044) (lf 131405532717199) (lf 131405532717199)) (lf 16846250203)) (node (node (lf 81000834017446539126980612) (lf 9150395787665754980368) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579221) (lf 123159664312404) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711885015) (lf 7748434228663000907788) (lf 16711885015) (lf 16711885015)) (lf 3522845)) (node (node (lf 810733704834072708) (lf 864790088797028392) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738221977629) (lf 1004410478975811604) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 846766893926121508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244369)) (node (node (lf 1319063) (lf 6715425586424339398702) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 1004400584847409194) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 972880879511109688) (lf 16175194343) (lf 16175194343)) (lf 783715955829489692))) (node (node (node (lf 4630683653) (lf 107215269298240) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981793255562) (lf 1008919579114192960) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63228026200147) (lf 111063492853834) (lf 63228026200147) (lf 63228026200147)) (lf 2105595)) (node (node (lf 5301723147) (lf 109961632120860) (lf 5301723147) (lf 5301723147)) (node (lf 12148056213) (lf 12818571320) (lf 12148056213) (lf 12148056213)) (node (lf 138003407790235) (lf 8560172032700990390284) (lf 138003407790235) (lf 138003407790235)) (lf 3457325)) (node (node (lf 1777813) (lf 123159127375912) (lf 1777813) (lf 1777813)) (node (lf 103916332548252) (lf 1004400584444756004) (lf 103916332548252) (lf 103916332548252)) (node (lf 7047274535) (lf 909817290051633188) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 4362346513) (lf 864790090139303988) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 882810542271004722) (lf 1663051) (lf 1663051)) (node (lf 1974505) (lf 990910671452045368) (lf 1974505) (lf 1974505)) (lf 10939105320))) (node (node (node (lf 1368199) (lf 15034024131) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 136352864600148) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369477) (lf 127550328922192) (lf 48933972369477) (lf 48933972369477)) (lf 8658067569)) (node (node (lf 1225023081257508878) (lf 927851484870721564) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 35737953558569) (lf 122604942196748) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718491165) (lf 801722102901522452) (lf 68725718491165) (lf 68725718491165)) (lf 3391803)) (node (node (lf 1286173) (lf 837768490630152236) (lf 1286173) (lf 1286173)) (node (lf 17248559293) (lf 972882533879054372) (lf 17248559293) (lf 17248559293)) (node (lf 13282160193960349040680) (lf 882796791798988838) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375481)) (node (node (lf 1368227) (lf 1008923976355463220) (lf 1368227) (lf 1368227)) (node (lf 8634058124478226456770) (lf 122608834625592) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16644980916) (lf 945863679390908484) (lf 16644980916) (lf 16644980916)) (lf 102265520603180))) (node (node (node (lf 5033517067) (lf 123159664943190) (lf 5033517067) (lf 5033517067)) (node (lf 63225878470707) (lf 123158993207372) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061571270) (lf 7231862344203410636812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293443)) (node (node (lf 12013756563) (lf 1008926173768138780) (lf 12013756563) (lf 12013756563)) (node (lf 138001260044443) (lf 1004423672578670604) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843423) (lf 747687701855387684) (lf 1843423) (lf 1843423)) (lf 3342661)) (node (node (lf 121508719730837) (lf 117661166649388) (lf 121508719730837) (lf 121508719730837)) (node (lf 112713432342661) (lf 891817740720455718) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040943819) (lf 990885382684540970) (lf 16040943819) (lf 16040943819)) (lf 95668450910254)) (node (node (lf 1368103) (lf 123158725574710) (lf 1368103) (lf 1368103)) (node (lf 12249052440094493458444) (lf 103360469008444) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 66527500640313) (lf 123156980588590)))) (node (node (node (node (lf 1335431) (lf 918836589504331834) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 918844288031883328) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998050958) (lf 1004421477313478724) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1711438235534573660)) (node (node (lf 86321394720901) (lf 1008918476381323280) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538930286629) (lf 131956428636244) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885001) (lf 76971183112204) (lf 16711885001) (lf 16711885001)) (lf 3227941)) (node (node (lf 1499287) (lf 109963377033256) (lf 1499287) (lf 1499287)) (node (lf 68723839311901) (lf 81370236452884) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 990882084149461028) (lf 1892515) (lf 1892515)) (lf 3277139)) (node (node (lf 1269911) (lf 819750795330633774) (lf 1269911) (lf 1269911)) (node (lf 8486466154191170060422) (lf 882810541734133802) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 945863679390810168) (lf 16040943791) (lf 16040943791)) (lf 878304192388087836))) (node (node (node (lf 1351813) (lf 123158188548160) (lf 1351813) (lf 1351813)) (node (lf 24741897609229) (lf 1008923977160769600) (lf 24741897609229) (lf 24741897609229)) (node (lf 102157552558725185994768402) (lf 1004418179181199434) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2105535)) (node (node (lf 9731956871) (lf 6641611578635998052380) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796951) (lf 120959097626716) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029609626) (lf 8560199054298754662412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457327)) (node (node (lf 3959660571) (lf 123159932780584) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 1004406082002976804) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 8560262117887677497380) (lf 15638257831) (lf 15638257831)) (lf 3342691)) (node (node (lf 15100813469) (lf 927851486481334324) (lf 15100813469) (lf 15100813469)) (node (lf 99739700883462732043010058) (lf 97862910869554) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023667) (lf 7453367414664683094076) (lf 2023667) (lf 2023667)) (lf 102265520603176))) (node (node (node (lf 11208417415) (lf 112155823800355) (lf 11208417415) (lf 11208417415)) (node (lf 12953444497) (lf 1117010368754810966) (lf 12953444497) (lf 12953444497)) (node (lf 46734814781461) (lf 1004423677276291154) (lf 46734814781461) (lf 46734814781461)) (lf 8657969217)) (node (node (lf 10805715085) (lf 109961632776220) (lf 10805715085) (lf 10805715085)) (node (lf 66524279119913) (lf 1004410478438940684) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733389981) (lf 945837291111645204) (lf 121510733389981) (lf 121510733389981)) (lf 3375425)) (node (node (lf 51131384569869) (lf 123157382332460) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 1044940127917113380) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 8117540261217354580006) (lf 136905372803303) (lf 136905372803303)) (lf 3187075)) (node (node (lf 29140078370853) (lf 1117015864970772532) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478159274122) (lf 6375997496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147447) (lf 8117513256112264724548) (lf 8121147447) (lf 8121147447)) (lf 117660831105068))) (node (node (node (lf 13624254603) (lf 123159933378650) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 123158993535052) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 8560027917512914272268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326221)) (node (node (lf 1220629) (lf 98959536521256) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 1004392886789505044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564942040) (lf 7969741127546529169444) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260743)) (node (node (lf 8117414157133615939732) (lf 13422788652) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 105014501179430) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 97861904039986) (lf 15772246187) (lf 15772246187)) (lf 810737552788455440)) (node (node (lf 30239724199943) (lf 7896134305132256542774) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832738507) (lf 1004421476776607804) (lf 14832738507) (lf 14832738507)) (lf 16712130793) (lf 819754099167117364))))) (node (node (node (node (node (lf 90119) (lf 837769597188259894) (lf 90119) (lf 90119)) (node (lf 127005338427527) (lf 1008926175512969270) (lf 127005338427527) (lf 127005338427527)) (node (lf 14832738445) (lf 1004411581708681284) (lf 14832738445) (lf 14832738445)) (lf 1153058410315186392)) (node (node (lf 13624500363) (lf 15033983100) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273753084066) (lf 1008923978100293710) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 189124053770326) (lf 6567806579146423091212) (lf 189124053770326) (lf 189124053770326)) (lf 3178773)) (node (node (lf 83418980840616371454885892) (lf 113254932512808) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311931) (lf 1004396185324437524) (lf 68723839311931) (lf 68723839311931)) (node (lf 843877) (lf 8560054952304818077732) (lf 843877) (lf 843877)) (lf 3260747)) (node (node (lf 270351) (lf 15033073708) (lf 270351) (lf 270351)) (node (lf 12027736546106338197510) (lf 972882534013272102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1917132) (lf 882803388868755506) (lf 1917132) (lf 1917132)) (lf 109964250185744))) (node (node (node (lf 1597587) (lf 123158390063162) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 109964048695360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434513) (lf 1004413780866187334) (lf 62127843434513) (lf 62127843434513)) (lf 1711438235534327868)) (node (node (lf 918813498284261508) (lf 123154967003152) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12685058227) (lf 1080987070233444438) (lf 12685058227) (lf 12685058227)) (node (lf 104576584825608357357961242) (lf 846753701128798220) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211559)) (node (node (lf 14429642887) (lf 112163608428584) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187741) (lf 1004423673115541524) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990819) (lf 846766895268331556) (lf 1990819) (lf 1990819)) (lf 3391835)) (node (node (lf 1564823) (lf 1008926174976098350) (lf 1564823) (lf 1564823)) (node (lf 14564270279) (lf 972882534281707562) (lf 14564270279) (lf 14564270279)) (node (lf 1974385) (lf 111056043720760) (lf 1974385) (lf 1974385)) (lf 963877533110681628))) (node (node (node (lf 11074183301) (lf 105564056027200) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 113263120121934) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 1044957722653294666) (lf 133605092909203) (lf 133605092909203)) (lf 2023663)) (node (node (lf 11745222791) (lf 7084387479601361141788) (lf 11745222791) (lf 11745222791)) (node (lf 855784546461073558) (lf 860278797688422412) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 51133398294557) (lf 8560027921910960783380) (lf 51133398294557) (lf 51133398294557)) (lf 3309875)) (node (node (lf 12550643867) (lf 1117024657037197352) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 909832139095752740) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 7748434242956652068902) (lf 15503777959) (lf 15503777959)) (lf 3285391)) (node (node (lf 15100813457) (lf 1117002670831239220) (lf 15100813457) (lf 15100813457)) (node (lf 129206509478091) (lf 1004421476105519154) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880243) (lf 7748542341442337062972) (lf 16577880243) (lf 16577880243)) (lf 15033720872))) (node (node (node (lf 1187973) (lf 123159128334414) (lf 1187973) (lf 1187973)) (node (lf 16107700398) (lf 15034024060) (lf 16107700398) (lf 16107700398)) (node (lf 1761367) (lf 1044957723861254236) (lf 1761367) (lf 1761367)) (lf 17248952513)) (node (node (lf 5570453523) (lf 8043708243428550230044) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 76972189941772) (lf 33539064487979) (lf 33539064487979)) (node (lf 1008927827197264028) (lf 7748479269057321205780) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3522881)) (node (node (lf 121506572230805) (lf 109963645501484) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 1004400584578973734) (lf 1728707) (lf 1728707)) (node (lf 136355080093896) (lf 93463857528874) (lf 136355080093896) (lf 136355080093896)) (lf 3441021)) (node (node (lf 88255274378863047984037892) (lf 837769591886659638) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132458688581) (lf 122610311200824) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712130743) (lf 972888576092667978) (lf 16712130743) (lf 16712130743)) (lf 810743601377476654)))) (node (node (node (node (lf 1106053) (lf 109964250497078) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 1080973874214862906) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644900102929465358) (lf 107757508788287) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8255135803)) (node (node (lf 42333143965709) (lf 1116971880478474256) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 981897976786665550) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 801717703244398604) (lf 15101272279) (lf 15101272279)) (lf 3391773)) (node (node (lf 10537312389) (lf 8321859624) (lf 10537312389) (lf 10537312389)) (node (lf 68723570860077) (lf 846758100181942292) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 7453286336677250744356) (lf 876647) (lf 876647)) (lf 3359055)) (node (node (lf 778255) (lf 131956428636204) (lf 778255) (lf 778255)) (node (lf 127007486189767) (lf 1004423674323501094) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584210991) (lf 882808885621522488) (lf 7584210991) (lf 7584210991)) (lf 89619862355984))) (node (node (node (lf 2483134469) (lf 918841539252813888) (lf 2483134469) (lf 2483134469)) (node (lf 129204361715851) (lf 9150503900445091135552) (lf 129204361715851) (lf 129204361715851)) (node (lf 1728595) (lf 1004421477447696454) (lf 1728595) (lf 1728595)) (lf 1007711)) (node (node (lf 1171471) (lf 810733698323677212) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 123159933059162) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733439131) (lf 7453367388276404027404) (lf 121510733439131) (lf 121510733439131)) (lf 3260715)) (node (node (lf 1777815) (lf 123158993141800) (lf 1777815) (lf 1777815)) (node (lf 105565801365684) (lf 860280998322323492) (lf 105565801365684) (lf 105565801365684)) (node (lf 6778560549) (lf 882795692287361060) (lf 6778560549) (lf 6778560549)) (lf 3195229)) (node (node (lf 8191210140627507527822) (lf 837768492375031860) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638012101) (lf 122607492333618) (lf 15638012101) (lf 15638012101)) (node (lf 13577380161132323209296) (lf 972892974139195448) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 1080953531236483100))) (node (node (node (lf 4765048839) (lf 13423370324) (lf 4765048839) (lf 4765048839)) (node (lf 11745452175) (lf 117661166649428) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970752647314) (lf 122610042732624) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 9445859000902036996286)) (node (node (lf 1187857) (lf 900825489059872796) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 860285394758287372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556749) (lf 801722101290909716) (lf 68725718556749) (lf 68725718556749)) (lf 3211577)) (node (node (lf 12550627467) (lf 837765192095219756) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 122606553006116) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642281) (lf 972868784883171366) (lf 66528037642281) (lf 66528037642281)) (lf 3506545)) (node (node (lf 352291) (lf 9150512901047276126260) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 107764957872184) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712097973) (lf 909834882237677636) (lf 16712097973) (lf 16712097973)) (lf 95668450738220))) (node (node (node (lf 1138699) (lf 136352529055828) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 1008919579919499340) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 6567779557548658819084) (lf 135804250415303) (lf 135804250415303)) (lf 3187075)) (node (node (lf 14161191059) (lf 123155771981852) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393267) (lf 972882532268441612) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 8117513229723985657876) (lf 778331) (lf 778331)) (lf 3227973)) (node (node (lf 121506840682637) (lf 112163608428588) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940561512599404548) (lf 1004406082137194534) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2056427) (lf 8117414162626811232298) (lf 2056427) (lf 2056427)) (lf 3359103)) (node (node (lf 11074289796) (lf 864791189650931766) (lf 11074289796) (lf 11074289796)) (node (lf 44535388872717) (lf 1004410481660166204) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781943) (lf 972892974139195472) (lf 16577781943) (lf 16577781943)) (lf 109962841055278)))) (node (node (node (node (lf 1597573) (lf 100066497888310) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 8043744288718243676218) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532684431) (lf 945863680263340100) (lf 131405532684431) (lf 131405532684431)) (lf 16846250171)) (node (node (lf 81000834017453136196747268) (lf 109960827142160) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538661834789) (lf 1117010363385823316) (lf 33538661834789) (lf 33538661834789)) (node (lf 136904298930377) (lf 846753699786588172) (lf 136904298930377) (lf 136904298930377)) (lf 3408159)) (node (node (lf 5838921751) (lf 109963242799144) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311925) (lf 1004411578487455764) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 882795691481956388) (lf 1925351) (lf 1925351)) (lf 3162451)) (node (node (lf 1319055) (lf 6862999539014284247086) (lf 1319055) (lf 1319055)) (node (lf 127007486173319) (lf 122606955462698) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194319) (lf 1044938474622779448) (lf 16175194319) (lf 16175194319)) (lf 810737553593761820))) (node (node (node (lf 4630814725) (lf 963877535526600768) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578863022218) (lf 123158187900992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63228026216531) (lf 111057050402890) (lf 63228026216531) (lf 63228026216531)) (lf 2105591)) (node (node (lf 5301723143) (lf 123155771654172) (lf 5301723143) (lf 5301723143)) (node (lf 846776247694688404) (lf 105015977697340) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9224371956933029675210) (lf 891789697402585100) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359023)) (node (node (lf 1777825) (lf 15033073704) (lf 1777825) (lf 1777825)) (node (lf 105565801316508) (lf 105014366765092) (lf 105565801316508) (lf 105565801316508)) (node (lf 6912794663) (lf 990882084149657636) (lf 6912794663) (lf 6912794663)) (lf 3514795)) (node (node (lf 1319069) (lf 1008911881727377460) (lf 1319069) (lf 1319069)) (node (lf 50033081294923) (lf 1004410480989077554) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105585) (lf 1044953867785797688) (lf 2105585) (lf 2105585)) (lf 95668450738216))) (node (node (node (lf 1630343) (lf 131954818703472) (lf 1630343) (lf 1630343)) (node (lf 16040452239) (lf 13422788692) (lf 16040452239) (lf 16040452239)) (node (lf 48933972369429) (lf 127558314950736) (lf 48933972369429) (lf 48933972369429)) (lf 8658067521)) (node (node (lf 9731956877) (lf 981894680399265820) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023607) (lf 860290892316508172) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839352759550854397980) (lf 7748434233061047418900) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3473723)) (node (node (lf 33537050976269) (lf 864790088797028396) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 1004421475165995044) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196222757368004648) (lf 8560172046994641551398) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424633)) (node (node (lf 1400995) (lf 9150548929844295155764) (lf 1400995) (lf 1400995)) (node (lf 8043708269824413548682) (lf 111063492804664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1982644) (lf 972885277557784644) (lf 1982644) (lf 1982644)) (lf 102259078152236))) (node (node (node (lf 9597722763) (lf 123159665205334) (lf 9597722763) (lf 9597722763)) (node (lf 92484965266054652776169490) (lf 1008923977966075980) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8191327264458147414166) (lf 7453223273088327909388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3318163)) (node (node (lf 14161240211) (lf 1080987066341130268) (lf 14161240211) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 1044940126306500620) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 6936723459416915230756) (lf 1827035) (lf 1827035)) (lf 3162439)) (node (node (lf 121508719730829) (lf 15034023980) (lf 121508719730829) (lf 121508719730829)) (node (lf 112163609419970) (lf 1004411579695415334) (lf 112163609419970) (lf 112163609419970)) (node (lf 16040943787) (lf 1044928579018293290) (lf 16040943787) (lf 16040943787)) (lf 734172510832263184)) (node (node (lf 30239724216359) (lf 1117002670965456950) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793849541) (lf 122608163618876) (lf 121509793849541) (lf 121509793849541)) (lf 13872528070710259417176) (lf 123158389964846)))) (node (node (node (node (lf 1597575) (lf 927843788759089210) (lf 1597575) (lf 1597575)) (node (lf 32438613270539) (lf 109964048367680) (lf 32438613270539) (lf 32438613270539)) (node (lf 1071978770998018190) (lf 990899676537126980) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1711438235534573628)) (node (node (lf 112710479126669) (lf 1008919575892967440) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538930286613) (lf 15033401428) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117015867454570696) (lf 972854491232010252) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3260709)) (node (node (lf 1761431) (lf 918834384642424872) (lf 1761431) (lf 1761431)) (node (lf 68723570810925) (lf 122605479264276) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 1044925280483213348) (lf 1990891) (lf 1990891)) (lf 3342675)) (node (node (lf 1269903) (lf 1008906383766503470) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 1004410480452206634) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 972885277557686328) (lf 16040911055) (lf 16040911055)) (lf 864780749122306076))) (node (node (node (lf 1613957) (lf 123158390112320) (lf 1613957) (lf 1613957)) (node (lf 33538124898317) (lf 1008926176184057920) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438002440724053245970) (lf 972888583004946506) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2056439)) (node (node (lf 11745239183) (lf 6715425576528734748700) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 860268902083624972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 990868890010124300) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162419)) (node (node (lf 6107144219) (lf 1117012562409111592) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 882810541331480612) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 8560280132286187012132) (lf 16040911047) (lf 16040911047)) (lf 3178857)) (node (node (lf 1319057) (lf 109963243061300) (lf 1319057) (lf 1319057)) (node (lf 99740291179273090748661770) (lf 122607492530226) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056435) (lf 882808886426894396) (lf 2056435) (lf 2056435)) (lf 105564055535656))) (node (node (node (lf 13355901063) (lf 123158993854540) (lf 13355901063) (lf 13355901063)) (node (lf 16174817455) (lf 123159933681754) (lf 16174817455) (lf 16174817455)) (node (lf 51133264076869) (lf 1044957723190165586) (lf 51133264076869) (lf 51133264076869)) (lf 17249018097)) (node (node (lf 1319057) (lf 7896125283639350624284) (lf 1319057) (lf 1319057)) (node (lf 66524816023593) (lf 891817738975625228) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709890863261) (lf 972858889278521364) (lf 123709890863261) (lf 123709890863261)) (lf 3408193)) (node (node (lf 85837127663781805736280084) (lf 1116991671687872556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 1044957720103157796) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 8560262118987189125158) (lf 136904835915977) (lf 136904835915977)) (lf 3219847)) (node (node (lf 24741763391493) (lf 123157382922292) (lf 24741763391493) (lf 24741763391493)) (node (lf 1679437) (lf 14965932088) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 909835981749305414) (lf 7986667575) (lf 7986667575)) (lf 119857706909740))) (node (node (node (lf 11476787339) (lf 123159933640794) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319406406267060242) (lf 963883575726997582) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1777753) (lf 6272640659568023879692) (lf 1777753) (lf 1777753)) (lf 3375377)) (node (node (lf 46732801187861) (lf 100059182366760) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 860278798225293332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976714764448) (lf 8117315080136474017828) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293511)) (node (node (lf 8117414157133615939724) (lf 963882476215304236) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630687948871) (lf 91265841102886) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175161549) (lf 945853783786061874) (lf 16175161549) (lf 16175161549)) (lf 819744752043212816)) (node (node (lf 56628540203047) (lf 8043708257722201391158) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980237) (lf 990895278490615868) (lf 13758980237) (lf 13758980237)) (lf 16712130777) (lf 837768497676632116))))))
set_option maxRecDepth 524288 in
private def p22095 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9e37486e68d0b1ba434246938e6e1a4a386c7370e191b6e39b872a8d071cdc34146a38db61a8a33ec6db0cf91b2636d86c8801b1cd4006467b8e6a19ea388c74d0e211af63a686bc8d6b1d3435a473d8eca1d8a393c7650e4d1b563b286d48e731dc439c470f8ee21c3a369c7710da51cce3a387328e4b1d1c39246d18e8e1b42398c7530e611c563a987148e0b1d4c38246798ea619e2391c75f0e451c4e3af87128d9f1d7c36745158eba1452336c75d0cd91c5e3ae87168c671dcc31947398ede18ca28ac7390a291cee39e85148ceb1cec28a400d8cea0032336c66d00190ba619d82e885d70cec17544a789de129a1dec35d07790f061ae83c087770d741dd444186be1102677c46319dd39ee0eb8e9e8e830d843a0437986c20de2282c4f50a0939d60ea8e7486f70d841bd4e5f89f2397a379c3671cf5081e2b586f2818f031c10346b786ca1ada723c5cd1c8d38f61b28e3c9c8b0d947224e3186b638c212dc34704b507b60e981ec884313ec210423183ae08c211ac1d7046908ce0eb8232896f13dc25b437786c20dda1eec36507b90f5e1b283d687ab0d941ea441b89f6106a20cc4fb0831107e27d841e85930d1416442cd868a0b32167c345059d11261b3844885ff0d0c17f42f986860be217bc34305ed083e0ea820e84170754105421183aa084211bc1d7046d0a160ec828485130764144445186ce1142225c367089508260ea8208873b0d8c1ce447d89f211f223dc4f908f511e627c8478858f0d1416342cb868a0b2a146c1d905190a1e0ec828685170764145423983ae08e21cfc363073d0e6e1b1839a87330d8c1cc43d986ca0f621edc36507b5113e1b3844e88eb13e423a447789f211da1abc34106ad140627a85009c17165c70544bf89ee12fa25dc4f7097512e627b84b8897b13dc25e44ff89ea13fa27ec4f509f9140e27a85029d3b0d8c74e4e9389263a4a739c3671ce5399e0eb8e668097074c0254e23868a388a727c0491c291a5e13d8e4f020d064634b81909d5b00d41b84eab820e396c1b84ea981ca3a0a753c5630a32174a3acc4c513a51b363ac86cc9d4b18644ed4ea38636257a750c0e31d053a7e127807f04693a760308547073d3a6e06380c300510dc61ac83709d33005c0f74e978a36007c1064e95868a179c08e82ca889b0d9c2264e93823e3a02748c151017606ba34ac6e90d293a3e0a0860f0862129a1bcc03f06f13a3627c84f5093d3a2e29e85668b2b16542c985289d130d1408e82c68eaf1d643ab4e878a7a158a742c24d04653a0e1ac8035020a396c1b8444d8b9a1132740c4f90bda0e4423d4e7f8386126409c444d81f211321bdc04506f50bee1a182fa9cfb06dc0ce817c9cf703bc2274e799ce239d273bcb5b16a6114c5ab4e7580aa083a739c4f709f21122738c5450a82193a13dc1d104f539be1b380ef089939b61b3844c9c03192c3248e009cd7047416642fd86860bf2734c14702fd399e2be8087046d39962958556844b073c03882248b4316842ce852886db0d641b64e63839e01c411445058cca14126e8c3f107de0f946e84e618c7e18d43034e5f823e11e272ec3430b7e170c17f467786ba15ac33b86f3839e01d4114404383a6010a0f8c7350de5012e02581f08d17387408241f38e6a1a2a021c04303e5396e37a868d8db61a3272cc04b03dd395e0de86430c6a137c2814e558a2e146430d4e0d8a8e3832103c6450c82081c12d4e53868219a40e483569ca319a4281474b8b1e0cfc05882488b5b16b43b187650e95392e0e982b51c95393e35f86869c9b0d8c27d84f9073d39263348e48844f01d411346bf8eba1afa725c04703e1392627a81c90a09391e07c8450857f0cf415f46b780fa0f5a347c7710d6d02b63b2868e815302a400880ac841b07541064e4580fa0f62706c1d51c19390e0c580d29c8304fc2544e3f8b1e07dc125441d89f6032c20e4e3d80fa0f6a71dc5710b0938e602181ee9c6f13dc1a186190c9d060e2de85290bc617520c0c1810326060a71ac0e3020d38ce29681e89c6314dc02783889c5f03b40208171022938b633786ea9c570f846d54e298072036c0534e27836e04e2712c247019e169c1344e238be204a416547018e021d743754e21803200440364403826204ac0d7437b88060dea70fc1071c3b1a7c344c7470d111d562fe86010c9d1b2e36587710ea9386e27a85049c330d942be808707b10eae1b083ab06f103ae03d824d046903a607580e9035d10762d1841c9c0707641568e029c2f13ec20e46ff8e6a1bfa37bc75d0e0119be33786f69c2b0d841bd46ab8eba1aaa709c6f90e051c7608f81ae8ce719cc38e4e118a660e1a3a0c40106f519c633887408d8b19cc36246f98ce21be2384c7050ea61c6a361c36106f119de1df86770d611a9e3af86a68cef19dc38441ef83a607ba352c75d0d491ab636187530d59383e0e981f28d0314d42ab41278e9a1a02092c123024e00a2090c125024200a208dc11b023200a21fac09107e93836030820e9c1713dc1e2841c9c131b4c3b88760869f0ce41a74e07811a0342702ce0508a6117c6ce4e059b3e11646d74e0381da170c1444e0182ce05b40d74dff832e067c0bf41e78396079a6fec63d0c6a051c17d4dfb884629326fcc05900ba06ba6fbc041022933be22a845f19dd37d61ac846306d9) (ReplayFast.packedGroup 6 0x2f40144ed58cc23b5276dc14502863b66033806300510ba609e860d05d107260e487349dab06f428042c1838e386a08bc5df022e0b02762c323043a3bda75fc52f06e13af618887469d67399c0eb84bf0106053411b852100513a96094847c81ef03dc07981ae9d47051c19481788993195c30584c91d913a461a18147035d395e0a382fc879305241e484bc9c87168c065841e857f045c15f4e118606087476d49e385d60d3c36a86de93c301ec4ee44a7894e0dba4eec5730469091610e8303048a1acc35a868f0dc60924315834e93b700e405149d781da0a124e9c12908f5273e08f847a939b0d9c1b284b8938f170c2e949b9828e05f215fc5df057d266e1e2899a936305340d7499b8c6a18e425e8895833e385a402cedd02c11d1e09e860d1dbe0582372c04101451ac608f87628cef067c25e466b8cfa1bd2328c00d0d61129e2ab84a58ce21bb209dc677094a04ec4ee83f5837a3bca09dc13b094a19dc4ee81bd0a06278c334899a8277278409d8ed9112904ee252867707ea19ac4028429084e27344ee89c7139e06f472b850309fe278c3288669091626e44eb89d3036a0d3c37286db1d76276c3058431098a373425387471c8e04ec17d89b0894b3a4444a8ea3094a38444f144a593c6277474888950cee390c4e681b91d46098c4dc86571d4a273c06085971c2e0ed433284a51c36123c4eb4ea5938e277426d850513b6122c1db8ebe9d47390c2c44e919c86273433b83f5085227844ee89c7037a12642824e438cee137c4ee4e1184c6266e75189b891870d0c783474b80761d4401446779db2225476289b9118619ac4f1831d1c8619dc4e6808f09aa02a46554677912a390c4ee867713c2199475c46779c86230c76289b903663b0437286930db60fd421389cf0cee022c708831d03663b540b08efb027e3ba475289b08cef230c70883f5084e273c1ef8e4311863b144dc81b31d821b7434786e50db6195c18e866b1daa32ac20e8dc9011a266c3a58ec90c1a19da721c9dd11863b144dc81b31d821b7c39e8657063a0fd475e89cd08523acc4f040ad815a05824afc40701511d6624c8e4887eb3b641fa470d823a04e21face4312be22544f18ec5137206d432b831b0eb2022c7708e91133602cc4e7841d13ba06f41fa85030cca0ffc2c443f593c63b144dc8895036a257c18d86570eb2022c74880b3139e3b844cd841d13ba0ed41a786e50e1a390c26084df07ea27323acc95f13c63b144dc831b112a390c3358ca713ba02443ac89cc9c87278c4af88951186023472189b91d8b3b144ee4e69837a137c7794759837a19ac26f817f1cd205244d889db060e1d646e54eb7869e058434986e49c8722540d88ec10dca1a4c341831d1df2034c721899b0166135426689cf139a3adc4ed4f139dce0dc2788c11f08f93bd609e8ef49e1f050c0a280289deb0c4477a4ee9827604fc7744f0d8b8239ba387c65706363baa207c70f081d3c2e2f4864e9e130edc2c8840e9e0f184c17d85c78b8e193a782c59104913c0e0dd8e68808f011c7074f018aae3bfe338869a9dfb00c404b4efb827a0c140b04ec1863a3b0277cc0b101a53bde09e8ef58c1a0baa779c6650a053bc62b982328e3b13e438e4eef8cae3b22776c73d0dbd3bae0da80911d213b5e0878ed69dd312f44ed4ebb82923aea773c6a30de93b9630c84be9dc704741654ee181623a461a78e9101a50a0e309814b05060bfa76fc6231dbb1a543b64edb8282183c17546918d22034a335c66b13b93b6603589c69daf042c0144ed5876a0f1439589da9da714f47674ed1871e14a2767c05504193b360d281389c87390c0b04ecb8cca37d2764c34f1d8f1dbc36f4ec18cae0d3a75ec4c109b239ac4ed4eb38cca3aca335c66b0cca3b040de8ebd1c353b167248ebd8932271a758c149097919ae75e8eb10cd60d547584ec38a8e0e7275ec5891d82271c26f81bd1d793b067588669066d3afe25289d69d7b126427f44a58982136c4ed89d30c1610c431184a50db61daa75dc3c509793ae60e185029d6f0f1420e4eb5837a137c2814eb39bea271a758c9c71bea2772757c1530c3212f22d8c38d083516ae2d8862b0b553a7e32e834e9d231a0c3724e8f8182382a742c07d015539e60e385029cd7182c3114e518ea201b2720c13f1c67182c21884a69c23134c4e946858a7a39d22d7c0d50d0a16ba348c1270d21381e1f48d2e9beb12643b9c1c31c351dc60de8e1a8edf1cf4311475180a2014c0d74675801a19d2342c6850ea11d962cb841e8ec70e3423d472b8c161caa3afc3451cd51d760ea8e788ea706c4703474d89ee3a423a3c4ef1d1d19de03a86768e6f0754742473589ea3942113c56b044d1cae2778e4087870d6c7084277839638ca075c1d701d507460e8827683c7072c0f1435186720d42124c33f049108a60e782288457073c115438986ba0f0a1c1c35b07050cf61ad838885830cf41604203839a080a100c1cd0401092e19f824a877f0d741df41e9839607a20f2c1cb03c907ae0e581ea84ff074413f427d83a209f213cc1d104f10d3619c834c86970ce41a5436f86b20dba374c0351be90dae1ac836a86e70d641b9443f86be10fa1c2c35b07090e1e1ad838687170d6c1c5443b86be10ea221c35f088510f61af843c895313bc254440f89e6103a252c4ef0949)) (q (ReplayFast.packedGroup 6 0xd044d58afb08ca2d0a4d5c343068205c419948c5966604ec15d8343068a0d0459d8f27165e0b9c4f289e90636258245fc51f0ba11a5e1a18345068226a44d58305117d0cb6599813b05762b0c462850b0d2e0a541968afa8d2f3c9c5978343068226b41738b3b065e0ccc159815515f6038c01a8696935b0d0c1a289e6918b2ccc5618b4715f62314196c34306820a3c148832d1675231657d813b05760d0c1a28341135a27bc4f382b302222cec18288c4968f2ccc0718af7852a3a0a233c343068a3cdc57b84670a1a2cfc5618b511e320a3c15685c3054e2bec1468f1708ba004c0108b4701b6028a5a3cafb006a06640d0815502fa041c20386890de20dcc2c38b4b0ae20f845a34b598dea1a340824b439e9a2d62286c343068a170c155828685530d0c1a282a913ad119e57b8f3706860d145c385c3051a0a1c15582ad01c22d4457d845d006a14ac285850d027607341a183450b860a34143801b051e0aac5ae8ac31e4e2cbc08286870e2e10fc220846709421a2c5a380750cda013c5a1853b07520e725c3c26f167e0aac5ba4af79e6e09bc09d81db15ee3ccc2978ad9182a2dd414782a7055a170c7938bcf17da2c4c5ce821300663c5c11d8ef70d4207cc08284571e62306a57bcaf7170d3d8e0098f618042029a7a1c019014d159e28c85669e2f03847a14af79e2e2bda798c6050ba12bde06d8f3115ed3d7e1a383410b6a09aa7adc51f0b0d3c5e1a28e031eba00dc09d821506860d1478b8abf0b860a1c1478f5a9e2f3d7478b80370276085413b86a103e23cdc7b08f5f15d53d8601b813b042a3d6e13b869b0ce204ec29a8f5b0aa93d7e22e83709e2f0d0c1a2828f1e2d1a2e1ff868a9ebb3cbc56c4f5b8b4e0d1c1a080db04d53d6625183c09eaf2b6411e8b9c82773c5409d4f559c260efa7a9c5c11cd93d3e072810497072e0c0f44f4386860d142e1828c9e8301c40398b9d16da3022799cf330a5a14ac59f4f33984614bc5ae4f2d8a2e161a77fc5190ba12e462e8851f0b012e3628b858496fb15c47224b799e2607a25bac343068a3c5c5da4b7180e202525b6c343068e15f4043823896c33bfc2aa4b2b8ad60efa57fc00d0d412b1e5268425113122c61a283470a8e0184108468b8ae238f209dc68b15fe2db45b88e4f16da2dc44588b2b027600bc7a0413b87be2db45b88343068e10141fc8ac716f204ec5ba85690ad608cc5b0413b958e2e345b68b7111622cac09d828f03d614b448c8b9096eb01cc5be8b6d16e21a6437b83bf081a2dd4742c3a306f12e364588b2b1e5608f45b04b87868e0d041324b6d9d0a2e345b683ed16f92db64588b2b006e14bc3458aff02760a3c1598b6d1e5a2e1a742c8b1165604ec1478f4f1e862dc4297803703d61a840f8836f1e862dc47998b7d0d162bfc1f783e1158e2de402081731d093d0e3458f3f15fd3cce3458aff1e662dc479fc0490e813cce1ef8f4f11622cac09d828f1e3714bc01b8b8783d62e0e35081f106dd2d9629983828d171a2c5b28b8d08ca11845b88f1d170d2da602b839c96cb2da45b28f330d3619c434588b116563d0c5b8852f08ba2e0c2e08f3f0ba22e442f982191e462dd42368e6d00363c6c1ce85310aad3d4603a856b07813d0e78e8b658d1618f43258b8708c6115c5b88b830b82174448c86068d172d944588b2b006604ec1478f43171a1a2c799cf4f11622cac019813b051e07ac297852d16e22e442008f329e9f22c4595834306823cb47958b6d16c208f45638f4d82ee0cca7a5c5b50b113d0e4588b2b006604ec147834706823d2c5b8852f1e861a840f58f2b16c208f413280db158d3d0e4588b2b16ca00cc09d828f03e63d0a7a5c03f098203f432681ab0c7a06640d083791c2a3c741d1850116ea2df420f8a83081a2de41fd8ac71e9305ec0ac88ee9e873d0c0834f4782ee0d0c1a083329e5f0d1c1a08f2e9e8b101470a4f4382aa0d0c1a0815b06662db27a0c405158d3cfe231845d170e2e0c79ec6051e7717042e84b6581ca038c5c18f3716c93ce614781049e6f0d0c1a28f3581f217341464f33875e0dda798c347068216d413346ad8006001411486ad04f93cb64588b2b04763cb2458ce3911613cbe06d82649e4f0d0c1a38f26916304ec15888b0917700f40f748b1958e04ec1a1819903420d045b68f2f056a2bfc0bc8157116222cc18388ba9e5f08fc796cb611e570d0c1a38ef0865b05c4196469d80e2025a33cc6790d3937de0b98df69e530d0c1a0832e9e4f01ec1184f25806638760828e1d03d13c8e2998e649e4311b47374f1d875a0de278dc3a71cca14cc5ba499580760eb4361413b82763c645b2413b83da2cac78e8345068e04ec4ca83431352254c10e8ef116c126de0098e0e92330ebc1bc49158b82175a09dcb6903da2cac09d8f1b0c7a06641a0891505aa08645c886051c3626da48acf1b0c7a066448a8e1b12313c7e2e086f2922b3c6c09d849d122d04ee78d834102762da416b82d912293c6e78c8b651e362cac78ec29316d13c6e78c8b651c962bfc14a8b689e330d0c1a28f178b860a1a78ac345068e3c1e02a820886770cec30687389df7298c52684271131111e223847c8b8f172c2e34ef98c1a188a77bc03303c53bce3328e789dd3071c2824ee1833a12fa768ce17083e0f347684edf82a6186425d40bd8176) (q (ReplayFast.packedGroup 6 0x13d427b840709c10b760848af905ba311c2518ec308b611645948c2511db101472744c380ae0e8c1cc41098212319c16e8c471696317c2618b291dce114c09a8c648987022c0cd81a309ee03f40ac817b0946116c476410989ea13dc0848c2508021382084c4c31652042414785d70b862f2c14a8bea8213130c5948c57005a13d427b84e51686055475b81088987130c27a84f715be139462f81110bae146409a8c029e5f0fa41b94f1988022baa62bc2dd188e0f9462b4f058a320a22773cc471d93128c761c4f509ee2a62739c247019e099260dc3731dce17ea16ec4f909ee0b7462f84fb18360f74010844a98370b7462f851f1ce50b7627b82dd0d162be2601c4f909f6319433a8c1a975b0acc2eb4b5f89ea2a7a16ecec305ba2ca24c8c4f709f6021c2be83dc85bb18ec27a864909ee13ec57d857107f20f7c1fe83dd184a319c0378087006211645d6836d0dea19f43518ec9012e05746018047026a2d7c5f586070a5e17ec0f382dd13213b2611f823d1806011c5af4ec381ca00b457d83f907be0ff46128c6708ba05640818eb78d121bc41b64ea587ee02da1ebc019014502de27b84fb07ae004470a40b5816a02dc3364ea189f213dc5994e4787e60dca619c5c30bad306e2348c32980b02e478248df87d6056446f44c389ea13e427b8c051836319c55084c314ee391c56f8c5f0946116462383f91849391e0d4819b165204e42328f1d1849306e6028aeb0802309462b83fd1836311a70fc3a715c5306e5f581a909ea13e432484f709f621dc543840d18663a745c982cd140a0aec5e58e4718be11747018b2898130ff457d4c0589f213d454a4ba389061c8c3764b4388ba2c165a58c5e8e8713d427c84fb150e2a9c213868194b601ac45141db95f2076c57886810bea2b52340c1db15e22d0c5e08b0515f214ac340874303e22e8c1b84bc188aa2b7c5764b05960a2be25d1c037170f392c5624b4395f2076c31d86490c0e2d0a5a3c5a70b052d0e56080350a562bc423183710dea1a345a38f3915822d1c08285d30b862b4414d8b4283b72be42958b0503b604d4560803516a20dc437686710d0217cc2ec4b4789f213dc07080e501c62bb456885cd08a12b7e27c84f7168d076e0ed8035026a2b020edc28f15f22c1456f852b03b60dc437a86a303d22b1415a82ab15823a8456841db96a22b040ed82b515892d4622e8aed1697170473941db89f2076c09a8ac1056e11742268aec968f03bc2254b4383da2b12599c3671c8d2b7e56f8b05960a2b52597c17509c92c1610c88bb15892b7e56f8b050a560dbc37a86ed0d4619c434085f30bb20a3c15881e915892c265708e9d15912c1601b8035158a2b04023c2af008d2b7e1ef8afb15be2bac57a4afb89ee13ec579c57107a92bae27a84f709c12b8e02b83988d0314ac27c84fb1e462b8474e868115912b7e1f383f315c92b3e035826c85fb18640a982fc9597195c3058ec8958701847614abf8cbe181a4f7c4a50aa927a629585f5042e155a4f3c07307d63d624f2c513088126d629d839a92af09044ab433d887e002419e49af842a1552217c42f098212dc25183eb14e526a62518a72933b15cc2c34999849a27724b1c5550b4e16124abc2a302ae387c0f549558ae20f624a7c57d07b5244e126820c8faf13840a484ea8eb7138427586af829212fa356c11f08ed1a962f88ea48ceb015c1cf45fb806e07aa196c0e7052e09f43eb81ea80170cb428581e50d321aac35f800a865b09e435686c50d3e078a111c03305ce038c11486af0d561b1434c827d0a1607aa0e8c2ad138d002e13c81d10a26002c11441ff869a1d6c2fd41fb865a119c1a1834103fe07ec5da8ad9162600cc14d80e30446306c33a873b0d4a1a640f48f330c0a16d47af8333013e2e42352c13b03560d1c1a086a50d7e09ec28885b90b76080c60a804d009e301401c80db074e11b413584491cda0e647058f608faf1afc34c473b8276084c5e7467588ce0e265da813b06b30aec5e7422388fe08060d38199027107ee1968f2f157e119c56782010fad07e60e681f903f619d2100c20115a604ec15d83588403038c14d852f006e1174232846315d62bcc57785c115a604ec15d821303d21a6435286bf0dee09ec0e885130a2208041018223009a013c56f83a708da0e64224840b094212ac1c48ae28ca306cc75b435986860d141a389e7133a08744b1423981ce16ec22041ff83fe3cbc56b41ff865a119c0cc81a10ca22b645678abf02f200dc2978297122607ac34c86a10d4607cc15b80e306b21a5c4a7823905ce07fc565423982760d0c4f241ff827607341a18347068209d4182899903fe07f439d866d0ad201bc11c494f81c60402457c343068225544ab8305115d244e11d87d79e562b2a328c32d08ce244c5898bb501c600cc09d81cd06860d141a38f27173a08ec17389970fae25844a78c0903fa01d4328820692270adc489499787fe256e2b8858692270d0c489895b16120a5c4d782e7132d256e1a18341054626bc4da830312b5244e4898b0908ba24545e049139226265c22e8f27122a2e8a4cbcf271609244e14b813b06860d141a389128eb71b9c3ad491385ce265c48989a893cb0d1c4cb891383ee244a4d6c961118b253c0fb8900865b119c59f8b3715862314196433185660cc2462c8c50686) (ReplayFast.packedGroup 6 0x30345e88c071e8a101c6108c13094610344994f4591da301c27b868b181a04245758c2109463d1409a8c1c9e8b13e427b85f508d22a8a773c963021214b411c8adf009a13dc01b81db03d21a2c35081f106de0dc41ef8aeb184a116422a813518c5309662e83e718792c9e0ed8adc92c708e402681090432085456a8b6b11da010427c84fb1d3a036c02a806d026a0eca11cc489009a04245608afd0a5a2be458a80371e8a1bd43518b270472258c0f44b27821229c42448afd009a2b042968af9162a00dc7a286ed0ce217cc2ab896384322c3211cc4f70d162c6c57c8b150a5a00dc7a286eb0e2e258c2038b271eb217042e18b2104722c2a4b1c52d15f22c5401b8f450dda19c437a86a30dd61bdc27b868b163629c427c84fb1dce144c2dc8963160e01d458f83e1077e103458b8e9d1606309473281e91ebf17cc7acc28f0ba53d1627b868b16360dbc1f38b29164d3b9e27b868b16360d7429681cb14e21bac37685150ce215ac58389638a5a29c42b98963042a03ac5814e4d89ee13ec03e83dc97df011436143fb89ee13ec1fd86b689cf13d427b817309cd2f2e0ed8f3f15b92cc614482fe891301347258e39158108e625184590471013627b84fb009a264413b8afb0ae20fe41ee80111e8a3b9c24481ef1661122627b84fb0ae20f740088afb07f230240848bcb03de2bec1ef86790de21c946048b5b026a2d5c22f84890bea2ce25e5c3df168230840238bef047e057434e867d0dea0f7c0848bcb1c993d3611f815d012d3d160f78afc9c3f133454c44a5894a0dba62fc431150509de01781090a5a01344c88afb07be0fe462f823d04822c1c5cf836f0dea1a8c2968b9704ee08640f4829318662e5262fc04d15f60fe41ef802f021214b462f86f506de387c6094c5f89ee013427d857107ba0084037801115f60f7c01781090a5a19f4351809703ce317c0aa8219051e04545864e1f89ee013427d857107ba01bc57d83f9005e04242968e1f0cf61a840f3821917a1387e42e83df005e14b404a8e1f17a208645b081e69c3f13d427d8b2f884e26124d7c40d160909e635f82788cf314ac1b7438182221392026c04d07023cfc33c89af005e3b9a4d7ce4b09ea13dc5978e1f135e2d241f48109167a08fc59885731e7e2f2c32181a31622160c17d85a70e6e0dbc59686ed0a6a19c42aa8b6f842e2ce24d7ce1f02123cfc5e5864309ea068c27b823d04822c4457584e507be05d41b78b9b05f61bb42b987370ce2160c5b785a70a6a26ba152c4f509ee2cba13bc1a90c920a3c13b8219042a2e5c5e68b6b054a015412682cb0411387e79f84f509ee392c5a08241165e2fba5e5c52d1c3d19e61c0804d1e7e042433c8ee71796387e2958e1e9dcf00ac01881ef16812f2e1c0804d0cf23b9c37a867d17953ce62b98236979713d427b8aeb09ca0f7c0aa809700e62f2a773c6791e7e2bac1ef8e4c9d6f0aec5b94e4d86de387e7258b408cf32c4479f810909ea13dc296802f09c213941ef815502ea387c37a836f181a2edc5f78073052e025c33c8c5e9c3f00bc296867d0d46025c0f3807318cf08645ec4c2f8a6a14cc5968e9d16892c462e18907855a175a335c3e906dd09fe335836e809b0e0408484fb163629c40398c2f18ce2c54295803107d20dbc375866f0d7e1bdc58f840d070e2c141df8009009a2c0c28985690ad62c1c126873713ba08241728011057207bc13f8afd16160bb45888b0d048208644834c67963e0f94206840109ea13ec5374c2f962e30bc16e8b14985f0e0458d8b1700e604241f480310a560dbc37686710dea19f427d84f91d3a2c0c53884f509ee30942ab855509ca05540498b1f084e2a1c541848113022c92612c21514e722ec57e4a7189f213ec29a853316063a7458b4a6d89f213ec29a853316f63a74613433d8a26143c19e498189f213ec70f497f881a2d3a42ec4f909f614d42998b731d3a301a21cc4f909f62e2c74e8c2e885f128c54c428b81da0a2a1dcc4f909f614d42998b8f1d3a30c21c0c08b0212319c7268ee7085e308420483e9006204242958b4b18ba01cc1ae84f909ee13ec4bf8a7114e629b442e8373086e10e41dc86eb0cda14540268381184925fe1f48b4b18ba3adc27c84f7130210c44bf4eb79c962d6c11e899d175110be77380731696190c1f58f391e8a14ac018842f1d6e0dbc37a867d1e9a025c7258b53047a26745d24f4d89ea13dc2638a789d6f0fac75b442f88b210ba7a2c3eb169613d427b8c19094629e279cc08b08113cc62b985829dcf2d2c0458c3d188a30341f9845908123ade27a8a749c9b2d2c27a84f909f63c747268eb718c6317462982dd186211a42068a869d870b746184eb7969613d427d8eb718963b0c7738a829d87312c7618ee7881a0b746164ec389ea13dc27d8a8d098a2a4a75bc4a31d92114c62784f509ee13ec16e8c2f081a2a32726c4f509f230f46208c4508a62a5423482dd184d319e58d8b2716962c8425184f509ee2a645a58b2108b2114c58a8f1d1649319627a84f71319317e296802f03d5315e2518238988f0ac47074c258a6239346184c0385ce081a5f5c5c301da0ab41454bcb9c962d222fdc52f0bf52d0e27a84f709cf101c2734b05809e14dc1c34af9808a3d12261c0571c990b7627c84fb09850426582810915f22ca416e8c669653)))) (q (q (ReplayFast.packedGroup 6 0x2cb40e589cb06b611a422a83710dd619bc38b833d0a2a16ec4ca8b6695d70df407584f908662d2c5c28469149d27fe27c84f701ca038c5c28b3316cd262601a803709122cb242ec00106e10df642e80eb06fa152c23f83b290bb217457c8ac890bb26245bd80eb0a960134219885c93f310345c0498981d611fc1be854b13123a941d949898a9603ac1be847f13f22b244c4804c93f30fec1d9498981d611fc1be854b08660ecc07e8b8f09ea066c0d183fb1e922b2242ec4f509f62e042068a82886b0a8421a8f1d17a110d6150843517a200fc3a08b4b01d60a6c1478c3301fa13d427c819b03462f245e1846910ba2eec1fd817b15a20564479485d89f213dc27d84a3150a10345df443585360a3c6198bc6886710cc21a885d05422f445a5845d17c121765a58435006614b41b584f509f6217422e8be1043207a4350869b03e219c41b785551896108c49a485d886a00cc2968433035219245b98bd1043207a44c485f310ba0b2c4e3c5c30ba1262634d86710a5a0dac2ab485d80aa10e677f820e886b10d45a588bb16a510d6219845d11762d02219cf1d007e1d0421940b787f202da219cb4b0866118422d8c5a8867317422b8c62844705e427240eb88720dac2a58c2f01d62fc40f98b450a5a10cc14782b3047227e401982228867217413bc5190bad088e10c8b6103d107ce15881ec81d710e407589c703e622ec5a241f390ba14642a5852d04ed03ae21c885d0a32145c1b5854b1c722d142968e4d184e0d740e58b7709f213dc0ed80eb00662de41518ba1047615ac03a81eb04461a6435089ff0a2a07cc750810515d610cc21a8988985f21742d38c5684ef09dc5bc8c2e98af145c2c14c2f854600cc1208157184b07ac600c6a103e604025bcc4f909ee0384072845115d510e62a58b79047213ec27c8e9d06d60b745b989810872118c295803506e21bb4338885d0a2e160c2d385510bea27e25bcc54b01fa076a42ec4c310ba27fc5bc8b0916892de642e89ff13f2130c2a58c01051e2de414e804d04722fc471789c6980321744ff84c30a9630946038c01047218ec3248f1d0c0e0742612c85d13fe27e410c852d1d422bac261854b006e07a435081f1184a271c13b845d1796391c6138c091861309601b84c309ee13ec33c83df0d6e309c1f08c2a980321744ff8ea115d627e401982190a5a07a435081f317aa3c7421c4bd581ca115c0824bcb88ba3cba42ec4c316ee01540d4864904de0b2c10743b98072036c036436b8a6214d429984c306d621744fc436b8a6a14cc1dc828f16f207b41b54b79854227e24ffc4f909f62f2a42ec3b9051e14cc29a854b009a122411c89c706d60a4c14e8bb91c5e2fc21dcc5330a6a152c4ff843916f201344e38bd515d63004229845507720dec42e4c018a6a14cc4fc854b16f212241b5821913fe10e42fa86490c76181c49c4bd58a962de456f823897972ee474e8b6696f306a40cd89ff01fa04e2575c4f909f62e1474e8c2c94e3152c0ed4a6d843207a24ffc9ff1d4214cc4c08c2d026a29c45758a6d01ca141c08286890de23c741b8885c96130aac0f64aeb88ba3c7442e4a6d94da00cc1b54a6d8a96122401a8e5910b927fe0d48649059614cc29a8531130239d45bb49f989f213ec5ea8e9d16d5272e56f8b84938f13e427d8b08935300dc5bc436b89f213ec61741db84721224026810909ee2b7c0ed8b53158a1a2c4768b2916922d045ad852b07ce11641b586eb0e2e315c59a8b1104710f062b980ea83b708e40ed828f0782258c5948be705260a745e48e2f1801258e11c804d17962bd21e0c1db021214b411c804d09ee0f04593868b1352258c606803708b20dc4376867117b229b4147852d04320a4c2ab8bbb0be6271a4d4c28f15be2f84149829d178638bc5fc496389460f040ed84f509ee258c52f828f09f213ec1d986750a3218ec32486070ba526560d48649059a380a4b1c1db09ea13dc52f849d0d891b063608293053a2eca362c28f0bb11b065e68297175d0f0611c8adf009a393c1fc88ed15ca2bb44ca86c083b708e456f804d0212076c77383c117962b745768af50092393c1fc8ae90d862b942518963081a1b1457043c18be62b7c27b868b11da2ca46068c191842128c4b183c118262b7c60c84a3035213e432484f709f60f8c20689cb180e0ab474e8bb7059e2f445b982bb13f10f0627b868b181a128c42e852d09f213ec1ef8c13081a301c74e8b73042a155c39f87450dee1c5c35181e9000600141e08513130211042298c1c92c713d427b84fb15191a9e22c83e71351076e084852d04722b7c02684f712c61a9c01b81db03d21a2c35081f106de0dc41ef8aeb184a1164499cc4507c2314a353cf4512c608e456f804d021224cc35380491e7e393c1fc88ed15ea1b0c5728aed0d8b0e84360caf108a63b22353c52d15be06a4324885d18322dcc1668bd11c062edc2dd80e7057609ec36086c50d4e1a7c101800103d124ce7a2896304722b7c02689ff164e24cc60c49ff84722b7c02681a90c9213dc27d8f3f1c9e0fe44768af515d207445728ac915c22bb42068ad1059e128c56a82bb13fd3d1611c8adf009a3b9c7a28aed11da30627a2c4fb09f23a7477389630472013427a84f712662f2c5708add15ea393c1fc8ae915ca10342518a8c926713dc27d868b11da) (ReplayFast.packedGroup 6 0x350277ac5fb0a5e00dc7894d3b81ca11747414cc7998e117469d4dfb8a8208326dec473097d259e2408a5a91933c4424f45cd9b7a291207cc5cd01f10c1618288cf12d60c34504430591920c641828966919322d418188c89b9303dc22540ab802a008c0554dbd9bf6298a50dca1b07da0f8c6de4a1b9b920f846e148cb94360c1c18e88ca9437286c18288f882bf183409e815e9d83123c70d4da787d2369a740c19d034a022408d4203809e080a71fcec11de937be74085289bcf09c450c4a4180720292505c42515211ac624986b081f303e4227438b809e0e2a32dc6410c8e38fa1a6c65b069923464688a0b06222902353c5c3051115d66f38dd71bde1a9c6f943d98aea0f62784c07900ee06ba773c333056d3b7604181ae9d93124c4e74ec19c123be275dc67507653ab624d8ee89bef03b46fb433b8ca60cea2d2c5190a3e1692755c19508f13aa6269815e8583125c1604ea58ada160a19dc33b0c1a0c443b086208e4f13c45b0860b0e4e18ca2c2c56d0b091cde2cf87369cf3137c73c4e8b86ce0d8c23a47e38fc21f8c294428185023b8a735c14902f5391e1838ef89c8301fc11a4e3f897e067423e415f8c423b740af4e35863a22da717c48b0a0938760ce82ce9c1f12f425b814d1cd930be01b8372871714dc1c5412982520b32613c03703d1201609f88051cd5306e02e820e97e3054c17f4bcb80c208321ebc00f07ad2ece07682889743008405149b58752015c4da406f80de02525cbc07b014d2e4e02b839a971727bc1b744a78a56129a196c5bb06592e060388f4c96f700d45e54957805e255a4cdc6550c4d1d7678a875c8a7314e44cd45578a5e155a5bcc0db13b525fe019897e96ef00c47974b6b8a563ab24f4c53513d12d9e0188e4696c702e47844b61898e3902596c33f1c7d2bde2978af6888f17a422342e986220ba21e4c4dd07911cd60d98ec0844f137475d41c5838a1cd20e7c1cf044d2c2607e84888ecb03043b2433d867a2e4a57bc03706dd2bae5758af710520c143d94af7860e0c743cd4aeb9032211c188879e95530cbc19b8a9b828e0bfa54bc52f08ca155a538c4ab07b529b6074811493ff00ec1d186c293f314ac01b8a6c93a717c44e949e78c0a0ec474549138a7a244a4f2c4db07e9272e0a484ba936306f427f499b8ada14a24cac05b035d262609d821504262fa23a6c4f115511cde2cd85288d8b13641e2899b0a06064c0cb84bd0c82385a2abc037183514560df874d1db213dc4d8444183760d5a0f9c45708c607ca081c54b03b6040c21ac0fd0352066c09c437d81ca038c5e142ed81c60a6c741429f89f213dc22541f396963062081c54b03b6040c45d8f1d168200cc5a58c1901ca10cc29681f3086a38720f9c8bb02063c745e882191e3a2d02081c54b0a560df428a82ed020607cc10c8441167a2b14026802d02ae10cc072829f1d55132e72d8106888314ac2a58489086600d407283710dea1a3439b81ed16120a3c5d9855715a107ce45d810305da14541be8a710a5610cc01a80e506e21bd434686a312fe2cf4562829f0aad040e2a58441099607cc176851506fa14ac219803501ca0dc437a868d0d4625fc08144cb83e614ac1b5854b09120ac4219803506e21bb433884ca83e707cc17682190a2a0df4295854b158a0134016843301ca0dc437a868d0207040c27a84f702aa1394362473781ca2bda362cac502b22d6a176c51506fa14ac2a58ad5009a00b421980e506e21bd434689890a960df456a804d005a14ac21983710dda19c437a86a30dd61aac28a80e5067a255c5e680550a960134016836b035219244ca85830b4e15442f986c5172e093439b820905da0b2a362c23d0d8a07aa4cac1cb0a2e15c42b9820d17b22e5c123823d044d262659c81ed03e60a3c5e6855782ae041a28ac37d16962bb45f0854b009a00b4295843306e21bd4351868d0aae086428a4557805a25fc28acb5303da07cc584828f17f22f0c0ab8e3486fb14ac5a5837d0a2a10cc01a83710dea1a8c2ab8e3916a608644bfc2a103d1155e1be8b4b17c114562a58441826a08e21bec54b03b600d4075852b08660dc437587170dee039471c837d08822ca45ad444189ee1a2c5a484a307ce1104289897f07750df61be85150a5610cc0728e830536086419e803900aa2ebc06d85c300da12742e94515806a14ac21983710dda19c41b584cb8aae15542f985a70ba610de28f858286fb152c0ed828f0a5610cc754433d8a96076c21989ff06fa2dcc29584cb0b723a0c147833d0be6175219ec9ff06fa2dcc295843301d63a0c265854b13120dc4376867116962e1419e8b8b09f213dc7918515152e10dc54d4515835219245b582cd05a212744f944cb88660df45b9854b131214ac1b886eb0e2e27fc5a58b8508821bd434684f509ee040c0aa84cb09ca2e3a265c43309ea14542658a748a2b10cc075837d16e6152c4c4852b06e21bac38b86f716962e144ff83df0a2a2dec25184410a2627e41dd451588662d2c5c2837d0a962dcc4c4852b06e21bac37b87170dea1a3433e83ff07be27fc27b84fb15920564083828f0a2a2dec4c8857116c60f7434e8011047a383c5964515894627944f3437d88660cf45c580eb09f62e0405b8b7b081a0eb4523433d86fa0cf41bc8b72867b03ac1b5854b0a56262457584890472)) (q (ReplayFast.packedGroup 6 0x60c4798aab09a61d8c43b85cf10ea1cdc2778aa10c5e18b43108bff0eda13ac37383c51c2e065c060835711463d1451e476389e22aac317818d0c5a0c04310876b0ec21db434986d30dce1cd451e8325131628647b68ec5114609744d24183882e0844278874d0c5e06243168aab03063d9c51e87630d03187c3b686e7069d060e2eb85bf09e2105c108874d09da13bc550887710ea24542eb85c31d2a28144ea82270d5e29dc1e681830d022a9c2cb8f6f1c6e379c559468189e210a4340476389e22aac18d898a882f37d410884f115fe29721edc3fd12b5084627783db032e069420b82110ec6386c245848d14c111f62cb847c8ec713bc5568a5f0bca12443b14211882e0f6c0d284ef0be6217c52f821108fe1d8c4d3c5bd0ba1084627783db082e217c52f838d0196269c0d58197033e13b42498e9313a608445038b8903ee24f244cce150765217e1ed81971d81105e1ed81971d82105c1ed84750bca06ac276847d9ede174223dca45113210a453144718c7e11c4209447583560694276864f08ea0d8c1ca838d10a6184223ac47d0966106220bc3db034a191c20b847b092a191c1ed81a5082e3cec23e43db87b6124c42f8adb08ea36f460b8e169b7b165c7524c17878a2912605c5270ba1217e1ef847510be0f342c34adb891e0f6a42fcf9f1c2d11d61ed849307b613bc23a47098b3e0e5420f4475891e297a208c4ef09e2302c60b8adb01ce110c3848f7c87b710441ed864708ea212e2e08e5e88eb191c745884b0e6d0f6e20884ed1c2e107c23a839507b5212e277877310f90f6e1b2884b09fa15c41fe83da909713bc43e858586ca3e4a208c4ed0822385c20f8365079a0e341ca84750a52214c27e84ab1d56174223acf6f0b8216f40d38478882310442e086471d16166c2cf85850a511046323841108e916162cb884b07be1612425c641109606740ca8e1b10be0f146de841a9097191c3b1884b0d8a214a7b0c6390c6e3d827d5c5190a3a0e54770414d829a00a2770c7370832107c1e681a50dde14a2208c64108223b8423c4413833e104c25f447588ee11d40d28647083d3ea60e185049d5728bc2f28eaa87b70f6c2944fa78832106c3238fa5834a11f233bc4190836190433b4895896e12e432088949dcb054c7724fa389de2a627d0c4f11529310e60583ed1885307e1f083e3183d11b620c8e1708da0e540cf8611097d196e32d84188c23184430a85289f3f165c2c24f9d8b2e385a7cdc0c1083d3e6602486c29f2f191c208847c800713cc27780029f2b198427e4f938ae214a238ac7150df5385601f8e148e0300c47be870106dd3e462d9864e9f1f13cc27784f115420e3454647138e261c0a7c6c4ef09ba137c52f4f8b87fe01f603e80a680071bec33787050dd60ef4001836e9f13098c19b4f7d89e613bc7be491380aa244a7c3c07d00513e1603c84029f0719bc1c24f8189e2115c2418f790e2e1c827bfc07700fa385a5b2c4f309e22d924bfc21912fd3df603983bc9ef7056426b4f7989de13c4072843c9eef10140544def86c237ba7bac04907f238527b9c5bb04f509e622c85568017084c15d81e300161a642898278958f2b1c5224f71868a179c327494f810e253a704c1c309fd15762ae85289bf319942cb8503032e107a108cdf904211bbe2f6847a8b8b17242e2864e8bd317a432785c908f90bae70482ea885b10b438a86ee9edf16fc2de864e9edb06c4191808d02c13dae0da8be586360d3a5f1cbe517c606ba7b4c5e30bc214a27b3c663031516be0da80b30cba163421385ae9ecb17947b0c38d0ec6069420f4f598ac22afa1edc02307b53d362f2847a85630ac40214f498652395a24bc661092e13f24bdc96b05be25ea797c57107b939e62a1864e9a7b1b0c20445018cc2126c2804145821e042c1a38e9b035e051476b41c59a7a137c73481bd09ea071479780bf1cf236e431c84ff026a04bc0bd8e91028a3b6c79c81d504b53cbe26f81c91cd209b20e2c4df1cd23cbc0e282669e8b06d41a74f2f9cd209a2600c033180207a274fc8bf0b0536e629085829b5b17042244313862626cc18d89c886270c4c18f8a269abf01b40288057083d34f6734809f09be2f2e0e4826c93c7015c036480583620c8c046880487ab15e41ea46b98ade160a0c5c32b0881061e181821d0cba163c35c8249030e062c4f146b98d721a3c36a86dd05d6061474f41038206042257fc1c3093628be3308e1a93f714f402a83af007e3c7473a806d023a06fc09c43a98a760ea42b249f795fe078a4f6c0e501c636224f5c11b0a2917c60df81111db605e2160c66105810a062f58280825317c409444478a8e2f2a091c123088d0f2630a83c892cf259c53248d191a227b44f58a2e93db0b5416f89fa93d70b644f64921924227dc16c82df13d528966db8d1b042a353a4fbc9f705aa289267ecd3d0432085c67e4d3d9a7a084c6af4d679b5a353410a8d189aa332746b3823d1a3133fe10b821919fd34766a88db9042a34724b3c96714a13c8e6958cad047a35c23a0c03f0e813c5602a8dfa99731cc43774c7787ce32e25c1c52f006e2e0a491cc7907c231da2a0cc6b047e33ca105c54104152486490892d05ae247248fc903121a0b5c47f48d19262248c16b891e9197232c4684b2b80ea2caa789c241047631fa788cc81047a) (q (ReplayFast.packedGroup 6 0x308427b834d15ea314c3458c4507430f842068af70dd619bc37b8b05171e14f402a820d165609345d4434d847a2ea4174c57304890a2e5a58c5d06be072c57c8af5005e08f45d489910ae6160c2da8c450b4e0424081804d00e614b41b582150aaa070c39f828b0cd90b5e1f08b828517013c76142458b6a160a0e1c0e501c6070a0ffc10904322f9a0e1cbc91d4231720c7c037006a330a07fc2b3027101261538e22808b0114024848f09e213cc07f804500921264524415f89fe13f40c986611e76057a024c0451c9203fc31784f309de06340c4862d09e201245428a331496063c54781c3145e38bc5408b9109be239c18e8ea901fa047c73f418f9c120112024c045048a392407f862f09e6062431684f10092063c51881ff11c9091626d89b083ff2a2c53f84d3063a2bfc2ec8a8905020d3416b89fc831f16f44254049808a070c024415f897618d427e4049945e1742022c0ff009226d40af84f109e603fc543818f0922179442584f109e603fc54384ef151a057c0c784910bca397c222886500920e4443385290c220e4c02288e90c5e18b40ff806900520f4c25e84c11526181c3318a350e6a0c7476341ff80d205320c7cf3b02be13c427980ff150e124c4d38e5e829b05440a6418380723e1a0afc4f301fe2932024c4f301fe293407f84f309e22a1c02485bd1d91012607f84f309e22a1c24980ff09e613c4543811f1e9a1742022c04909e603fc2778a8d008a13742c3404989e603fc2778a8d008a293426e8a6f15261304317862d00920fbc30e876b0d06057c035889e82bf06240c780d0809313cc07f84ef151a011428f85d109e22a1c2f286150092293426e8a6f09da2ae4035889f08522a442c984110c9d012607f84f309de2a3402284dd1c29011607f84f309de2a342788a8710ca219c0af8183008a05240ff86c3009209120ffc8650516219c1e48e930a5101161e4828b008a026c09286c30ba212446f7418389e603fc2778a8d0516052443388651e5a060a0afc15f01fe13cc2778a8d05160e8450982e903fe0602174c61905160524174890705f50e8627980ff09de2a340a4824505d205fc0dd8a35152618bc0c4862d060e1a02174c28b175909160db817a844f32e426b41ff8652175a0afc4f301fe13bc546828b0292057c27980ff10ce21942778a8d14de307c0c185171c8a310a0c1c6110b0a12f20afc08b01fe13cc2778a8d05160524433886509e22a1c0c4818f0792026c0508529130a0ffc75884b91d5e111450982370ba2175c0148f67018e28d412289a281ff0ba407f863708263a2c7b083a103fe057c31c8fab0306089c4298529079a385c060847a844f03fc0af841083070ba407f84131ec20e840ff815f0c7218d41e282270832385c0c185d10bae11cc0cf81970cc6294453383a105d203fc2098f6111b218d4317818d031218b420b80fd055a0acc75482fb1195105e174813888270ba40ff80ff0c7218d420983c51c2e060c0cb81a51e1a04e2209c4f1074221d443b81ff02be03fc31c8a7708222a9c21488a314b6030476844118cbe1742174c0ff0c060ba21d0c1ff0d8a03fc3328661172107fe0ff85f305d3057c2e841ff81fe0ba431b84ef03fe2bfc3588a6085d313bc2788aa10cc22a8a0ffc0ff0c7213bc55686031eca297a0afc0ff0b860ba40af86610cd20e8423f848f0c6e18c427781890c5a13c45528a3b154610440ff84f109de104c51d43a181fe057c334866105d2170c31b862f09de062431684f107422a9451d8aa31c121304208834d08270b5c7718a02882313bc2788301063a0c1c4788dfd142d0d363108eed06990e8607f85c10c6e397a0afc2e909de03fc31b86390b8213c4550815f071a297a174c0ff0c6a18e42e08183078a147c2db858084230e841bb41838832104c70b415f9f4a107a07fc0ff02be084417485c103063e9c1c68a5083070ba42e0821102be03fc0c1811f1f2d060e2e184ed1ede0d1409d8ab303062802174c21102be03fc1748417082221ac39b846d079a14a42f684750e11104610882e9082e057c07f84ed10d6104220bc36706ca0d8c32d44118e6e3eac77086110a520f3470b81ab08e2193a174c15f01fe3e8a108c15f01fe3e820afc85f01fe13c46fa8a4e81ff03fc2f985d10b7a17042df85b9138e176414784ef09da13c40af864f02762aec55980e708861c7c364827b03070aec55a415f82be060c3628f9e8307057c10884ef09e237d452c415f81fe17cc10884ef09e22a840af818311e61744145c5bf0b82272a0c1c4f1155613b42698abd08fa13c42778aa117220f1479d889482bf08442788aab09de2a8407f85f30c6218bc0c4862d0982174430e85b90b7e17043b387610eae1b4c0c188f309d60f7c1e28401080e12fc772819f1432382c1888ebd02be0ba4553841108c611742fb8c3b0a9a1c020c1c5bf0a3e13bc2788aa1044e161a07fc2110c5e06340c4862d09e2105c0c188f30ec6275407f828b06023aa4555428b882e13c4108818311e61d8c4ea80ff0e9a13bc55084ed134a2adc5878f0d140a04c41454a0589de13c45508a051c062ec41388a1902a6186417d428b8bce3a5408e85c30516054c7728e37082a06ba4d2c32115551d8e20b84f10422060c4798aab09a61d8c4d2831d147a274e0e08356934b084420b874d09e2) (ReplayFast.packedGroup 6 0x188640d860b1dca20ea210c36306ca032c210461d829227322fbc5970831164e0dd832b02f915f60db8e908aab06dc735454d89a62382259c11f092a04e20f5c64f096607aa29ec3fd1c2d14366708da108ba36ca27fc40302f513f603389ea89db150c2f28b68838f071c51744db8ada15bc32744c39436372c6df83f3194d12ee3308770894f0a84231833088fb191c31c860686f703141bd43c98cc60f2223dc1b7028a04e223cc347018602140d7447582ea0452239c5430bca0e7a238c3ef00620dba233c3ff16f9113e4e382b687b7109449a43d1806a0dba1bdc3d11c2d0d661fe8e3a866314bc4d4432d81823e72157c11f0bca125423c42a9823a306a151c61705fd09e62ff849e8403021c2be823483d7171422741a78b8212ac22741998bce1d7a0b0c13d06220582083c66313a5012e28f85d680170d040058bfb020e0d0c197400b8016078c0cc81a10602012c59181eb034e055c0ad8aef06f631820f5c17d06f605e20d3c107034e1a5c09d8347117a07dc45541a780962c8c151829916aa14345e2404b820e002c0f181a700962d520d3c00b03c6069c260800b03c60d0c083834513ae2f1414b830103320684476820102fe22ba0d3cf3f18c1041e0f58bc5020e0ab4591410783d62f14083850d16a9041e0f58bc51e6e316413c8c6108b60aa45fd815b01ca0a3c09d81a7035606640d08033020e1a2434f8be30426080477b42a983d60a9c5e242798016078c0d381991e7e04e20f5c1eb16aa002c72c81e283d711c40f58bfb040204ec1a18345068e0b9c4d64201847611c20f5c20115de07ac5aa8f2b174e08f45aa813b034e06ac0cc81a1068a2f8c15d83588403002c57c81e283d7069c0cc82af0271002e10081eb00163cac5d3804717f608fc1548bc505ce04ec0d38343035606640d0834517c60aec4b041eb801638e4577400b86d2002c0f58aef135607ea0f5c00b03d60a3c79441eb80163cac5d38b55047a00dc29781eb0d4219ec13c8c6107e62a5c34e8b2302aa0cc213ccb551e562e9c11e852f006e07ac35081f10cd60f6c61f400b96aa119c5e280370a5e2fec005827908e20a5c12081eb0d321afc355807105ce08a419682070a26316461f827d0b8212ac070844e80172d542338bc517f60a5c01b813b034e06ac0cc81a1068e2bbc4f08ba705ce08ec0058be284f331845aa8467178a0a5c01b852f0c8a068412083f303d609e454b86a118b22c8c33d8f1f170212f45b68ba688e33cac5d344679e6e31641b484670a5e0d0c1a28beb0b862c8c1438f1708ba0a9c4ab8bfa86630d0c1a0833088db040c7b7444589f23c2a20bc3e906d9104e32b813f099a1942208c47f1c910f4e62b8562879b195477c4231846201fc76e43c98bce181a1e1c4ad08910eb61d68376875f039c7b941e58a5a07921d0c3a11c0e34d21d0c3e507de34b21c4c6471e2a0b321adc3ef07d230d21a6c5230b0d0b7616e8c99193a0f8464d42dd85ba366c1f28d9885bb0fbc6d342d79e5e102214fcd9f1b5e117466f428b8a36158a0ffc5210b0107f6787817883c722ec59f829f03fe078c7ae8f41005e0a2c5898b7502760d1414d82d703fa254a145c8bb167e3d740178f4103fe078c14f813b06860d144eb8bb505ae07f4145895283fb0734139827103ee07f43e989f685af0d141a3894b04e225320ffc29f0c7a06641a2834703fe0b5c5f68ad91e4e0b745ce821d1e8e140c4cf41e3868a078c1a64359842623fa0f1c38903c60ab458941e3868a0a3c0f1834d91fe22ec39d8b3e83c722ec59f813b068e0d040f1821504ce16d461141e3868a0d0c79a8c1506be22ec59f813b08ce00bc7a080e5039a0d1c0f186990cda07f447d429f853e04ec1a18347118a0b7609d82d708ce0d645da42d791762cfc0458f2b1ead0a7e1a2834311762cfc09d8bcf0426246a145c293179d07fe45d8b3f04763cac5ce4097805a055c04b41c38a6a155205bc03b14da059c201406f80de22ec5ad406f816e308457c806e816f14bc01b806f051613dc27d80b703fe079c35081f106de0f7c35b8932816f01bc27b80b70d16311205bcc5309f626d41d08c3080df13d427d8af5038607fc4da8c31016e308462983ef00de3114204840d14dd01be0e181ff00de314c1d88c6309f626d461884f71e5e008414f8c5d08d216d43a1406f95ea00bc14581c303fe02dc610834d09f626d4618852f18422bd427b84fb18a60fbc16e83710dea3cbc16b867d00dd02de27d828b038607fc4da8c31075e02dc62982dd988a13ec206897085af13d427d80cf0b6a3bea0e1c2d71842070c05b8c4483870b5c61082dd186213e427d81c30a5a04245a58f1d075e314c62e8c63081a11a452441c395ea01cc16b8c21005e0a2c0e581e70d420b74618835b078603f40e1800d009e040c4fd8b8e8787246402642d795ea00bc145852f03ce1a840f8834d16ee0b5c622434d89ea192427d8b4b18ba117422a804d18c626d41d8860511910b5e1b983df15f50a2e1a68c310986145c1458c451c9a264457a823d17510a2e27d834d186226d40818109042a314c26185310a320a2c610803707c20b5c7af84a6869b0a2c6108037069a0424081804f07922ea411e8af5132e0f0a1e4c34d0206013c084828b184200dc4c883c3988a314c1f0840d0cf238b41e1434d8516))))) (q (q (q (ReplayFast.packedGroup 6 0x191408a88810b1e009c32a81930672273443f411588fe00940bb8f9508ea2152013c47f004a05dc7ca858f10da03543d68505004e005c1b38645067e19540b78115067221fc4e6819d01fe1a1c22a8dcc867311fc01281771f2a0ce406a87ad0a0a0d8c1b384310e4e11ac6f14177804a11fc704865b0a0905be012836106ce05ba06ac02508fe029476a80d510ed05be6778ced02d3115c6ee40d588fe009476a861d02d2044406a802508fe0d841b3887f100610c43e4816f03323a5c2ee82db1c0a36c20b7c7c9004a0d9c40a82d11b6211fc1b083671c0905a623f80251daa18741b0836701aa33bc43f843119d611846ee40d588fe009476a886c814b14942e8408f88a633aa012c41110aa104425380a501aa11fc20988810cb6009400b87c900d61e2c051858f067213c41b2836702ee05a40b78107102a023c2ef865d036a0b541a886e10dba1b3439c82bf0c1209bc35782fb10fe183c413441388fe0d841b185370822129c32d80a48823104476584a70d160292208caff08fe18e425380a510b2120442741bd863a104a052c877014a1044047416f82e605bc38640a590ee214403580d50116009400b81bd10f61e9c052831d09b2104c439428b836e05e40ffc19d0271035674c847f0d120a2c06a83df084221b4240888306ca0d9c0ff84eb09c2158473086ae88430a2c42a418f86c20d8c34040d58516215406a828b0d1211fc1b083630766158432d40d5851611fc1b08363031e03541d98854867f0c0418e869686730ce419f85dd0fed063e145888081ab0a2c21087f70d221a240c7826f01aa0b3e035885481ab163c2a5836306ca1e2c05880d5084e219c20d8419034a191c16787490b52195444342cf8162163c347824b03ea0b3c40a8b2d0f91035626085ab0e9e1a0c36d80d5030a06c43d684dd110e21b4719887e88430a2c2a584210bba219c35285af0f151a9628d806b0ac9163e2c6858f10ce10843fb469190c20a2e23f828b0d121a2e427848115fe2162344c47f082e1412340c5b50765141643b847f10a20a2e76583610a360d8c57f85630765063e253828b031e1e9c0dec85110ee3b2c26f81fe831f0a2c0c781bd0a4a221c282886d0d221a2435281110bad1416282865b90da12044414505820e023c18d85250a42146c3f1447586c20d8c29b41bd837a21c4240885b111219846fa41bd88fe11d424087a5037a137c28281fe88eb11d457f87b109be218a23ac5250ba2196c1ef836506ce11d427481071dca023c183879c88eb11fc25d428b88ea1a2c240884f0d0211d42f9847f06c20d8c765828a8d0311d4345848110d9196e32d868107d21a1a345c4a7031e21dc43d815508fe21a4348831d1c92023a23ac4a7031e11d443c886902aa1a443458697820e023a348c02706c2005c34486971b021a44671447588ea063c3568e5315fe023c18e88888d5b11d40c786ac8d4b0d8c1b386a48d5b0554343869715fe21ba352cce508d2339a34bc027002e0d9c34b447582aa129c0c78027002e0d9c43b84750d0e21b434bc68908aa360c6738691855a045223ac5250a42146c441810708ea023a345c3190fb91a261b0836708ae118c6e0468786c20d8c1b38dc108d236ea340c36306ce32942348ca88cb70d8c1b283671b8a11a46e344a788fe105a23ac3190fc5063e0c7828f0a4a175a21fc657069508a6039823d0ad608a220bc36306ce1ab20c7c68108ea2004153852106c20d9c253868b08d2063c6858c9119a235ec01789ed17aa1a1c34487170d3e10fc285897f048a362a0c7c4a7004a063c20b8ccf198631a477a8331047a084c66689991991105e1b280e50cb631bc6878bd51cb6105a345c36106c60d946c68d851a1a334c649818f0a5e2dec72d8bd4894f00941b083671b12344c64a8cd71afe129c77a8213047a351c4cc8d628d0314941b3868108aa118c2eb82b3054e335a340c52506c20d9c2eb82b3054e334422b8d888cd7068c3274475856611d232dc52f1d0519462978c268593179c1644633828e0bda318c0e51801188614e85fa8bb713c427784428b17098474b45378ac20eca23ac027002e11d219dce2d06e1080e29b820282c30d24136408f909220fc0478ecb1059023e04787a1038a07fa047c33b0bba1fb419f808f0c6221142ed865302c220fc2c586210c661b5476287da8c4313bc279883b0d8a20ca2c5c83f0b1620dc08f86508b1718c4422865302c217743f6833f0bb60d9c1b2881b1dca20ec393883486770d941b3860d0c4105862ee87ed06c60d942c58591083220ca047c1ff107e023c3c281611d5a21120b0c83f03fe196c419866b06ce0d94772881b0bba1fb42c884f3105e13542ed833a811f0d9c1b2883f03fe196c419866b1dca206c2ee87ed017220bc26a81b1011e10940b0466b907620bc26a81550bba1fb41db872b0e521c445b1842508461e1442184e91de5196e1b183650bed17766dc82610bb919461b18367091e11da2eec5dd04be36e2322c7ad09a621b20b0c691011e05822eec6450a42161a2edc36306ce17742ed880b0d4a20da322c645107e1e14328884909b220ec73487a109821f6c402865315fe2112328ce69004a0d8400b836501461022246c5e5091a3a2a322c01f002e01b441f84990c6218e61b0836305170a2c1d944218b461082318caff107d) (ReplayFast.packedGroup 6 0x10860228c108827011462a4411808a31421ecc04516fd0f360228bdc869701145a642f9808a2b9a164c045186d09ce0228c48843f011461441e1808a31320efc017048e009c74d41878a460912093c1270fc1061601387ff043a1f4209ec0c11c2d03460ec81d505aa0b2440340ab808a2ef204fc027048e087c132813d0982027c7798310813f02ac210821f004e20f4412821d062211d404f813d03c20d3405582730842009c32b80d10dba1a3c3698c051d1e207c76287a2813f09cc210802703a6148c0eb8185043a340c1a685831cd20d2c04f8c8b048a077c3e34185827a02ac23a8185103a133c41041858156148c0c38582827b02ac0c2813d0a46160c1a681879cd220920c2c27308ea108401381d30a46075c10e84111a0635bc2c1834d080e10042d383df191635b412281df0a5e35c429a89ef15ed04f6055827308ea108410f8027027a1e7c3cd821d0c1a195c72381851ddd04f60c380ab04e611d4210821f004e104c40c821d027a3b1436c86d70da61a4c35e87611eda0f343c1884105f20f62209c4750e6a1b7c39e8273048611d217cc0c11c160d320c3c21f084211d413980ab05f2009c3cf87a90f36182c10e8e110282061c36c86d70da61ebc36d86bd0dba12a4602846b076a0cb43d142f9815609cc23a8421043e009c17c88391046195c10e8e3e85f302ac13984750842087c013860b027e0be440c821d1d8a1b6436b86d30d261b6c35e87611eda12a41e68783076a210419683d9980a20c217cc27307b211d2055c27308ea07640eb802505ee104c0a380ab05f2204420b879883c307843d542f9815611d432b81d903ae0bdc0c982f90c6a18240a3802504e61204777862303661db43c886e705aa10fa240c6570982140c06886df0e7a1eac31181e1899a21f2055c21f082620240f081d903ae0bdc0a380ab043e064c17c8635080e140c41e41e184e6108410f802703a6148c0ea82450f7e07dc0f08cf684e711d4210821f03b2075c18d832304e618cc3cf44758842087c0ec81d7108e11d41818319105218cc3d944758842009c0e9852303ae1f3423a81f7102e104c414821d1a0608541228d7088eb11d43c7842103a607540eb8cf71a8608f406d8c8288eb009c10f8e7288d7195c7a287350eed11060228bf488430d2c210821f08d6055457587e508821f643ea87e10cae1cd43068ef30dbe13043b7446b869a087c013824704ce1e4c73487e08697087c013824704c903460ec81d5069603443e34441804e091c13344218fca07640eb82f7028e1e4c10f8421063a1f62210c1d903ae0bdc0a38025043e1f643ef8793082f13341ecc1b31595087e291821f07b1104e0ec81d503ae0be417b863f1c39104601381d503ae08741878d4287b3009c123836584d20d8e33389d283f31e6c0468780824f39a41a640d185aa3a2440940af83b207547444027804e0c4413081f90f120c4401381d503ae097c0fc859904b602bc068886a815f009c0ea81d704be07e441e87e10b32096c05787ab024e1d4a068c83d036a1f84057836301160344093c1270dc6221432b8f6a86c720f40da87e1032e067c442865706363dac36f873d06c613042628dff02f621f40888025065d0d8e32b8ef915962094012887c86c3344468c829519890c4629185828613353c10a8db684eb07640eb8a9a83f3009c29181f90b0509ce3ec8847061e2062138ce4904d907e6130801d8cca007400a8df500d9009e013806b0fdd07860ea81df1906085465641df83aa075c11e8d43042a35c2013c26503b207540138e890fd1009e0e08309004e1fac0ef81e10fce0d9c3fd87950f9e183409e82210ef607e4349876b06c21892110c523043f098c2c141f99eda130428087f483c3009c1b287ea83bf07043db87f90a460b642c180270fd61dd40ec81d3004607540eb80150cce098c1ab87cf0ef609c43f3832b0f2a028c0468c811912323c6388221043e09d413981e103be07e2138c27106c50c2601387eb06121f9c3fd83110f2a0d9e7b38c0a8613009c3f583090f9d0d9613887cf0f6e0d8e0ec81d305a20774684402783b2075c0a98325004d054e29385d6804b054c012436189a61fca124c59d04b5090e31386290c4902c60ee80b10c1a087412186b30d6a1a3c3b482490c56187a167c32705f90b0600b80db0be1092e2d183d8831f17fc301864e822f299c46c84cd14bd04562f185488173005c30986170ab9029626384d3155d00960ec81d70c320bfa00fc4eb0971005e2908b47003e063c00f80170582045401280a506c6203c3c3876504c221343f880b90b2207dc12586bb0d9a045c428848d10a9007e42b801700d61e3200bc017014a063c57f8880802f005c00f80cf00d90b063e187cb031f063c0524115814a179c00f801703320b0408a82cf1eb2162c03642cf814a127424d88548583177474b411586922b3c42b4025814a2bfc0128855014a04540c7c49d031d045613485dd06922b3a012c06b10aa007c28d82cf041e029401282c10f863ab424d856502290b3e052851b0bce0b3c33082c11d5a126c2b2860686a31b3c34d433f8cc6197c13542eb864e11020c2c18505d50ce6789854082ef0c9c319416f9ad208f464f41159d3233f206ac3291371009e17b82f9032618d41ab402588fe105c23f802502ee3e5406a886d110e)) (q (ReplayFast.packedGroup 6 0x116c5a582b116a507760ed83b50982068c0cd81ad02f6062c5a582b10a71076e12281db09ea13dc16d83a5098a27640ee893c874b09140ed84f513be07744a242db848a076c27a82db13a10df60d68b4b16420df427a84f7074a10bc58d43a5835a13040d1819b0ab205ea1bec3e70982068c0cd81ad02f6028427c84f706fa36b4590437d8472114c22c8b2507562c52122c18b0352066c07f84c10346066c0d6817b03160a9c5a582b1051e055418f81090472040c122837d0a5a0854600437d8352192416584f5166a2d4c59c845b0576280218fc60507623a32122c4f909ee0384225837c835b062c02384f5035a091408889d0848b13d40d680fd031605c456f84f71532076c18f82450ae20b6c29c431f809a14f41f384c1009a14a41fc8ae485b7077449b41ad82222b7c27a81ad0a82277c5f08adf1c96175c5a985c305262f0a0d6c11115be062c0b880fd09ea13dc26289d905b60c9c0d6831f15be130472585d917d6181473b82931786114c5e3431f81fa2c240268ac505262fac56842db89ee044427a84c513b2062c0b88a3f05b62b7c07e81ad8bb206b40d4819b03462f8456a8453009a18145f141db83b6319426284f513250b6e16d893c83b713d44c3418b83b60e9418f818b17ed0c7e27a84f909ee262c4c68431130d062e1d285410c8613d418f831b061e062c25184c50ab6274450a89911e91062e31d84f509ee062a1d2c1db0982066c0d1817d15be312a0edc4c10336068c0be8adf01fa05fc31d84f5074a2fe423381db130e152c54f44678c7613d427b898d155e0c7c18d818b93b2062c51f41db87ce13d427d84c51526299c2ac8c3d081a30b42028c1908be076c29b43a589ea13e427b84fb074a2a3462f8a86874b068c2608541033605fc0be84f509ee13ec1d28a990946119c2adc4f5130e18ec5f9854b861e0c6c50a82eb146d0e962a080fd07ce13d427b84c508a6116452f85590a9610342028c1d180e076e1d281da8ab313ec233454b87ce1014606454189ea13e427b8aab155e10c454f453f97e62eec0b8829b163514f62518aec8a732d242518b528a6f31042518c5a8a53066c0d1817b164e03f402643e789ea0f9c27b8a7914fa131453a43e795f614a41f183e718262bec29483eb07c62be457445298a5230341f68c388a5330e41f88af915c9003e0078f42837326240dc43398672350c641823d19ed149e2db8f908a4b15fc0e9428d884e2a7210ec5cf03a506f61468289054e0bf20a9c01d02a61ee40138247013e14940a987b9015e1eec3e687b50ef2027c01381d9004607540eb801502aa023405181bd064a1ef410e8c8718fe0aec64445258f220cac13241bd82aa027c3df8333037a00943e2452399e233bc6764153851e054a290c01d0f69017e02f89948a37157c0e9440f899a20121dbc49d1eb1034e281817a812302cc0da80911dd60edc069862b081e19fa04ec0c9005102660db819d02f2026404e811a820b109c44640018002002408245158ab6141c2ac44fd8a7e39e200bc01709f911ee00b847a8307005c0c14505802e18420a6c017029907f600b81fc8a07005c7874501802e3da20a2c017028912e600b85f08967005c74044a7802e1cda248c0170a29105e00b853886cf005c76c433d802e3b6a05ec01701790c4600b8ed685ab005c2d04221802e1d2a0fcc0170b29048600b81208237005c08d4125802e0492014c0170051074e00b8528830f3d846fa417787fa2bca00ec0b102ee009c1238269003a1f820c2c2b3096505de11080b102a60614013824702ee099a0c2c09f06020ca401283250f261f943ef84170fb105de04f80d104c60cca058c177004e074c0ea80b103ee061467a82d500d60884415418582ee036c0c384b8816307640ea8e890162074c0eb818503f234040c3833c83f3027c1808027043a201c40b8329004a0c943cc8811082e20220c2c1d903aa3a24058809f004e061410e823d100e205c1948025064a12420c2c1d503ae06146a08219030e35120c2c1d7042a084c0c38d6a82ef02c40138247013e074c01181d7002a09941928367015e028c0bb81f70efe201c3cc821d011a31b41098c8882ef008c00a80b1004e091c13283670146027c19281d303aa075c0c384b919e631ac10e81f88163027c1808027048e076401181d51d120c4413282690b6a00740bb8b79064e06143bf87fd102e02c44034185804e07540eb81f7094e07740c28d4504323502253c02703ee074c0ea81d719ea33cc168818482ef07540e981d91d12009c0eb84b9102607dc67a8cf318d60b443be8185011a05dc3cb4311813e0c440688f88892320243cc81bd10210cf60e981d503ae33cc10b8d0684eb04ec19e81ae837304ec5ae8217166d049e2b085e509222afa068c0db024e03442da84b881a3129c09385b504c6076474a806b0372009c06c80d103ee2032068c02703a607540eb8cf519e60cf410e80d104ea3a440978e6081a3034440c44a780d6049c0ec81d504c63a2406d84a6897307540eb84b90432084c642823d1a8912e60ea81d7095208f46a082151ad512a664082151941129e01381d303aa075c490880d03ee3c4467a448d8b6616dc240c1a10cd50306060853c88db04ec236447587d21c021e1c5c9078511ae296897e887f0fe471d437b8b360dea022c0451639) (q (ReplayFast.packedGroup 6 0x423c4231800213fa111c00109b507ae00081ea844300042be4203800211ea0f9c001046107c60008f84816f000405b41d1800237220e6c0010bd105160008144835f000478441ad800217120d1c0011edd066e0008e50831700047b84177800229b2084c0010805040e00085c681fb000474840f7800203da075c001044103a600088c2814b00043a8408b800239c2037c0010eb901360008754807b000407440358002193a006c1af000303ac09a803d09f6000401a804d136a003404583ef0062029403784f702ee22ec07e8b4516ae0a645a4836d08d201cc20686eb0cde1bdc1c1850f077d03ae01e800114e500f60008035009a003404583ef00620a34297803d06de1bd435185fb047a0ba4583403d801a022c01a83ef051a00f42ab823d0482000401a804d014a01bc15282e9173500f6052806f15be0034297808b006a0fbc018828d026a0dbc37a86a30bf609041528bfd08aa2fe201ac001001a00d40758ac1178200f2075c0010116003427d8559020626d40758b1b162e0f84206810915ee1bac33786f7135e2cac58183c1160d042600083e682070004052806f09ea13dc11c817309c60f7c0008239001a0424244828d026a03f45c18215020503f6000800d053211545ab4035806a03f42ac80eb001a14bc000808b09f608e458d89b507c22c5c617840d0dd619bc37b89af16562c0c4898b0681fb00041f380eb814a139c037403580022b0401a8b86807b04d457840358002022c00680a500de13dc27d852f02ee258c57289b507c22b84617840d0dd619bc37b89af16562b244898acc8003073400080e5001a117401a808b051a0294037803d07de0f845728e39168607c40aa84cb1d7d00f6146800d006a0004072845d16b20db2000c0a500de0004604819a800306b427d8001136a022c5a58c2d081a00f4375866f0dee03f407581d1178503f62898511031500f65a581ad001a03f457b8b53007a311c0d141d181c613ec00089b5185a022c146866f0d7e26bc13d8b8505721a120d6c08b001a0f840e6819b969630f2075c6f70cde13ec00089b50116029403784f909ee09bc5998c2d02ee0b6c0cd89af01d6244c5c2419b811613e427b82db165606b420683aa83170efc003838681d70a5c5d24001814a01bc60481d111760004084818b16de040a000c08b001a00d4084819b0cf21bd434686eb0cde0dac0c5828d042a03ac219840d00020e1a0e8c8bb16920424633818a83370034084818b01160fbc1f081cd15ca38e40f8821903e5062e0068035014a01bc27a84f70316066c084867907be13820cdc18b001a00d40cd836d0dd2117418f8b4b18b5066e0e8819a83e3022c00683e1014a0a5403741d1811613d427d806b03530f6c446419b89ea24aa0c5c8bb0dea1a340c5800d006a03f41468b4b16a611741da418b814a01bc146800d0ca21a840f8852f011611c41988b2916a1022e0458c4f001a062c1d881090a5604d4294418b811613d427c818b093e313a0c5c08b001a18ec324818b0212181c295813508ce08e20c5cb4b051a13e427b860518b6066c4e089c3086226fa045c08b035211a4217408b8116080c08480eb03a22ba41118e39169d022e101810901d60034295808b0062062c1b886ed0ce227a45ef4223801a0a3410a8330840713ec4da8c2a83e72f642ac8ad4831700341b4845503e62d2c0c541d1801a115421741a988fe0a3427a84f913aa066e052806f035213d40cd84f709ca044409c41cd814a3024037404f8a321592006c2ab001a2b740528b2900dd00365a582ab18320a340d4864909f6003460e804f162a01344da8c07039a07441fd82cb0d8e1a1437f837d16e507361558c1d1696306427d89b5180e11a414684f5039a27143248f590e86304a0e6c0a500de13d427b8380809f10d4006c2ab009e0c7c026802d0019013e039807106e500365a582ab183203944c08c07063e040c0278bd10212085c0e681f506be19b400686990d5211ac1018b410576088c5db4529963e119e1468d3b085f2d2c62542ab814a3c64037429996a62b7c57e4223855614a20d1ce390336029403784f5034613dc11142979d422e5214acc0916910a3614a828d08ce2eba146c295085e0a6414b828d161910be2178295053614dc59c442f852a14e42178b0c8a732f3414ac2950a6f0a3c0f645298c9206a416685c3136e0a22217c0a5054a01ba14ac29502060c7c32481a9085e0b2c233c5c308a70a3c2eb442f8352066c2178138852b0a3c229829505420a4c6198b0a852b114c1478afd052a30cc59a44538c9206a40fa82cd085f02940378e03054a1b0459a829116790fee5e881a90c920b2c5db86851d6e0eba1e9c5b507a50f9e71c8afc876b2d4c7a78afc87572ccc61643a58b6a158a1bec4691c610dce6068991173d0b6e27c84f717762ccc61e42b18a5600d41b9428d9c962ce2122c28d150506b65dd8bbf081a2ee20c5c04d15d902960c581ad09ea13dc0528245098a23e2122c4f709ea077605288f483b7131426388f8835b2d7c0c584f511de13d427b8e1e8317076c1be84c10346066c0d6817b1696062c22d8465187a0fec60c418b8982068c0cd81ad02f6062c15881db048a0f9c18084f507fe175c5a485c30a7e27420edc1db05b613d427b81dd15310b6e1be84c10346066c0d6817b0316) (ReplayFast.packedGroup 6 0x32ca005c0db0016098c0358015013e0f7425c8312802b00540358378802b002c0fd80150afe0f7c2db85b504c2169c06f80d9002e1d94074840904020b0c7678f070116019c09042c385863c8c19c85350a9631cc2188217069908566a482151b2d03a600a83fd001616d400b80d901be07ec2bf83df0b6e16cc13085a7019e03a41618f2306460db401b8ecf0a620f6c10c834c81d314fc4ee8ef10ab6020c01080e9021239b477484331dca13921b6c2c31e460ce42ac832281830dac1e0401784c2015c06f801500160304779840904020c0c0bf80b10016005420480d903f6027c1e5801682ff027c0bf81810076140a060c00b002a15fc03580df01b216cc060805703f616dc25e8b93013e0e44033836c87231c74571438187220e4c25a43239a0631cc6938d230856349211fcc7b047e341217bc24104763232166c2f105990b0e6518d21047a35b2090c519013e080409083230796003472a82c305ed0486090838100190db628c8323096200a40a58e5486b70674044812083f73cac0fd434d992e345411e8d64860735bc655823d1a51005600a80259eb6174200ac06b06ee019c01280d901b6037c2da82610016098c04f8f2d1eb60c0c76781990b0a0d342598015092213a21a6c5730a7e0efa00ac09f067212cc00a800c864705440a7861a861b0e9c08a430386863cac18181fb96762b5c11e8b98804b00947ad85d301b6002c04f84b8830b0e842be8c7481a30f8465e402581b2036c06f85b70b6a002c04f806300ce0cf40fe817f026a04ac7008606802b14e4261830c8017098c005834d03f63ab406881bf030a008c28e801500d62da43b2856306660094797806b09ca036c69e40d1866e03443e341fb801616d41a6857f077e197c1ad8501037e0f7c2d380670aae04d409785410646087429881fb06d90c8e191832e873f14ac2528550864739742eb41fb83c606e40fd843106450d6e130857f03ae3cac119850104dd0d3606d85b5001601ac7568f5b1e5a0d34033854106b603641e081b912550d6e03381bf0cbe03641df86070b0a15cc32584b3001909d61448aa883bb14dc0c741db9aee08f466040e187e20f8c1f68cae816302c40ed81dc81632a7c0588a98817735d411e8d36816313340ed88ee815f00641cf409383461742005c26301be0364033800b06be02bc2a0400b80d602c403580670d8609d4131806b012602ec1a183331cd2127c00540bb8126098c033854104c2018c104806b01b216d41e08ee9124224ac4b38a24812709d413180670a820f7c03180d901b6037c13085b5019e047c38e80bb06863ca479981e306660a3c0aa811101a607ec1fe8031080600a4070836f0dea1a3433e8101012601cc58c4275869a01ac1bb895b04e90c36493830d134109d6196826100c60824035806701b2036c06f82630b6a169c067899d09663cb42a08403172600340148f2903c604340fd835b11a209d2005c967001507360e686ef03a516462f685488b1f352c68b82151b41162e10b821919f115f61d08922895312a463844038112140c0a7833284eb003413a8bd317b6100c5eb45798b323c522b7c54106bd15ae2a083c08ac703443e0455d868600322adc23501061c722a5c0370a9510b623883ef0859156601b85350a95155e78e86068a9708541ed453987ba051c29c442b87ca10aa2a0c063067a0dac199453f846a020c1e0442b881a10ac3898b2a880726bc20684028a7b15ac03a840d1eaa26ba187c4b109c90c360fb89f0816302c43e0403d823600a401e813886070c3418188c7061e234a191cb5d047a2eaa17ac2f509010c0e181831b11990c3618c8323061a283229cc539144e0c3c504453986360c0c50845378ade161a294c2f10595149e1788ee28a2706940cb83b10271136e2b7861a88f7185c309851a88f3136c17f41f388f207ca05dc9dd08f63cac05d800c8a230f8465d44ff8446160a119c57b046513f630c8bf089f7088c30d42f38346174a119c2f3046506b60d68e6c89f300041ce44f79c1e112227ac2f100690bbe31f82ef0595139e045820e809338340248e9c89b715bc30981d2899711142f681d281ef03dc73644bd84f60e6a178c5ef0bd6074a116c247004e0d1c11682f10236003225ac505029a12f2118c1b7046112262b981d288db11b42e9447b85e2020c79c447985e20032233c34702360bb221ac07f019910ce0db8178886300c41ed4133825a04cc00642c580f2028a081c1f50276040c162822303a510be0cf819702f90f7621783dd119d10be18d831911b9100e38a842a87f70a8479243e78a660f6a1eec323144d0f6e2958b8a878304bc09b800c814f06bc05343bf8a022afa06ec5030019035e06e80d7001903ee0cf81a501f50ed608d8e26875702140408108870f12d42bc83dc870312d41ee437d8a0a12f21b9c14d079602221b6c0d900190a6e14d82a10526335214dccdb053635f21b5c14f029600a21afc345023a0032198c2fd01f10c7e086811303bd0bb60df80bf00190b6e7cd8d5e857f14bc61742b983be096a02ec05d00b20032155c52f05d90a96094844c8533108c4c2429782c6003214ac65905b2153c15f86cb0bf10a36041800c837706ec0a3832702f1017e2eb804b0b7a16fc13785828003000402f427b800213f2137c0010a4d063e000818e8473)))) (q (q (ReplayFast.packedGroup 6 0x3d4c06d816908e212bc14f82d1011e2942168c4e51d66129a074c06b05a20de407442d180ce06fc06c817681d301ac0f6806700c60d840df8139033a069408c811f023a0074783803d0bb2071c23e8e611ea603d406d81690cc603a416d84af096224a416889be8963002c257801d053e2714047829b09ca17341338eb306e512be1308a50894f13941b984ea853f33f4495426184c20a7a067c277019d0b4616889f286c312240058360894b332c6ad845d1aad0f0e1e189288913002c74f447f9326134c45b436184ca180c2ff84fe85370a6c1b040878846021c24c43e58426355a0a7c14f1a390e3676f8e67046e185425b429993060a644c7414f9a7e084c6b040df829e037a116c24f04590d361c68314812709942db809281a303441a64125824a3d32165c5e705950c7e0cb81a5063e04e216ec2171a710ae616e818505720864068c0d107c90ae616e818504320d3207dc25b01f60ae21dfc5b5077d0d4670c8350811f11fc0474387864e3c0a1adc65717c908be061822e84b315dc12c4303810a0e1a0ecc1d70911040e0ec8102848b091445042f7931e2cbc448423f85ee08fc1814125833a069409242858ae2160a076c0ed1766129414242cb86b60b2a12cc2591c81095e12b826a85ef0bdc181446980d2115e032802881af18dc06b41ab8356193470b438f871e167c20c44239c2e106c2cf839c803b00743e0414d829a11a21e1ca530a9e295205bc0b702f10cb607b875a81c3038419641d181022552070c0e1113e108c452409d818a02720b6c3c308ae03a425781d082cf05b40b3800c824b022409243e59ba60f9465a44a58b96395a24fcd291e36370a131c26314e9109e0188c78851323dc445842711d1035e31f86470c96035a078c0f1051112667218e0d01950cc61988f3489031a1470683b288e30c9408344698a0a12fa059c973143e290c44b8a570166291a22bc19f035603a2219c54d14f910c67a984be85e30bc43af428d80fe0a32216c01317410f56050809b02350dee0d786e484cf13f41008ee4815f0dec057413b84ce04ea1adc1a506b50d4672b82fd07a906b61ab8168835306a4497401f89c606b400f42e385c60d440f4408b81160262059c0b30e1d10ae15985d8885337842348df087db075c1f6821d068d0b4e496891d05a6245a207cc57019d07360e68966845f08bc12d440387be1622065c5a30196096a1f8c9af1b510fb62bb857b00990f7632a840e874310dc2eb43478c020ce21a0c5e5157d0ce60d185d684cb0d0413243178cc60c5a190c3390b050c5e32f826c862b129c20c4267862a289c19088ce84cb0d1c0b4c26704c9023e677816908c2023a0b4ccef02d2148a18ac317062a237213dc27b073903862148a0a802b005407083dd07410f8e55888a7084e2a4a1f0c5171cea0922133c00b04cd03461f780d084f7395413d43dd87e631da0cac19d03290a1e325863d0c0d079e2968f0103cd03d635385c301e303d4078855d050d0c8e1918af687b716940d143a199620fac6e74391996e0fa46ef434d9bb60d346f5436d8316139a197c32f04010d161a284f4869b0fa466043398a2e1592197ce431c310cb644e8a6f084e29ea191ce2d160904164a08105126906560ca8178852b177c14a4091884a02420f8c07703e107f604f81fc828b06dc0a240c18ae203020dec5c303790c7601b8ebe86270c4c29241878916061a189c00b02a5022e0fa808a860f002c13242ed883a111a163cd9f1c5636a2161c1f90a910b066bc8de51aba37cc29e8dec8553133c47c4263837223ba130c26119b2115c6ce426188aa118c66e42158026066a0fdc52903aa0b1a070c0151bd232fc1f48dd8802b038400a40bd813e02f20fbc021029e2cc20f1c10d0271073608f89cf0c9607320dcc4d109aa2a7a09dc8c113660c744e44015802a374428840d7899600d2067c2a9037e0174176820c813301741064095829204ea039c4ad09c1002e0058263012a240c039890f037e0c042908317063a0c1c47e88a9120204441a181470132035a04ac00b019e098c04a8ee9093225aa067c0951dd21264039800b03c6025400580731dd2126406780730602002c29082c0812b098c005896d00e6002c0dc8073001607dc0df80730602002c2908261022202644a88993012a0c1c4b4814701af035c75141f793260c5c4ae41e392fa0c5c4ac41b99c6a264a09dc1a10902051c27d40cf92fa0c7445a40c187f2161a04ac345027607dc4b2407380e6002c4828073001606e2039c5b500d6078c005826312f601ac06d80c1001609840678d93192e365c03983791b1d01ce1f780310a5611c437a867d012a2dc40398d65040236420f1c06b1d5a07ea0a5c14b1a2a33dc10b8d2a8297085410c82131aa5049e089810d0051037e0a583668183037c131800b00ce018c03580d90a420cbc0608ee912ed03061a180c081bf16d4093800b0a42098c06f80d900ce15ba0dcc90b09323ba2093c3131e3a0c4c09380db04c6002c2d380cf0586078c45d81b9123e2fa45ed8ad30a5610b2189c06b1dd207ea093c5b51d5a049c0fd42c38016148413180d900ce15aa0fdc00b12ed049e24e8127001614847ac85cf0bc61614292832d0cea2262090cedf089a13f2045c13b011503a613d84f8802f13144c6400b9176002a00acdd91ba2) (q (ReplayFast.packedGroup 6 0x34e42958d2e814f14b42978dda8003167c20c8395072e16dc1c78e850356145c2c3840909ba000413d40a18866098a04ec0db1f1501f601c807c8133388c081812880c301842a3839d08de0e6c45881d50c06088c0e985bf088a168c223409185860c4a021c0430dca01dc02082c504ca0422021c1110085020613681690b32096a00bc017132501ee0db813900fe0a2a028c1b7003a054c0be818100f2050c01c8456809f00740a981b7093a04e4034811b009e0a1c730847d0e1a09b413486630c0e068c03785e303c5013e00e81b7093a04e42af870d1836144c05f8268800301ec0288001028e0d0c0db801d02a604e40278ea300720f545cb8f4908f6066a027c07b00a206dc00081390e1a069430082eb028e0d0c00e815301ea012c13b85d708f20d1c0278561159d013e0278e210b3208d203dc001036e01443868343027211f473081a500f601fc0408ea30cbe0ce2040c1b7000201443868e610272069403d807f0376036203fc01d02a600e41ea8b9680f7051c7a4809880c7260c4488425130901460858001028e0d0c0db801d02a6017400c80df00a206642f38ed3067e181a028c343028e042402881b70002042c087805d00ee37fc1c3801d02a6027400c80df00f6044403f80810172018a040c1f70b862aa203fce611cba07da03dc1b70686051c085805d00a201ec03f823080bb00740a980ea80a300040a3801d02a605d4083805d00a201cc0b98175021e04440858147068606dc0ef80b680e70074135405d821e042c0008147068606dc00e815303320d7c02e81df013a10d47698e611cad01460288e0305f5014605c8e60800304d40408495093612741a181b7003a014400080730122138430c8ee504ce0f3c125818e8123007402880911c860cfc040849b00e6014404884e10c32390c2e180a1023a0e240c540a18686020424d8073036e014404884e10c32390c00e849d092a0004772832f1e920b3c0788415006a00740f6826a812301cc040849b09c2014424a8147036e0d0c24e84f90b3e18640c74073803a06dc24e849b092a02040288001028e0d0c0bd80d502fa045c193807301222b0c27c81991e09024600e800f036e045c24a849d02a6060c0078423083217dc12b40739dbe01cc050894f0121028655482a30c8238f420c407386863cb427c4001828e0d0c2268001022e112c736861909fa3ac428c84f9065d0006226834300e6138425582ff083a024427c80010a2e390421140918832096420d40518102125424e81b7003a0244028844d028e05ec08b800f08960e6430c84fd065e3ac2028c0910142069424a844d0102126c00e8147068606dc03982ff051a093c02840a1892a02041a181b71eb603da048c0810936007424e8147036e029c07e835f0232028456383270652024427086191dca38647ad827481230ca41938301028e05ec76f80f500860a6c0488958814f020400e8147068606dc0d280ed014e05ea076c081093613840e88ee4814305f41a88ee509c1026607a82fe81030204194834300bd020624e801d036e02040a3817901420d0c0cd4081828e0d0c085810f0266077c090849d092a043c0a383430266042c0ef801d02a602740408111036e18cc076819904ee0262090c12d036e0a344ee408182e205d469e8081040204847cc82d683e3162c2c741ed8bc2178c31f8343092a126c24e831309d61f5c27081b709f207b417e84950bc6007424d85e106260d0c31f84eb036e12743eb84f903da197c17585e70652085413a41ed8ae60cbc73d832c834306740d081f283c7074c16a822e838f19041868e60837f398423e836c82ff161c7ad856d03ba1742053c039014d02ce44b8a43148e10940594091812226ea0bbc1971d99059e710803913b601b404a81b70149059602a83b8829f0d940b4414b803a042c2164145803a09a2036c01d00d904ee04e85b0822f054c009801b1ec6034a048c9bd1366224c04889c281d3347467f814e81bf04ac0a240cf91320dda066c8b7019e033445c40d9803a09b2067c8b7019e22cc3ac88b4819f22d41a485a7159d033676588b4817f3cc41248582806300c413f8efc817b08dc11a81df0441021e1528330810b004c00d806c80a30144066406b833a3d32033cc5706f9007613280850039018e75385d70c020f6a00ec0db00ce018c00e81bf00d604ac08580bd02fe059406c810880d701ac0338063003a06fc00581fd00be0cac06c8169048e009c19e846707820d7c38e8021010e2b8c1bc80ce817b05d405e8166803b099400e8085801601ac19040838232078a00ec06700d61b0c0df8063003a02fc0338361048e009c01e806b010a0a3c12e80e9025604240f884910472037c04183050912071c45d82b3094e045c00a823f093d03a600e808504ba06fc03180bf00ce0d841238027007a0084035800b02721c340ce811f010e2b8c067c0cf08fa103c1238027022a08bc10e40cf924222ec7a98261078624a45298a5513e6293c6d08d1f19c20aac14a4085837e007405f806706c201ac0f681770272067412e85d9038e24ac19b813b019e052a00ec0e906c205a4724829f01b2042406d810d025601ac033800b003a0d9c248808509ca34f42c4429f80d60de407481bf06c21c347838139023e04640d2806b00ce018c005801d007a22ec74f81c71cc2) (ReplayFast.packedGroup 6 0x140f040039e960f7c0028047005a13cc27784f1080e0ffc21081e108220b2422f80030a12141c1dd8e130705000e27984ef09e2000c0d08385000e0ef2002c0310cde1cfc375802d008600141398047084203ac79e84130a6602dc73285f31e7502de0b280b6806306ac5b280308087011c210802d07620074209852b16ca19bc375816b07be2bdc1e8804281d700b457b80ab9c720d2a002c005009b1084023caf90059002601688ed0841001627984ef09e2011c22a804d087a10ec0028008809b13cc27887190ce61be43788383070a141c42e404783c2011c22c845d015606bc38c86f9009902ae022802d015610441568df6808f011c375866f0e2e3de4075404789de13c4023843d08760014091c50b06e1011e38c86f9008e03ae0f0804d96ca06ac20989e7026a2c02023c1e103321c6437c81ab00630f644f3841280130024285833b070900b60758045006200b417c84ef09e22c4405580470882013413980e702b210f438f86a3027613c4026827309de0564075804500622c4405580e7087a1c64391871f0d46011c220802d0be6048c24281e0809b03ac0188047013e01142e08f1f02be3cec256804d082505660758031008e11040228b11015600b417c84ef09e2039c2dd84550886078438f86a3024604ee2ec82b5079a0d2c12086208247181420983cd052227e40df4047808a18bc0c681890c5a13c41808123085605d41578aff155623cc7548a94806303ac022802d06d213bc278819b006204ec22082b3008e048c1a58273057e1bac38b843b0b72175a09dc031082200b41b4819b01d6011417c84ef02ba135c39986f1057e06fa091c5c1175900c620880eb008a00b422c82730b822eb4220841105f20574016845904e6117c0f080eb008a1704790821f06d2066c0df802d05f213cc278852f04822bdc01886eb000e3e0a075c12304e6170401682f909e2060420980eb0276174416485f30c0a0fa47be81e10e0e118c0cf40eb8302104c091827305f200b41b4819b082205640758f3a8303048c139802d06d20be4277852b02be066c208846502b2089c5b3415f805a14ac17c813b08ea0b2209dc3fd0ae229c401081a682470be4016845d1ef21c6c33987050e621bc4091813b07d2256c164413b85623d2c209412389de0f7c7be82c907fa3dec20840eb89de13c42f9860503c2118426b84850e461cba026c4170099035e35c8ea502363a7a060c11b0ba100b60dd82f908420114016874108220564060837705f210440ac80c109e613bc27880d701d6239c472848b02bd03ae17c841102b213bc278818711be23c4164815f042237e421f40d782b213cc27888e111d21eac47983eb059215c406b86b0818313cc27784f101820dd407588e90f5623d447983c5070219da075c41109e613c424b8f3b04e6116c471818711d5030627984ef11aa236436288d6805b00b470a84f309de13c47c683f709ba137c1ba887d151a2a847c7813b02460d32016c1c5051e055417c8045005a10440c08301054e0cac05580e30182063c0d180eb0e15063e0c4862d031e0d3c36f873d0c5e18b42c4861f07ea29f2060c3eb01820b220e2c1c51e3a07820e2c0451f02245413941bb85f206ec4ff8420837f392c1a541bb843e1084727891908262d9437d8705034506be2dd80e70bb506660cc8b6a835713cc278838a83470f7c1fc8f7d0591068627984f10e061bdc37c86eb10ba0e120cfc7250909066e17c841107e610820ccce2d16c9010e1a580430089063e2798a29145a13c451581871439060e034806506220ed20bfc17b038a05aa0bec033184905ee00e8fa904e105e611e81ce82e705f46b340b787be22ec1d680b702f205cc0bd83ef02f905ce0b984a8816f163c0f880b682fb05f410982191ab105f616e8cfa82e705cc1098219190905ee6b383ef095105e6714807700f204a20b9cc7d042e31aa076c26501d90176132805c82e309941d5416d84ca0a320b5c26502fd059e13281dc82af09940df414784ca09ea0a1c265068d04f613283ec8267099427f403d84ca00f2096c26505e504a613283c080bf099402f412184ca09ba08dc265031d04661328222822f09940f5410f84ca06ba085c26503450426132871c814b0994052404d84ca013201ac26500690036132800c8207199426c8eb88203159c2e8408d92f2023446d40fd9d2a30cc74a80fd054e041a07ec19901fa08140b440fd9d2a03640cc865f003a054c14081f9020503de2e6800b158d03d6132828d0079037613281b701b903c608e820281a7126c2e8408b84ca0934119816906a60d54069808a81db0efc0fc818e81d71a3408040df9962055c6df40bf8a320a0410740638532002c0314023804602fa06ac02303c5034e0cf81a0818b167411740a38082028c0b58265052d02fe00c8372817709941bd40b988fe261a015c1b701a5007e05d8cbe80030e3c1bc85170b063bfc000801f0b3e385c0628197033e10641ca83970a76151c09e838f035614c428e85190b4e16dc79689db0812175c0b681270be6066c0158aff1256294405c839f03e102e6252850d0426331c69840b787ca34c200fc59f1c2e03140cf8419072a04f41c781ab07be0ddc5208015171a16dc0428aff003d00062cf8419071e04f477f85430356107428c82690b6e059c00040a7814e))) (q (ReplayFast.packedGroup 6 0x2042df81c1020e006419a40298ac2013c032806902a600a4041851b05060cd403b40838b3a050a03dc49d01fa0c5c032807b02a611f4303825b063e012c280407b8d0a055a027c027009d018610c80a880bb00041d94037806e0282028c517015d00ae028802b00d20174195801d04da01a40a983b502d206dc0328061018a01ec00e815300ff14041db407b84da05a42cc809280c31c34342820f0a8a2afc059405d836e020c09c870d02fe00740a9819500f60adc02e81bd09c1014603481ee805700740a98069036e014407f8065005601fc0d285030b261c341368081001210e2013c11100bd008e088804e802316d4190400d8022008a002c01d02a50006000849b1d3e174433285b30215000606b816b0b66002c0a9857f004e0bc40978137026a22ec0208001000a021471080930c0617fc24a8117021602442eb8ae300ae00341e28471028d003600581530b6e02ac1ff83fd060e0034797838d0aaa3b7c0de8ee6801b12647218543001900060008005893a024a000c027117601040308007062617440008004800f16f40034061826e01040138057014a01842de85bf091901860058153062602442c88278800b001408a4027804e015405b80d2804f0154013849d0165009e02a80b7004e018431a80c080c301540b280b7004e3c7405680b30bfe046c07e80611e0e390c1298129060602541878408815b015405b8027015902de0ea8519041e147c2e185268167176405f85d0815b161c0b388be8157042c2c24019803a054c00c8069045a0bfa054c92d121a250c05586690152244412f894704ba223c4a480b312623ad445681c907ba02b2059c0ab0152244412f8402815302a44a18e251d96251a056c4d9127d02ae06c8943015622b44a48e6912622494005888f036a243418d84c913ca24fa055c90d124a2524005888f015a02ac49840ad836a0d6c36f873d0632135412140ab928639a445689390016223c05581031f5224fc4a4848f027e24ec5b0872d0d2a3db448640ab898e250c081893e8153007444740a39e5a0832013c0271bf5026e742889880bb026c1da81b702c6052c02e403783720aa4131402f814600dc0178cb08147109c697409d82e2049a04cc5c109ed023e1d18b68806b00d409e8e608117111c105841e8113007477d407d889e176203bc107159d018e1e38314807f041c1b18e9e807b0a9c619401980ca01a41b5400d823239ec0b68f3904a20bd40064017807e015400c8017003a054c136826904a6018c64f803902ca12040e0811d021e00f2031c0171b3e01f445d8d1b15ee1bd433e86eb0d56006400e8269048e00fc03b8d69006e08f4112869d1e360b941858155051e0cd46ca403f803200740448dab1176346c1368269061239240828f31019500660478019193e00e404e85a7002e367c03e80891b6e2bdc2ac86eb1a9e1bdc04581650766151c74e8579090216dc04c4019802e367c03e88bb1a3602246db85a70ab2353c03b8d69047a3c6c14785b700aa055c2d9812c802f023c00b801d02a600644ed818317dd006664f803f0d86005c00e8153074605ec6d2801900aa26646b48063030608f420080b91b6900660448db70a5a02a405185a7003a36ac6a78309038606a439f83f90cde0fc200bc0191d0a36940518fa9015236ac03180ab002e36a42068984802f0f2c1fb80171b6902ae00c80630112028c72c8d1b1d0a36947d480a91b560fe40558da90612103449a40ab880a01dc0b740638112396468d80a31f5236ac054801d03520c2403180ab1e5a3b3a055ce591a36054c12682531ad208f42c38c9f07c203c47bb40a9814602a42cb8e85083e3dd40bb40a99d0a17da051c03f0d8600740bd8dab01520bdc45d8d1b01c2101405140a98746390c0a240a3993e08f47988d68811f22ec68d407d86d200746d583df058e0fbc03e8c9e8113022448c8d9e811336ac2da83a91b4a22ec68d852f006e0074136808904d239246a78e4301c20f7c1b786eb0cde26bc1428da8811736a4205841d165627846b44017802e261a044c01d0d0a16d47698e870d72095418b818a80f30a3c02f4077803a022c126814e80b716cc0494003815a000a029c16d011101360c981fe808f315c73a404583821c32021c13101e901061d88605020100c62e182a70ba9009e123802705a900b6072817c8007000c0c840098b6a002c0a98009157e39841df847d0bc2178c2f285710afe02a47b1802d08a200c457c804b00823dfc71440419ece12ec75d80f7016615d4088808e8063002455f85e50bc2002c0a983bf0afe3d8c7308571015200b422884bb0eb500b60a484308013002c0a9865f0bfe046400480ed0b0e00b412f8039006203f478340318626002c0a98091038e278a016c00b02a6197c2ff8119001203b42c38313060e127401c83b91c42021402980c7017a0f5a004c5ff000f16fc0904005892a0e62001c00503c2000c10f83a700ae0ee40164005800e00140268463006100160228009000a0114020813100850106016801d02a603bc020800300ee00a402d821e808700b400e8043033a01e405140438b8204247374005800e00dc0028272806313c45d1831c800b13c422a80050905001e055802c800b13bc27887210e4a1c5c37881230875000e0018413000a13c45b286fd0e4a0f342fa8486800b) (q (ReplayFast.packedGroup 6 0x10a448440138026000c21b86b90b0615c47074013800610dc00d80131cde00540798001002d006e000801b000e000c21b8e6d07fa013435c84be8037001c001840707fa0054002812b026205140a880c300a5004e00383fd0006315c009801b0049005e00180310271005600180150112315c21b802f000e160c0108029083a005a00ac003002a17cc74f40158006315c21b802f000e3cc42c180211d4a005401980cb0052005e0398355026613b474f4015805e000c62b8301172600545328017149a299c2c686550b5a266a00bc00318ae10dc01086b9000213040168016805f000c01f80d8803b2de42044005800a11a2007c01d001d00b6002803880130014004402b800a0272014c00500c5009e0028126804b00140a64023803a02ea010c0050b09006600e800304d9005e52f8a51098a299a00ac01515fe298a00ac01514d6005c46d8a6900b2194c2698a631ca60c0400e889b036202343a38a0f064a176200bc17f14c500560328a228017009c01540098076010a003c589000716d40018007002a002478e80ce801316d4001801500b9000e000800b02a6002400183bf0042005c532801913ea24ac178805500da0b7c01d804514410086000800b02a6002400183bf0b6e16cc00a81cc80330b6449540038006005400581530afe008407b40098b6e00043b940038b6a16dc0018009002a165c20f81a5032e390c0058153004217dc00c83c500520d140fd85cb09b60bbc0d64019801200542cb8003083e032472180a2800722ec0b980150012165c20f81a50016054c01085f70816169c01183df000e0fe41ff82cd000600bc0348019051e00041df82d280470054004800b02a600842c34009802a002c0a980010b6a22ec02d865f077e2afc73085e70afe008c44c8008804701bc0b940099176016c00480010b6a002c0a98035002a17cc1a083bf0afe15c41bb80231aa200bc0018abf0bc2169c0128d391a6606141f340258006076c28a87450d46114c4fc4023805e000c4b8896f12ea0e4406882b9030a0dfc0f34019970634e45c183e71a65005600080230032001c79686750032001c2db80150b0e15c47ce819706ae013a011c0190b6a0d040038024803300542da800b1176278c01d8019068201f200cc0150016278c01d88bb16d2002c0a98517077e01f200ac5b70b66015c2da800b02a600540fa8547088e055c23680ab083a012200ace8500ae22ec2da800b02a6016c0048abf077e11cc2bf857102f6013c00c832b09d600dc00a80e9125d001e00581530afe01fc003400f8046162462b85831d4a10fc0a9800f00ee023c20c400f8b1210045e58e590b1210142008f310d723a940a9824507c60bdc14484d31d3e046c11f803d001e00b2011c3a100463a7a016c379003a054c016843f0d723a7c2c48ea51e62100420283750596010404c804701f60512020c02d06f200742c48375080a1ae47528e9f02363cc421f815307460492016c379005a0de42da809b003a054c2bf83bf000d00e6033806b1c1d00ce176841880630704567402d893a001e2e880071d3d003e15980190bb1000e0078ddb1b36000c2fa80011bad000e001800f1bb622ec69780611b35000e0078ddb117634bc6cd8219000635cc05385f3006200b435c85bf0b4e00240ec802f0a62154c3a286a300f207a2018c5b31d4900b60018d7303ae046c01a400f80060ba46b94003800616d462b83a5000616d462b821b003a01ec2b24003801e36fc00182b300bd000e0078dbf000600f46c340039b36376c45d8d2f19d211ac34f86d1054200b42f9821905c233a40718d9b1bb622ec697846b0d3619c434c86f70d560a84019800f005a17cc10c80a70396303c15e80310b061ae4752858918ae15a42b8811b07be01046e78dd7048e0d7403a8b2b1ea20fec1158179016a05041718c0108c206cc00140318b4e1452016cd9b117634bc0078dbf0062361c1498ddb0432029c79d8dd50b76039c2158ce908d61a6435f83af04fa0b94318815506663bfc74f825f0081003e6cd88bb1a5e0a7411d80111bb6029c10c81e50d321a6c3558671001e32c40168e630a1e00e42d385b30b6e154c08585f30ba100e645d8d2f0476003c658802d1b360a740088ddb0432079434c86ab1cc615a41148dcf005e1a8433d858106b20f7c5c08dd8805b003c65888bb1a5e08ec0388d9b053a00446ed821903ca1a8433d82e505ce361c5f58ce9012e0f7c18080df019a05ac145400f917634bc6cd829d0022376c10c823b03ca1a6437b86ab0602036c01c89971b9e300c1038d8705ca2fac674804b005a37642178e7d001e0f7c7a884a1094603e46ea400f8602027c00780dc805b22ec697823b01b6366c14e80111bb608640f286990d56265c6e78c031b0e081c1728beb19d2012c0aa81cf048e029c180821b080e00b47968dd51d9e021a025c0cd12be056c6ec402d99d222ec69782a10059010615d8ecf1aa900d62b983bf1e61006602583bf0741004600883d30082157c2b086010bfa0074134801904a200d203dc019028901de28f83c7069901a66cd8da31a320c8c6a64059953a016451c8065803a058202cc75914a5013e20e81688053082402c808a8043147c2b88314803301ec2af849d01fa054c00c831f07c2087200cc561009e157c07e86850052008406180d50d4e) (ReplayFast.packedGroup 3 0x40bd80150006124c0074003801e047c00a80050746005400b80030016001c01181c101b1001e00a800f000a0e4c02f8017000e002401584088013005400780050726002402f8017004e002c003800309ca003406181448013005c2b98e7b001100160018015086e003c005805f000e11dc0018017021a044c567800503821bcc011814503be05b4006400b80be0054000800a801f017c45d8003086e0004001801518ae004c2248019000e00442c185d100423cc47b384e50162003c1d180510039003e0018c57079239d407483df05820ecc202800f003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22095 : (runProg 6 (evenMask 217) (s22095,get4 s22095 0) p22095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h36 h48 h68 h76 h84 h86 h88 h92 h104 h106 h118 h122 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u118 (R u113 Z2572 113) 118) 122)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4396 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z939,(R (R Z5634 u48 48) u106 106),Z939,Z939⟩,⟨(R u118 Z1967 118),Z6520,(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u122 Z3108 122)⟩,⟨⟨(R u65 Z233 65),(R Z4712 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1265,(R Z5818 u106 106),Z1265,Z1265⟩,⟨Z2245,(R Z6920 u92 92),Z2245,Z2245⟩,Z3395⟩,⟨⟨(R Z480 u12 12),(R (R Z5196 u84 84) u86 86),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1500,Z6107,Z1500,Z1500⟩,⟨Z2503,(R Z7190 u92 92),Z2503,Z2503⟩,Z3661⟩,⟨⟨Z722,(R Z5385 u86 86),Z722,Z722⟩,⟨Z1783,(R Z6268 u104 104),Z1783,Z1783⟩,⟨(R (R u118 (R Z2800 u114 114) 118) u126 126),Z7578,(R (R u118 (R Z2800 u114 114) 118) u126 126),(R (R u118 (R Z2800 u114 114) 118) u126 126)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4486 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R (R Z5713 u36 36) u48 48),Z1032,Z1032⟩,⟨Z2029,Z6556,Z2029,Z2029⟩,(R Z3200 u58 58)⟩,⟨⟨Z291,(R (R Z4885 u48 48) u106 106),Z291,Z291⟩,⟨Z1302,(R Z5853 u48 48),Z1302,Z1302⟩,⟨Z2295,(R Z6979 u92 92),Z2295,Z2295⟩,Z3495⟩,⟨⟨(R u79 Z550 79),(R (R Z5258 u36 36) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1519,Z6148,Z1519,Z1519⟩,⟨(R u113 Z2535 113),Z7238,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3725⟩,⟨⟨(R u79 Z749 79),(R Z5464 u36 36),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1846,Z6316,Z1846,Z1846⟩,⟨(R u127 Z2850 127),(R Z7649 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4542,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1093,(R (R Z5749 u48 48) u126 126),Z1093,Z1093⟩,⟨Z2108,Z6612,Z2108,Z2108⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z335 79),(R Z5105 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,Z6032,Z1366,Z1366⟩,⟨Z2348,(R Z7019 u104 104),Z2348,Z2348⟩,Z3555⟩,⟨⟨(R u15 Z634 15),(R (R Z5307 u48 48) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6196,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),(R Z7295 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3794⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5545 u36 36),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1896,Z6426,Z1896,Z1896⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7691,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R (R Z4214 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4608 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1218 88),(R Z5781 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2149,Z6674,Z2149,Z2149⟩,(R u127 Z3296 127)⟩,⟨⟨Z406,(R Z5161 u48 48),Z406,Z406⟩,⟨(R Z1418 u12 12),Z6068,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z7115 u92 92),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3616⟩,⟨⟨Z695,(R Z5340 u86 86),Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6234,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2690,Z7392,Z2690,Z2690⟩,Z3873⟩,⟨⟨Z877,Z5584,Z877,Z877⟩,⟨Z1925,(R Z6472 u92 92),Z1925,Z1925⟩,⟨(R u127 Z3045 127),(R Z7778 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4298 u48 48) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4426,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u84 84),(R Z5653 u36 36),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1972 u104 104),Z6538,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3124⟩,⟨⟨Z244,(R Z4732 u126 126),Z244,Z244⟩,⟨Z1285,Z5826,Z1285,Z1285⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z6934 u92 92),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,Z3417⟩,⟨⟨(R Z485 u12 12),(R (R Z5202 u84 84) u86 86),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1505,Z6118,Z1505,Z1505⟩,⟨(R u49 Z2510 49),(R Z7215 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3668⟩,⟨⟨(R u15 Z730 15),(R Z5403 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1789 u36 36),Z6275,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u126 126),Z7591,(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u126 126),(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u126 126)⟩,(R Z4034 u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4510 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1048,Z5717,Z1048,Z1048⟩,⟨Z2046,(R Z6575 u104 104),Z2046,Z2046⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z297 u86 86),(R (R Z5057 u84 84) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1322,(R Z5858 u48 48),Z1322,Z1322⟩,⟨Z2319,Z6986,Z2319,Z2319⟩,Z3505⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5270 u36 36) u84 84) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1532,Z6160,Z1532,Z1532⟩,⟨(R (R u113 Z2540 113) u114 114),Z7244,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3738⟩,⟨⟨(R u79 Z753 79),Z5509,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u68 Z1854 68),Z6336,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7662 u92 92),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4552 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1153 u24 24),(R Z5762 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2130 u106 106),(R Z6631 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z344 79),(R Z5128 u36 36),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1389 u92 92),Z6040,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2356,Z7055,Z2356,Z2356⟩,Z3561⟩,⟨⟨(R u79 Z648 79),(R (R Z5312 u84 84) u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1606,Z6204,Z1606,Z1606⟩,⟨Z2645,(R Z7332 u92 92),Z2645,Z2645⟩,Z3826⟩,⟨⟨(R u79 Z794 79),(R (R Z5550 u36 36) u126 126),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1905,Z6436,Z1905,Z1905⟩,⟨(R u113 Z2955 113),Z7708,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4240 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z4652 u106 106),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5786 u36 36),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2191,Z6888,Z2191,Z2191⟩,(R u127 Z3300 127)⟩,⟨⟨(R u65 Z434 65),(R Z5168 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,(R Z6076 u104 104),Z1470,Z1470⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z7130 u104 104),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,Z3620⟩,⟨⟨Z706,(R (R Z5359 u48 48) u86 86),Z706,Z706⟩,⟨Z1712,(R Z6246 u92 92),Z1712,Z1712⟩,⟨Z2700,(R Z7429 u92 92),Z2700,Z2700⟩,Z3877⟩,⟨⟨Z888,(R Z5597 u126 126),Z888,Z888⟩,⟨Z1931,(R Z6482 u92 92),Z1931,Z1931⟩,⟨(R u127 Z3056 127),(R Z7799 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4450,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R (R Z5671 u36 36) u126 126),Z969,Z969⟩,⟨Z2015,(R Z6543 u104 104),Z2015,Z2015⟩,(R u127 Z3162 127)⟩,⟨⟨Z263,(R (R Z4795 u48 48) u86 86),Z263,Z263⟩,⟨Z1289,(R Z5832 u48 48),Z1289,Z1289⟩,⟨Z2276,Z6961,Z2276,Z2276⟩,Z3455⟩,⟨⟨(R u76 Z497 76),(R Z5220 u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1510,Z6128,Z1510,Z1510⟩,⟨(R u49 Z2515 49),(R Z7220 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3684⟩,⟨⟨(R u15 Z741 15),(R (R Z5413 u48 48) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1799,Z6282,Z1799,Z1799⟩,⟨(R u63 Z2826 63),(R Z7635 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4522,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1070 u86 86),Z5726,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2084,Z6588,Z2084,Z2084⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z308 15),(R Z5076 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u122 Z1332 122),(R (R Z5870 u48 48) u126 126),(R u122 Z1332 122),(R u122 Z1332 122)⟩,⟨Z2331,(R Z6994 u104 104),Z2331,Z2331⟩,Z3524⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z5283 u84 84),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨(R Z1549 u126 126),Z6176,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨Z2594,Z7254,Z2594,Z2594⟩,Z3745⟩,⟨⟨(R u15 Z760 15),Z5530,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u68 Z1864 68),Z6407,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z7674 u92 92),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩,Z4184⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4568 u36 36),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u88 Z1159 88),(R (R (R Z5770 u36 36) u48 48) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,(R Z6639 u104 104),Z2135,Z2135⟩,Z3264⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z5144 u48 48),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1396,Z6052,Z1396,Z1396⟩,⟨Z2366,Z7097,Z2366,Z2366⟩,Z3585⟩,⟨⟨(R u79 Z659 79),(R (R Z5323 u48 48) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),Z6210,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2668 u36 36),(R Z7339 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3832⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5568 u48 48) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,(R Z6456 u92 92),Z1913,Z1913⟩,⟨(R (R u122 (R (R Z3012 u106 106) u114 114) 122) u126 126),Z7744,(R (R u122 (R (R Z3012 u106 106) u114 114) 122) u126 126),(R (R u122 (R (R Z3012 u106 106) u114 114) 122) u126 126)⟩,(R Z4258 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4672 u106 106) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1236,(R Z5796 u106 106),Z1236,Z1236⟩,⟨Z2229,(R Z6905 u92 92),Z2229,Z2229⟩,Z3320⟩,⟨⟨(R u65 Z446 65),Z5178,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1481,Z6084,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7163,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3637⟩,⟨⟨Z714,(R (R Z5374 u36 36) u86 86),Z714,Z714⟩,⟨(R Z1736 u36 36),Z6254,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7441,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3881⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z5608 u36 36),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1939,Z6500,Z1939,Z1939⟩,⟨(R u127 Z3063 127),(R Z7819 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4332 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4470,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,(R Z5694 u48 48),Z985,Z985⟩,⟨(R Z2024 u104 104),Z6548,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3166 127)⟩,⟨⟨Z275,(R (R Z4864 u36 36) u48 48),Z275,Z275⟩,⟨Z1294,(R (R Z5843 u48 48) u106 106),Z1294,Z1294⟩,⟨(R u76 Z2286 76),(R Z6972 u92 92),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3488⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5231 u48 48) u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1514,Z6138,Z1514,Z1514⟩,⟨(R u113 Z2531 113),(R (R Z7231 u92 92) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3699⟩,⟨⟨(R u79 Z745 79),Z5420,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1813,Z6306,Z1813,Z1813⟩,⟨(R u127 Z2841 127),(R Z7644 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4138⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4534,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1075,(R Z5735 u106 106),Z1075,Z1075⟩,⟨Z2096,(R Z6604 u104 104),Z2096,Z2096⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z320 15),(R Z5085 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,Z5915,Z1341,Z1341⟩,⟨Z2343,(R Z7009 u104 104),Z2343,Z2343⟩,Z3538⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z5296 u84 84) u106 106),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6188 u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),(R Z7275 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3765⟩,⟨⟨(R u79 Z786 79),Z5540,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,Z6416,Z1885,Z1885⟩,⟨Z2912,(R Z7682 u92 92),Z2912,Z2912⟩,(R Z4198 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4584 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1171,(R Z5774 u36 36),Z1171,Z1171⟩,⟨Z2141,Z6654,Z2141,Z2141⟩,(R u63 Z3269 63)⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R (R Z5153 u36 36) u48 48),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1403,Z6062,Z1403,Z1403⟩,⟨Z2376,(R Z7108 u92 92),Z2376,Z2376⟩,Z3595⟩,⟨⟨Z689,(R (R Z5330 u36 36) u86 86),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6218,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2672 u36 36),(R Z7380 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5577 u48 48),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1920,(R Z6464 u92 92),Z1920,Z1920⟩,⟨(R (R u122 (R (R Z3017 u106 106) u114 114) 122) u126 126),(R Z7750 u104 104),(R (R u122 (R (R Z3017 u106 106) u114 114) 122) u126 126),(R (R u122 (R (R Z3017 u106 106) u114 114) 122) u126 126)⟩,(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4688,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1257,(R Z5807 u48 48),Z1257,Z1257⟩,⟨Z2238,(R Z6910 u104 104),Z2238,Z2238⟩,Z3375⟩,⟨⟨(R u65 Z452 65),(R (R Z5189 u48 48) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,Z6092,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7178,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3644⟩,⟨⟨Z718,(R (R Z5379 u36 36) u86 86),Z718,Z718⟩,⟨(R (R Z1762 u106 106) u114 114),Z6262,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u113 Z2743 113),Z7479,(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R Z3982 u84 84)⟩,⟨⟨Z925,Z5620,Z925,Z925⟩,⟨(R u118 Z1956 118),Z6512,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R Z3093 u58 58),Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4408 u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,Z5638,Z941,Z941⟩,⟨Z1968,Z6524,Z1968,Z1968⟩,(R u122 Z3109 122)⟩,⟨⟨(R u65 Z237 65),(R Z4716 u48 48),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,(R (R Z5819 u48 48) u106 106),Z1280,Z1280⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6921,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,Z3397⟩,⟨⟨(R Z481 u12 12),(R (R Z5197 u84 84) u86 86),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1502,Z6108,Z1502,Z1502⟩,⟨(R Z2504 u104 104),Z7191,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3663⟩,⟨⟨Z723,(R (R Z5386 u48 48) u86 86),Z723,Z723⟩,⟨(R Z1786 u36 36),Z6270,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u126 126),Z7582,(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u126 126),(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u126 126)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4494,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1037,(R Z5714 u36 36),Z1037,Z1037⟩,⟨Z2033,Z6558,Z2033,Z2033⟩,(R Z3201 u54 54)⟩,⟨⟨(R Z294 u86 86),(R Z4890 u48 48),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1305,Z5855,Z1305,Z1305⟩,⟨Z2300,Z6982,Z2300,Z2300⟩,Z3496⟩,⟨⟨(R u79 Z551 79),(R Z5259 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1520,Z6150,Z1520,Z1520⟩,⟨(R u113 Z2536 113),Z7239,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3726⟩,⟨⟨(R u79 Z750 79),(R Z5484 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u68 Z1848 68),Z6326,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u127 Z2852 127),(R (R Z7653 u92 92) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4544,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R Z5754 u36 36) u106 106),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2109,Z6615,Z2109,Z2109⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z340 79),Z5113,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1381,Z6034,Z1381,Z1381⟩,⟨Z2353,Z7040,Z2353,Z2353⟩,Z3557⟩,⟨⟨(R u79 Z645 79),(R (R Z5308 u48 48) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6198,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z7296,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3799⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5546 u36 36),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1897,Z6428,Z1897,Z1897⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7693,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,(R (R Z4216 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z4616,(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨(R u88 Z1228 88),(R (R Z5783 u36 36) u48 48),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2151,Z6676,Z2151,Z2151⟩,(R u127 Z3297 127)⟩,⟨⟨(R u1 Z414 1),(R Z5165 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1420 u12 12),Z6070,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R Z2396 u106 106),Z7118,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3617⟩,⟨⟨Z702,(R (R Z5345 u86 86) u106 106),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6236,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2695 u84 84) u114 114),Z7417,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3874⟩,⟨⟨Z885,(R Z5586 u126 126),Z885,Z885⟩,⟨Z1926,(R Z6474 u92 92),Z1926,Z1926⟩,⟨(R u127 Z3049 127),Z7783,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4300 u48 48) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4428,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z965 u84 84),(R Z5659 u48 48),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1977,Z6539,Z1977,Z1977⟩,(R u63 Z3127 63)⟩,⟨⟨Z247,(R Z4764 u48 48),Z247,Z247⟩,⟨Z1286,(R Z5827 u126 126),Z1286,Z1286⟩,⟨Z2273,Z6935,Z2273,Z2273⟩,Z3418⟩,⟨⟨(R u76 Z486 76),(R (R (R Z5204 u48 48) u84 84) u86 86),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1506,Z6120,Z1506,Z1506⟩,⟨(R u49 Z2511 49),Z7217,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3670⟩,⟨⟨(R u15 Z732 15),(R (R Z5404 u48 48) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,Z6276,Z1791,Z1791⟩,⟨Z2806,Z7594,Z2806,Z2806⟩,(R Z4036 u48 48)⟩⟩,⟨⟨⟨Z35,(R Z4514 u36 36),Z35,Z35⟩,⟨Z1049,Z5719,Z1049,Z1049⟩,⟨(R Z2053 u36 36),(R Z6576 u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z298 u86 86),(R Z5059 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u122 Z1323 122),(R (R Z5859 u48 48) u126 126),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2326,Z6988,Z2326,Z2326⟩,Z3517⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R (R Z5273 u36 36) u48 48) u84 84),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1538,Z6170,Z1538,Z1538⟩,⟨(R u49 Z2544 49),Z7245,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3739⟩,⟨⟨(R u79 Z754 79),Z5510,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1858,Z6338,Z1858,Z1858⟩,⟨(R (R Z2882 u24 24) u54 54),(R (R Z7668 u92 92) u104 104),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩,(R Z4174 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4554 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1154 u24 24),(R Z5763 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2131 u106 106),(R Z6632 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z346 79),(R Z5134 u48 48),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1390 u92 92),Z6042,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2357,Z7065,Z2357,Z2357⟩,Z3572⟩,⟨⟨(R u79 Z656 79),(R Z5313 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),(R Z6206 u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,(R Z7333 u92 92),Z2647,Z2647⟩,Z3827⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5554,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1906,Z6440,Z1906,Z1906⟩,⟨(R u113 Z2956 113),(R Z7714 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4244 u84 84)⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R (R Z4658 u48 48) u106 106),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5787 u36 36) u126 126),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2197,Z6901,Z2197,Z2197⟩,(R Z3316 u126 126)⟩,⟨⟨(R u65 Z437 65),(R Z5172 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,Z6078,Z1471,Z1471⟩,⟨(R (R Z2400 u106 106) u126 126),Z7131,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,Z3632⟩,⟨⟨Z708,(R (R Z5363 u36 36) u86 86),Z708,Z708⟩,⟨(R Z1733 u36 36),(R Z6248 u92 92),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2719 49),(R Z7431 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3878⟩,⟨⟨Z889,(R Z5598 u36 36),Z889,Z889⟩,⟨Z1933,(R Z6484 u92 92),Z1933,Z1933⟩,⟨(R u127 Z3057 127),(R Z7800 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4454 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,(R Z5683 u48 48),Z972,Z972⟩,⟨Z2016,(R Z6544 u104 104),Z2016,Z2016⟩,(R u127 Z3163 127)⟩,⟨⟨Z269,(R Z4816 u36 36),Z269,Z269⟩,⟨Z1290,(R (R Z5834 u48 48) u126 126),Z1290,Z1290⟩,⟨(R u76 Z2277 76),Z6962,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3456⟩,⟨⟨(R u76 Z499 76),(R Z5223 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1511,Z6130,Z1511,Z1511⟩,⟨(R u49 Z2518 49),Z7221,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3690⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5414 u48 48) u86 86) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1800,Z6284,Z1800,Z1800⟩,⟨(R u127 Z2834 127),(R (R Z7636 u92 92) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4524,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1071 u86 86),Z5727,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2086,Z6592,Z2086,Z2086⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z309 15),(R Z5077 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u122 Z1333 122),Z5903,(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨Z2338,Z6997,Z2338,Z2338⟩,Z3527⟩,⟨⟨(R u76 Z604 76),(R Z5287 u84 84),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R Z1550 u86 86) u126 126),Z6182,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 Z2597 49),(R Z7258 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3746⟩,⟨⟨(R u15 Z761 15),(R Z5532 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1865 u104 104),Z6408,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7675 u92 92),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,(R Z4186 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4574 u36 36) u48 48),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u88 Z1161 88),(R (R Z5771 u36 36) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2137,(R Z6640 u104 104),Z2137,Z2137⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z377 u24 24),(R Z5147 u126 126),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1398,(R Z6054 u92 92),Z1398,Z1398⟩,⟨Z2367,Z7098,Z2367,Z2367⟩,Z3589⟩,⟨⟨(R u79 Z660 79),(R Z5327 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u88 Z1646 88),Z6212,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2669,Z7350,Z2669,Z2669⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5570 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1917,(R Z6458 u92 92),Z1917,Z1917⟩,⟨(R (R u122 (R Z3013 u114 114) 122) u126 126),Z7745,(R (R u122 (R Z3013 u114 114) 122) u126 126),(R (R u122 (R Z3013 u114 114) 122) u126 126)⟩,(R Z4259 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4676,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1247,(R Z5797 u106 106),Z1247,Z1247⟩,⟨Z2230,Z6906,Z2230,Z2230⟩,Z3324⟩,⟨⟨(R u65 Z447 65),(R Z5179 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1482,Z6086,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7173,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3639⟩,⟨⟨Z715,(R (R (R Z5375 u36 36) u86 86) u106 106),Z715,Z715⟩,⟨Z1737,Z6256,Z1737,Z1737⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7446 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3882⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R (R Z5610 u36 36) u106 106),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1942,Z6504,Z1942,Z1942⟩,⟨Z3071,(R Z7823 u104 104),Z3071,Z3071⟩,(R Z4342 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5704 u48 48) u126 126),Z1023,Z1023⟩,⟨(R Z2025 u104 104),Z6550,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R Z3175 u126 126)⟩,⟨⟨Z282,(R Z4865 u36 36),Z282,Z282⟩,⟨Z1296,(R Z5845 u106 106),Z1296,Z1296⟩,⟨(R u76 Z2287 76),(R Z6974 u92 92),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3489⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5235 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1515,Z6140,Z1515,Z1515⟩,⟨(R u113 Z2532 113),(R Z7233 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3701⟩,⟨⟨(R u79 Z746 79),Z5429,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1814,Z6308,Z1814,Z1814⟩,⟨(R u127 Z2846 127),(R (R Z7645 u92 92) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4536,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1081,Z5738,Z1081,Z1081⟩,⟨Z2104,Z6607,Z2104,Z2104⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5087 u86 86) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,Z5931,Z1343,Z1343⟩,⟨Z2344,Z7012,Z2344,Z2344⟩,Z3539⟩,⟨⟨Z618,(R Z5301 u84 84),Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6190,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z7280,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3773⟩,⟨⟨(R u79 Z787 79),(R Z5542 u36 36),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1892,Z6420,Z1892,Z1892⟩,⟨(R u49 Z2932 49),Z7688,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4588 u36 36) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R (R Z5775 u36 36) u48 48),Z1181,Z1181⟩,⟨Z2143,Z6656,Z2143,Z2143⟩,(R u63 Z3271 63)⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z5154 u36 36),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1405,Z6063,Z1405,Z1405⟩,⟨Z2378,(R (R Z7111 u92 92) u104 104),Z2378,Z2378⟩,Z3613⟩,⟨⟨Z690,(R (R Z5333 u86 86) u106 106),Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6220,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2673 u36 36),Z7385,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3864⟩,⟨⟨Z864,Z5579,Z864,Z864⟩,⟨Z1922,(R (R Z6466 u92 92) u104 104),Z1922,Z1922⟩,⟨(R u63 Z3024 63),(R Z7751 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4272 u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4692 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1259,(R Z5811 u48 48),Z1259,Z1259⟩,⟨Z2240,Z6913,Z2240,Z2240⟩,Z3378⟩,⟨⟨Z455,(R (R Z5193 u84 84) u86 86),Z455,Z455⟩,⟨Z1496,Z6102,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7181 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3645⟩,⟨⟨Z719,(R (R Z5380 u36 36) u86 86),Z719,Z719⟩,⟨(R (R Z1763 u106 106) u114 114),Z6264,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u113 Z2744 113),(R Z7568 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3990⟩,⟨⟨Z926,Z5623,Z926,Z926⟩,⟨Z1957,Z6514,Z1957,Z1957⟩,(R Z3094 u58 58),(R Z4366 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4416,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,(R Z5639 u48 48),Z961,Z961⟩,⟨(R u118 Z1969 118),Z6534,(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u122 Z3111 122)⟩,⟨⟨(R u65 Z238 65),(R (R Z4718 u48 48) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1282,Z5823,Z1282,Z1282⟩,⟨(R (R Z2265 u12 12) u48 48),Z6929,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,Z3399⟩,⟨⟨(R Z483 u12 12),(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1503,Z6110,Z1503,Z1503⟩,⟨(R Z2505 u104 104),Z7198,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3665⟩,⟨⟨(R u15 Z726 15),(R (R Z5393 u48 48) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1787 u36 36),Z6272,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u118 (R (R Z2802 u86 86) u114 114) 118),Z7588,(R u118 (R (R Z2802 u86 86) u114 114) 118),(R u118 (R (R Z2802 u86 86) u114 114) 118)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4498 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z5715 u36 36),Z1044,Z1044⟩,⟨Z2034,Z6560,Z2034,Z2034⟩,(R (R Z3202 u54 54) u58 58)⟩,⟨⟨Z295,(R Z4898 u48 48),Z295,Z295⟩,⟨Z1320,(R Z5856 u126 126),Z1320,Z1320⟩,⟨Z2316,Z6983,Z2316,Z2316⟩,Z3498⟩,⟨⟨(R u79 Z555 79),(R Z5266 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1527,Z6152,Z1527,Z1527⟩,⟨(R u113 Z2537 113),Z7240,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3729⟩,⟨⟨(R u79 Z751 79),(R Z5495 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1852,Z6328,Z1852,Z1852⟩,⟨Z2855,(R Z7655 u92 92),Z2855,Z2855⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4548,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5757 u36 36) u48 48),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2122,Z6616,Z2122,Z2122⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z341 79),(R Z5120 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,Z6036,Z1382,Z1382⟩,⟨Z2354,(R Z7046 u104 104),Z2354,Z2354⟩,Z3559⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5309 u48 48) u84 84) u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6200,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z7304,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3800⟩,⟨⟨(R u79 Z792 79),(R (R Z5547 u36 36) u48 48),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1899,Z6430,Z1899,Z1899⟩,⟨(R u113 Z2952 113),Z7697,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R Z4634 u48 48),(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5784 u36 36) u48 48),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2154,Z6680,Z2154,Z2154⟩,(R u127 Z3298 127)⟩,⟨⟨(R u1 Z415 1),Z5166,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,Z6072,Z1447,Z1447⟩,⟨(R (R Z2397 u106 106) u126 126),Z7119,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,Z3618⟩,⟨⟨Z703,(R (R Z5348 u48 48) u86 86),Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6242,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2696 u84 84) u114 114),(R Z7423 u92 92),(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩,Z3875⟩,⟨⟨Z886,Z5587,Z886,Z886⟩,⟨Z1928,(R Z6476 u92 92),Z1928,Z1928⟩,⟨(R u127 Z3050 127),Z7787,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4310 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4430 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R Z5662 u126 126),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1978,Z6540,Z1978,Z1978⟩,(R u63 Z3128 63)⟩,⟨⟨Z261,(R (R Z4780 u48 48) u84 84),Z261,Z261⟩,⟨Z1287,(R Z5828 u48 48),Z1287,Z1287⟩,⟨Z2274,Z6942,Z2274,Z2274⟩,Z3420⟩,⟨⟨(R u76 Z488 76),(R (R Z5206 u84 84) u86 86),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1508,(R Z6124 u92 92),Z1508,Z1508⟩,⟨(R u49 Z2512 49),Z7218,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3677⟩,⟨⟨(R u15 Z734 15),(R (R Z5408 u48 48) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1796,Z6278,Z1796,Z1796⟩,⟨(R u63 Z2814 63),Z7597,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4516 u36 36),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,(R Z5721 u48 48),Z1063,Z1063⟩,⟨(R (R Z2056 u36 36) u48 48),Z6580,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z299 u86 86),(R Z5071 u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u122 Z1324 122),(R Z5864 u48 48),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2327,Z6989,Z2327,Z2327⟩,Z3521⟩,⟨⟨(R u76 Z595 76),(R (R Z5275 u36 36) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1547 u86 86),Z6172,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2545 49),Z7249,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3741⟩,⟨⟨(R u79 Z755 79),(R Z5514 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u68 Z1859 68),Z6340,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2883 u24 24) u54 54),(R (R Z7670 u92 92) u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,(R Z4176 u48 48)⟩⟩,⟨⟨⟨Z88,(R Z4560 u36 36),Z88,Z88⟩,⟨(R u88 Z1156 88),(R (R Z5764 u36 36) u48 48),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2133 u106 106),(R Z6635 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3261 127)⟩,⟨⟨Z349,(R Z5137 u126 126),Z349,Z349⟩,⟨(R Z1392 u92 92),Z6044,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2358,Z7069,Z2358,Z2358⟩,Z3575⟩,⟨⟨(R u79 Z657 79),(R Z5314 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1629,(R Z6207 u104 104),Z1629,Z1629⟩,⟨Z2658,(R (R Z7336 u92 92) u104 104),Z2658,Z2658⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5557,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R Z6452 u92 92),Z1911,Z1911⟩,⟨(R u113 Z2958 113),Z7719,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4250 u84 84) u126 126)⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),(R (R Z4660 u48 48) u106 106),(R (R u68 Z190 68) u84 84),(R (R u68 Z190 68) u84 84)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5789 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2217,Z6902,Z2217,Z2217⟩,Z3317⟩,⟨⟨(R u65 Z440 65),(R Z5173 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1478,Z6080,Z1478,Z1478⟩,⟨Z2401,Z7133,Z2401,Z2401⟩,Z3633⟩,⟨⟨Z710,(R (R Z5369 u48 48) u86 86),Z710,Z710⟩,⟨(R Z1734 u36 36),Z6250,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7434,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3879⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u114 114),Z5599,(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨Z1935,Z6494,Z1935,Z1935⟩,⟨(R u127 Z3061 127),Z7808,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4456 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,(R (R Z5689 u48 48) u106 106),Z974,Z974⟩,⟨Z2019,Z6546,Z2019,Z2019⟩,(R u127 Z3164 127)⟩,⟨⟨Z270,Z4824,Z270,Z270⟩,⟨Z1291,(R (R Z5839 u48 48) u106 106),Z1291,Z1291⟩,⟨(R u76 Z2278 76),Z6965,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3458⟩,⟨⟨(R Z510 u106 106),(R Z5224 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1512,Z6132,Z1512,Z1512⟩,⟨(R u49 Z2524 49),(R Z7227 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3691⟩,⟨⟨(R u79 Z743 79),Z5418,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,Z6300,Z1808,Z1808⟩,⟨(R u127 Z2837 127),(R Z7638 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4528 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u86 86),(R Z5728 u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2089,(R Z6602 u104 104),Z2089,Z2089⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z315 15),(R (R Z5078 u36 36) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u122 Z1334 122),(R Z5907 u92 92),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2341,Z6998,Z2341,Z2341⟩,Z3531⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R (R Z5288 u48 48) u84 84),(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨(R (R Z1551 u86 86) u126 126),Z6184,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u49 Z2598 49),(R Z7265 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3756⟩,⟨⟨(R u15 Z766 15),(R Z5535 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z6410,Z1871,Z1871⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z7678 u92 92),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,(R (R Z4190 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4576 u36 36) u48 48),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u88 Z1162 88),(R (R Z5772 u36 36) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2138,(R Z6643 u104 104),Z2138,Z2138⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z5149 u36 36),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1399,(R Z6056 u92 92),Z1399,Z1399⟩,⟨Z2368,(R Z7100 u104 104),Z2368,Z2368⟩,Z3591⟩,⟨⟨Z671,(R Z5328 u86 86),Z671,Z671⟩,⟨(R u88 Z1647 88),Z6214,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2670 u36 36),(R Z7355 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5573 u48 48),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1918,(R Z6460 u92 92),Z1918,Z1918⟩,⟨(R u122 (R (R Z3015 u106 106) u114 114) 122),(R Z7748 u104 104),(R u122 (R (R Z3015 u106 106) u114 114) 122),(R u122 (R (R Z3015 u106 106) u114 114) 122)⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4678 u48 48),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1248,(R (R Z5798 u48 48) u106 106),Z1248,Z1248⟩,⟨Z2236,Z6907,Z2236,Z2236⟩,Z3325⟩,⟨⟨(R u65 Z449 65),(R Z5183 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1493,Z6088,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7176 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3641⟩,⟨⟨Z716,(R (R Z5376 u36 36) u86 86),Z716,Z716⟩,⟨Z1751,Z6258,Z1751,Z1751⟩,⟨(R u113 Z2738 113),(R Z7470 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3915⟩,⟨⟨Z917,(R (R Z5613 u36 36) u48 48),Z917,Z917⟩,⟨(R Z1948 u54 54),(R Z6507 u104 104),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3091,(R Z4354 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4478,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R Z5708 u36 36),Z1025,Z1025⟩,⟨(R Z2027 u104 104),Z6552,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R (R Z3198 u54 54) u58 58)⟩,⟨⟨Z284,(R Z4872 u48 48),Z284,Z284⟩,⟨Z1299,(R (R Z5847 u48 48) u106 106),Z1299,Z1299⟩,⟨(R u76 Z2288 76),(R (R Z6975 u92 92) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3491⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5237 u36 36) u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1516,(R Z6143 u104 104),Z1516,Z1516⟩,⟨(R u113 Z2533 113),(R Z7234 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3703⟩,⟨⟨(R u79 Z747 79),(R Z5436 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1815,Z6310,Z1815,Z1815⟩,⟨(R u127 Z2847 127),(R Z7646 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4538 u48 48),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,(R Z5739 u48 48),Z1082,Z1082⟩,⟨Z2105,Z6608,Z2105,Z2105⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z331 79),Z5088,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1344,Z5939,Z1344,Z1344⟩,⟨Z2345,Z7013,Z2345,Z2345⟩,Z3540⟩,⟨⟨(R u15 Z621 15),(R (R Z5303 u48 48) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6192,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z7284,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3774⟩,⟨⟨(R u79 Z788 79),(R Z5543 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1893,(R Z6423 u104 104),Z1893,Z1893⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7689,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4593 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1216 88),(R Z5777 u36 36),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2145,Z6660,Z2145,Z2145⟩,(R u63 Z3273 63)⟩,⟨⟨(R u88 Z393 88),(R (R Z5156 u36 36) u126 126),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1409,Z6064,Z1409,Z1409⟩,⟨Z2383,(R Z7112 u92 92),Z2383,Z2383⟩,Z3614⟩,⟨⟨Z691,(R (R Z5336 u48 48) u86 86),Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6222,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,Z7388,Z2678,Z2678⟩,Z3866⟩,⟨⟨Z875,(R Z5582 u48 48),Z875,Z875⟩,⟨Z1923,(R (R Z6467 u92 92) u104 104),Z1923,Z1923⟩,⟨(R u63 Z3025 63),Z7755,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4292 u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4694 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1260,(R (R Z5813 u48 48) u126 126),Z1260,Z1260⟩,⟨Z2241,Z6914,Z2241,Z2241⟩,Z3380⟩,⟨⟨Z459,(R (R Z5194 u84 84) u86 86),Z459,Z459⟩,⟨Z1497,Z6104,Z1497,Z1497⟩,⟨(R Z2501 u104 104),Z7183,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3647⟩,⟨⟨Z720,(R (R (R Z5381 u36 36) u86 86) u126 126),Z720,Z720⟩,⟨Z1765,(R Z6266 u104 104),Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R (R Z7571 u92 92) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3994⟩,⟨⟨Z934,Z5626,Z934,Z934⟩,⟨(R u118 Z1958 118),Z6516,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u122 Z3099 122),Z4370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4422,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z962,(R Z5643 u48 48),Z962,Z962⟩,⟨(R u118 Z1970 118),Z6536,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R Z3122 u92 92)⟩,⟨⟨(R u65 Z239 65),(R (R Z4720 u48 48) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1283,(R Z5824 u48 48),Z1283,Z1283⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6933,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,Z3412⟩,⟨⟨Z484,(R (R Z5200 u84 84) u86 86),Z484,Z484⟩,⟨Z1504,Z6112,Z1504,Z1504⟩,⟨(R u49 Z2509 49),Z7199,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3666⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5399 u48 48) u86 86) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),Z6274,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R u118 (R (R Z2804 u86 86) u114 114) 118) u126 126),(R Z7590 u104 104),(R (R u118 (R (R Z2804 u86 86) u114 114) 118) u126 126),(R (R u118 (R (R Z2804 u86 86) u114 114) 118) u126 126)⟩,(R Z4012 u36 36)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4500 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z5716 u36 36) u126 126),Z1046,Z1046⟩,⟨Z2040,Z6572,Z2040,Z2040⟩,(R (R Z3203 u54 54) u58 58)⟩,⟨⟨(R Z296 u86 86),(R (R Z4900 u48 48) u126 126),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u122 Z1321 122),(R Z5857 u48 48),(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨Z2318,(R Z6985 u104 104),Z2318,Z2318⟩,Z3500⟩,⟨⟨(R u79 Z556 79),(R (R Z5268 u36 36) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1529,Z6156,Z1529,Z1529⟩,⟨(R u113 Z2538 113),(R Z7241 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3735⟩,⟨⟨(R u79 Z752 79),(R Z5499 u48 48),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u68 Z1853 68),Z6330,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2859,(R (R Z7660 u92 92) u104 104),Z2859,Z2859⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4550 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R (R Z5761 u36 36) u106 106),Z1129,Z1129⟩,⟨Z2125,Z6620,Z2125,Z2125⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z343 79),Z5127,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1388 u92 92),Z6038,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2355,Z7050,Z2355,Z2355⟩,Z3560⟩,⟨⟨(R u79 Z647 79),(R Z5310 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6202,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z7326,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3823⟩,⟨⟨(R u79 Z793 79),(R Z5549 u36 36),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1900,Z6432,Z1900,Z1900⟩,⟨(R u113 Z2953 113),Z7706,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4238 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R Z4636 u48 48),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5785 u36 36) u48 48) u126 126),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2189,Z6692,Z2189,Z2189⟩,(R u127 Z3299 127)⟩,⟨⟨(R u1 Z426 1),Z5167,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,(R Z6075 u104 104),Z1452,Z1452⟩,⟨(R Z2398 u126 126),Z7122,(R Z2398 u126 126),(R Z2398 u126 126)⟩,Z3619⟩,⟨⟨Z704,(R (R Z5353 u36 36) u86 86),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6244,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2697 u84 84) u114 114),(R (R Z7427 u92 92) u104 104),(R (R Z2697 u84 84) u114 114),(R (R Z2697 u84 84) u114 114)⟩,Z3876⟩,⟨⟨Z887,(R Z5591 u106 106),Z887,Z887⟩,⟨Z1929,(R Z6480 u92 92),Z1929,Z1929⟩,⟨(R u127 Z3051 127),(R Z7798 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4432 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R Z5669 u36 36),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2001,(R Z6541 u104 104),Z2001,Z2001⟩,(R u63 Z3140 63)⟩,⟨⟨Z262,(R Z4782 u84 84),Z262,Z262⟩,⟨Z1288,(R Z5831 u126 126),Z1288,Z1288⟩,⟨(R u76 Z2275 76),(R Z6959 u92 92),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3452⟩,⟨⟨(R u76 Z496 76),(R (R (R Z5207 u84 84) u86 86) u126 126),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1509,Z6127,Z1509,Z1509⟩,⟨(R u49 Z2514 49),Z7219,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3680⟩,⟨⟨(R u15 Z739 15),(R (R Z5412 u48 48) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1797,Z6280,Z1797,Z1797⟩,⟨(R u63 Z2815 63),(R Z7633 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4520,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1065,Z5723,Z1065,Z1065⟩,⟨Z2083,Z6584,Z2083,Z2083⟩,(R u63 Z3239 63)⟩,⟨⟨Z300,(R Z5074 u86 86),Z300,Z300⟩,⟨Z1331,(R (R Z5865 u48 48) u126 126),Z1331,Z1331⟩,⟨Z2328,Z6993,Z2328,Z2328⟩,Z3522⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R (R Z5281 u48 48) u84 84),(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨(R (R Z1548 u86 86) u126 126),Z6174,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u49 Z2551 49),(R Z7250 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3743⟩,⟨⟨(R u79 Z757 79),(R Z5525 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u68 Z1860 68),(R Z6404 u92 92),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2884 u24 24),(R Z7673 u92 92),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4564 u36 36) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1158 88),(R (R Z5768 u36 36) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2134 u106 106),(R Z6636 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3263 127)⟩,⟨⟨Z353,(R Z5138 u36 36),Z353,Z353⟩,⟨Z1393,Z6050,Z1393,Z1393⟩,⟨Z2365,(R Z7095 u92 92),Z2365,Z2365⟩,Z3582⟩,⟨⟨(R u79 Z658 79),(R Z5315 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R Z6208 u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2665,(R Z7338 u92 92),Z2665,Z2665⟩,Z3831⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5564,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R Z6454 u92 92),Z1912,Z1912⟩,⟨(R u122 Z2995 122),(R Z7741 u104 104),(R u122 Z2995 122),(R u122 Z2995 122)⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨Z194,(R Z4668 u106 106),Z194,Z194⟩,⟨Z1235,(R Z5792 u48 48),Z1235,Z1235⟩,⟨Z2223,Z6904,Z2223,Z2223⟩,Z3318⟩,⟨⟨(R u65 Z441 65),(R (R Z5174 u48 48) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1480,Z6082,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7159,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3635⟩,⟨⟨Z712,(R (R Z5373 u36 36) u86 86),Z712,Z712⟩,⟨(R Z1735 u36 36),Z6252,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7440,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3880⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z5601 u106 106),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1937,Z6496,Z1937,Z1937⟩,⟨(R u127 Z3062 127),(R Z7818 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4330 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4466 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z5693,Z979,Z979⟩,⟨Z2022,Z6547,Z2022,Z2022⟩,(R u127 Z3165 127)⟩,⟨⟨Z272,(R (R Z4861 u36 36) u106 106),Z272,Z272⟩,⟨Z1293,(R Z5841 u106 106),Z1293,Z1293⟩,⟨Z2285,(R Z6971 u92 92),Z2285,Z2285⟩,Z3462⟩,⟨⟨(R u15 Z531 15),(R (R Z5225 u36 36) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1513,Z6136,Z1513,Z1513⟩,⟨(R u113 Z2530 113),(R Z7228 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3697⟩,⟨⟨(R u79 Z744 79),Z5419,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1810,(R Z6304 u92 92),Z1810,Z1810⟩,⟨(R u127 Z2840 127),(R Z7640 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4532,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1074 u86 86),(R (R Z5734 u48 48) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2095,(R Z6603 u104 104),Z2095,Z2095⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z318 15),(R (R Z5084 u48 48) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1335 u92 92),Z5911,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2342,(R Z7002 u104 104),Z2342,Z2342⟩,Z3536⟩,⟨⟨(R u76 (R u68 Z609 68) 76),(R (R (R Z5294 u48 48) u84 84) u106 106),(R u76 (R u68 Z609 68) 76),(R u76 (R u68 Z609 68) 76)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z6186 u92 92),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u49 Z2610 49),(R Z7274 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3763⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5538 u48 48),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1873,Z6412,Z1873,Z1873⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z7679 u92 92),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4580 u36 36),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 Z1165 88),(R (R (R Z5773 u36 36) u106 106) u126 126),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2140,(R Z6644 u104 104),Z2140,Z2140⟩,(R u63 Z3268 63)⟩,⟨⟨(R u88 Z382 88),(R Z5152 u36 36),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1401,Z6058,Z1401,Z1401⟩,⟨(R Z2370 u48 48),Z7101,(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3594⟩,⟨⟨Z688,(R Z5329 u86 86),Z688,Z688⟩,⟨(R Z1655 u92 92),Z6216,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2671 u36 36),Z7359,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5575,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1919,(R Z6462 u92 92),Z1919,Z1919⟩,⟨(R (R u122 (R (R Z3016 u106 106) u114 114) 122) u126 126),(R Z7749 u104 104),(R (R u122 (R (R Z3016 u106 106) u114 114) 122) u126 126),(R (R u122 (R (R Z3016 u106 106) u114 114) 122) u126 126)⟩,(R Z4267 u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4680 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1256,(R Z5803 u48 48),Z1256,Z1256⟩,⟨Z2237,Z6909,Z2237,Z2237⟩,Z3326⟩,⟨⟨(R u65 Z450 65),(R Z5187 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1494,Z6090,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7177,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3642⟩,⟨⟨Z717,(R (R (R Z5378 u36 36) u48 48) u86 86),Z717,Z717⟩,⟨(R (R Z1759 u106 106) u114 114),Z6260,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u113 Z2739 113),(R Z7471 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3978⟩,⟨⟨Z922,(R Z5615 u36 36),Z922,Z922⟩,⟨Z1955,(R Z6508 u104 104),Z1955,Z1955⟩,(R Z3092 u58 58),(R Z4356 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4482,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,(R (R Z5710 u36 36) u106 106),Z1031,Z1031⟩,⟨(R Z2028 u104 104),Z6555,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R (R Z3199 u54 54) u58 58)⟩,⟨⟨Z288,(R Z4879 u48 48),Z288,Z288⟩,⟨Z1300,(R (R (R Z5849 u48 48) u106 106) u126 126),Z1300,Z1300⟩,⟨(R Z2289 u106 106),(R Z6977 u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3493⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5238 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1518,(R Z6144 u104 104),Z1518,Z1518⟩,⟨(R u113 Z2534 113),(R Z7235 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3706⟩,⟨⟨(R u79 Z748 79),(R Z5439 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z6312,Z1817,Z1817⟩,⟨(R u127 Z2849 127),(R Z7647 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4146⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4540 u48 48),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1084,(R Z5743 u48 48),Z1084,Z1084⟩,⟨Z2107,Z6610,Z2107,Z2107⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z334 79),Z5102,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,Z6030,Z1364,Z1364⟩,⟨Z2347,(R Z7018 u104 104),Z2347,Z2347⟩,Z3553⟩,⟨⟨(R u15 Z622 15),(R Z5305 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6194,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z7287,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3793⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5544 u36 36) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1894,(R Z6424 u104 104),Z1894,Z1894⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7690 u104 104),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,(R Z4210 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4606 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1217 88),(R (R Z5779 u36 36) u48 48),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2147,Z6664,Z2147,Z2147⟩,(R u127 Z3295 127)⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z5159,(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1412,Z6066,Z1412,Z1412⟩,⟨Z2389,(R Z7113 u92 92),Z2389,Z2389⟩,Z3615⟩,⟨⟨Z694,(R Z5338 u86 86),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6224,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2681,Z7389,Z2681,Z2681⟩,Z3868⟩,⟨⟨Z876,(R (R Z5583 u48 48) u126 126),Z876,Z876⟩,⟨Z1924,(R (R Z6468 u92 92) u104 104),Z1924,Z1924⟩,⟨(R u63 Z3037 63),(R Z7769 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4696 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1261,(R Z5817 u106 106),Z1261,Z1261⟩,⟨Z2242,Z6917,Z2242,Z2242⟩,Z3392⟩,⟨⟨Z478,(R (R Z5195 u84 84) u86 86),Z478,Z478⟩,⟨Z1499,Z6106,Z1499,Z1499⟩,⟨(R Z2502 u104 104),Z7184,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3649⟩,⟨⟨Z721,(R Z5384 u86 86),Z721,Z721⟩,⟨Z1782,(R Z6267 u104 104),Z1782,Z1782⟩,⟨(R u118 Z2782 118),(R Z7572 u92 92),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3998⟩,⟨⟨Z935,Z5627,Z935,Z935⟩,⟨(R u118 Z1960 118),Z6519,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u122 Z3100 122),Z4374⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22095 ok22095)
