import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s37678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 1062930883167813644) (lf 57349)) (node (lf 1368103) (lf 702640710196887568) (lf 1062947375842820146) (lf 1368103)) (node (lf 131405666967751) (lf 8855401021365870575662) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177963) (lf 1004410480183771174) (lf 16175177963) (lf 16175177963))) (node (node (lf 2885787659) (lf 3457393) (lf 114356994572300) (lf 2885787659)) (node (lf 167133284139024) (lf 9298239956233342550032) (lf 8707773033276978577468) (lf 167133284139024)) (node (lf 64327403610181) (lf 138550948364346) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798484) (lf 1004418177973239864) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 29138736029715) (lf 10940022812) (lf 882786898610257940) (lf 29138736029715)) (node (lf 94902964506261946789871642) (lf 1080958479038808092) (lf 1044946171204436042) (lf 94902964506261946789871642)) (node (lf 9224371956382669815962) (lf 8265123247394833252438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 122609103241290) (lf 1056891) (lf 1056891))) (node (node (lf 51129505521677) (lf 1008913531129298998) (lf 801734199945347114) (lf 51129505521677)) (node (lf 565315) (lf 864791195556511798) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 108864469516300) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 882780298318807048) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3162451) (lf 936846584397053964) (lf 1204363)) (node (lf 15637880969) (lf 783705503489703952) (lf 8707746009480191049784) (lf 15637880969)) (node (lf 12396716473473078771728) (lf 963875879145439284) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211023) (lf 122606687518758) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 3539325) (lf 7453232284685629177876) (lf 1171471)) (node (lf 3825639475) (lf 131952938975256) (lf 1062952873400959036) (lf 3825639475)) (node (lf 117112082825364) (lf 8265123235300205346880) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577650871) (lf 891820484734795844) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558702747794) (lf 105564660326464) (lf 936830094138802196) (lf 116558702747794)) (node (lf 9224227824150620029082) (lf 100066027552796) (lf 8707908152260916215888) (lf 9224227824150620029082)) (node (lf 794719) (lf 1004384089891045384) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 114355585384528) (lf 2023615) (lf 2023615))) (node (node (lf 103364630364308) (lf 1008911880586788928) (lf 8560199070791429079082) (lf 103364630364308)) (node (lf 15369543813) (lf 1080969475228827712) (lf 15369543813) (lf 15369543813)) (node (lf 7047274567) (lf 14966030348) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 666607519426314248) (lf 3260709) (lf 3260709)))) (node (node (node (lf 565253) (lf 3490139) (lf 891816085010481164) (lf 565253)) (node (lf 129205167055019) (lf 1080943082922737680) (lf 7969930289725995352120) (lf 129205167055019)) (node (lf 102157552558725185994768402) (lf 963886874261880884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584194665) (lf 1062972119015325738) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140973577) (lf 837759150552727568) (lf 7305712375291212873748) (lf 1140973577)) (node (lf 31339772698647) (lf 1008906378532012056) (lf 7969939303522319876164) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 138552693194836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615707) (lf 1044957722250641476) (lf 8389615707) (lf 8389615707))) (node (node (lf 48929945346057) (lf 138551552737404) (lf 6789203551122010554406) (lf 48929945346057)) (node (lf 106115557187741) (lf 131951865233436) (lf 1062977063193772136) (lf 106115557187741)) (node (lf 106390194929471083827036192) (lf 936853734980976648) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105569) (lf 1062964968028889170) (lf 2105569) (lf 2105569))) (node (node (lf 1237135) (lf 1008919577168183374) (lf 7969822200036403380274) (lf 1237135)) (node (lf 8486466157489704943750) (lf 981902378054402134) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621357445551800420) (lf 1004403881905946644) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3309875) (lf 7969840191345168711688) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 108857825738764) (lf 13355901063)) (node (lf 96218744414351) (lf 123154966773776) (lf 8707908139066776682552) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 8043645207327418089526) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011597586640) (lf 122607492628530) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5570207763) (lf 13087637528) (lf 8707691946493453205524) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 1008922871206674456) (lf 945864779573641286) (lf 9076653868811560468630)) (node (lf 123159866687700) (lf 8043744299713359953998) (lf 123159866687700) (lf 123159866687700)) (node (lf 68727329366077) (lf 122608834805830) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 117658683621428) (lf 7748569350945473429542) (lf 6107144219)) (node (lf 516151) (lf 819750801236213806) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 122604674252808) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 129755190755420) (lf 3227913) (lf 3227913))) (node (node (lf 87046201075363972785569808) (lf 1080983768276009050) (lf 7969903264829696196658) (lf 87046201075363972785569808)) (node (lf 15906463941) (lf 102266258800686) (lf 15906463941) (lf 15906463941)) (node (lf 15906726091) (lf 122605479362580) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 1062924286098636808) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155655) (lf 3293515) (lf 909818389160312844) (lf 155655)) (node (lf 1324114368627269638) (lf 8264843985735028801552) (lf 1062947376379822130) (lf 1324114368627269638)) (node (lf 8781650092566125297862) (lf 9298239972726016966702) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091621) (lf 936853736994242598) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 3228021) (lf 115456506216460) (lf 11476787339)) (node (lf 63225878470707) (lf 10469212184) (lf 8560226102284798001212) (lf 63225878470707)) (node (lf 51132995510293) (lf 116561118134336) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101521842143284) (lf 1062972119954849848) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 46730922074117) (lf 963877533110681628) (lf 891794096254402580) (lf 46730922074117)) (node (lf 103916399648939) (lf 95667980976156) (lf 7969939310119389642832) (lf 103916399648939)) (node (lf 68725718605909) (lf 8855446081551400173658) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 1062960575552520266) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569869) (lf 13087752250) (lf 7969822195638356869162) (lf 51131384569869)) (node (lf 1614019) (lf 1008906383632629814) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 111057050353676) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 6272559592575707807752) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3293523) (lf 97864319909900) (lf 1597587)) (node (lf 127555698213000) (lf 7822203192758487072784) (lf 7748524324844804292664) (lf 127555698213000)) (node (lf 14027448465) (lf 1135012667535654964) (lf 14027448465) (lf 14027448465)) (node (lf 16175194347) (lf 882810541734133802) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 3441023) (lf 8707610881700160389140) (lf 9731956875)) (node (lf 3557187605) (lf 927837185984806936) (lf 1062952873937961020) (lf 3557187605)) (node (lf 65426781003847) (lf 9298167925027583557696) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248887001) (lf 1004413780731969604) (lf 17248887001) (lf 17248887001))) (node (node (lf 1237015) (lf 113262785298510) (lf 8707809040083765051412) (lf 1237015)) (node (lf 35738222026805) (lf 9297996768450533867548) (lf 8707836095766389784658) (lf 35738222026805)) (node (lf 1843423) (lf 1004396184519131144) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 1062963874087403600) (lf 2105473) (lf 2105473))) (node (node (lf 221207) (lf 14228414548) (lf 936842187156095018) (lf 221207)) (node (lf 12027736550504854511682) (lf 14362706006) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577798375) (lf 129755190755340) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 6789203534629336137736) (lf 3211559) (lf 3211559)))) (node (node (node (lf 107762072748165) (lf 3277149) (lf 1044938474622779404) (lf 107762072748165)) (node (lf 8633913990596238000266) (lf 8264961079325340647440) (lf 936849885348102200) (lf 8633913990596238000266)) (node (lf 133605092925651) (lf 1135023662652096564) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991999184976) (lf 882810542271004722) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5435957261) (lf 13087408144) (lf 8560090972305744085012) (lf 5435957261)) (node (lf 93694038668630720082395158) (lf 954868679756480536) (lf 972885277826285636) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 138552827412566) (lf 1777753) (lf 1777753)) (node (lf 16980599019) (lf 107764958265412) (lf 16980599019) (lf 16980599019))) (node (node (lf 48932092846101) (lf 13087653934) (lf 7674674288259443916838) (lf 48932092846101)) (node (lf 139100906021021) (lf 8855364982673246896156) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564909216) (lf 1004418174752014344) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17248821441) (lf 122609640308818) (lf 17248821441) (lf 17248821441))) (node (node (lf 8191210140627507527822) (lf 963886879429279828) (lf 7231970451485188653106) (lf 8191210140627507527822)) (node (lf 12175328513094792527882) (lf 1135026964408533082) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175145191) (lf 891817739512496148) (lf 16175145191) (lf 16175145191)) (node (lf 3506487) (lf 7748515291257270468616) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271623) (lf 3178857) (lf 936859778536783884) (lf 13745036271623)) (node (lf 855780147877691534) (lf 7896134284241535614992) (lf 7969876248729490063420) (lf 855780147877691534)) (node (lf 48933972369477) (lf 117659958689846) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679251) (lf 1062972119552196658) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 116561319460888) (lf 7453331363877431509012) (lf 10134659219)) (node (lf 35737953558553) (lf 1008926169741606936) (lf 108859436531782) (lf 35737953558553)) (node (lf 51133398212635) (lf 8855419053356566134862) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 1062958370959122502) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 131952334995508) (lf 8707800042780114944038) (lf 10537361547)) (node (lf 1564855) (lf 954858790057574446) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 105014500835340) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 14966227036) (lf 3195149) (lf 3195149))) (node (node (lf 12953329809) (lf 1080987068958376032) (lf 909824989048946738) (lf 12953329809)) (node (lf 15839396042) (lf 8265006131814288850990) (lf 15839396042) (lf 15839396042)) (node (lf 16846250187) (lf 1062954525352886292) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 765693303332175884) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 91267250044940) (lf 1138821)) (node (lf 15503581351) (lf 819749699845537808) (lf 7969840217733447778360) (lf 15503581351)) (node (lf 8781650092016033906830) (lf 12482723892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 1004421475300212774) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624500363) (lf 3252619) (lf 127550328897548) (lf 13624500363)) (node (lf 102816619585683) (lf 95669054717976) (lf 945859282015502396) (lf 102816619585683)) (node (lf 119311307530437) (lf 131954281152576) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023667) (lf 882810542942093372) (lf 2023667) (lf 2023667))) (node (node (lf 83418980840616371656237074) (lf 1080971123422527516) (lf 909808494763917332) (lf 83418980840616371656237074)) (node (lf 138001394393259) (lf 10469408796) (lf 945870278742392912) (lf 138001394393259)) (node (lf 53332555767837) (lf 122608700391487) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105567) (lf 122609103437898) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663780156267462668) (lf 981891933633462330) (lf 7674728333653995716650) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 12483657786) (lf 1613893) (lf 1613893)) (node (lf 827461) (lf 122609505796108) (lf 827461) (lf 827461)) (node (lf 3408159) (lf 7231790284410349322248) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 909828284765110284) (lf 1409359877)) (node (lf 1342130966160039946) (lf 837748699420852240) (lf 891813889074315320) (lf 1342130966160039946)) (node (lf 15101206673) (lf 14630469684) (lf 15101206673) (lf 15101206673)) (node (lf 16040943823) (lf 1004411579963850794) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 734172510832263184) (lf 7453250299084138692628) (lf 11745222795)) (node (lf 3825639445) (lf 105557411659800) (lf 891820486144081988) (lf 3825639445)) (node (lf 103367511432038939215052822) (lf 119860592590926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140753999036632) (lf 945863680263340100) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 5838921751) (lf 117660831809622) (lf 972858891157831700) (lf 5838921751)) (node (lf 68723570860085) (lf 8265006121918684200988) (lf 1044950570056351826) (lf 68723570860085)) (node (lf 1843297) (lf 882810539452432392) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 122609506091088) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319063) (lf 14631329882) (lf 972870984175124522) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 16912842876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 7785406476) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 7231952413996934955016) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 945863679390810124) (lf 4765048839)) (node (lf 129754989961386) (lf 7822284257551779889168) (lf 945857084602859576) (lf 129754989961386)) (node (lf 133604958691475) (lf 1135026961187029044) (lf 133604958691475) (lf 133604958691475)) (node (lf 132507057856721) (lf 909832140035276850) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87970662170760) (lf 963859940119330832) (lf 7231952420594004721684) (lf 87970662170760)) (node (lf 101717107957911) (lf 13825064984) (lf 1044942873474957380) (lf 101717107957911)) (node (lf 53332287332377) (lf 131956428636256) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846315707) (lf 909835982755938374) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054144109948558278664) (lf 1135014320159031342) (lf 828753598686363686) (lf 84628054144109948558278664)) (node (lf 139100905906333) (lf 9298113862040845713436) (lf 139100905906333) (lf 139100905906333)) (node (lf 876645) (lf 122604674056200) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 1062968266563772504) (lf 3219847) (lf 3219847))) (node (node (lf 4362346525) (lf 1135023667417153620) (lf 7305793456577180106802) (lf 4362346525)) (node (lf 15772278987) (lf 837765192095268910) (lf 15772278987) (lf 15772278987)) (node (lf 1908965) (lf 936853735786283028) (lf 1908965) (lf 1908965)) (node (lf 3391803) (lf 909801899304763400) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188963496369373188) (lf 3342697) (lf 1044946171204288524) (lf 1188963496369373188)) (node (lf 8781505959233624260750) (lf 8265096187314162008080) (lf 7674737350748855124028) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 7896161326730020814902) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 882810542673657912) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 138546787147800) (lf 8560136008302017871892) (lf 12013723795)) (node (lf 1405158271937314840) (lf 1135030259721961496) (lf 936859779342139466) (lf 1405158271937314840)) (node (lf 104576584825608357357895706) (lf 8043744303011894837332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180221) (lf 936859785985917002) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111123) (lf 138551552344116) (lf 945847188998209574) (lf 14698111123)) (node (lf 4362543137) (lf 102266124582964) (lf 4362543137) (lf 4362543137)) (node (lf 1990891) (lf 105015306240012) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 127556167565416) (lf 3326221) (lf 3326221))) (node (node (lf 1368227) (lf 94567663861776) (lf 8560226096787239862322) (lf 1368227)) (node (lf 44535523139655) (lf 117659421818926) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941613) (lf 81371645861908) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 882786895388639244) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1044928579017981964) (lf 1138823)) (node (lf 8486322024707295297670) (lf 927836090902626320) (lf 7674728341350577111096) (lf 8486322024707295297670)) (node (lf 62127843434513) (lf 1080966172666970164) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676909) (lf 1062954526560845862) (lf 15906676909) (lf 15906676909))) (node (node (lf 1206973497100812292) (lf 3375485) (lf 127551134302220) (lf 1206973497100812292)) (node (lf 1089973376620322978) (lf 116559775957016) (lf 8560262131081817030716) (lf 1089973376620322978)) (node (lf 118761551708356) (lf 8265096213702441074752) (lf 118761551708356) (lf 118761551708356)) (node (lf 16577880279) (lf 103360469106748) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 13087637556) (lf 7969930269934786052116) (lf 117108525670547)) (node (lf 138001260109979) (lf 1008892084880834588) (lf 972891876506665040) (lf 138001260109979)) (node (lf 12839366271999406669852) (lf 74773166129160) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056415) (lf 1004418179583852624) (lf 2056415) (lf 2056415))) (node (node (lf 846764701413228692) (lf 1135009371618508858) (lf 891806192492920874) (lf 846764701413228692)) (node (lf 11953940565910645915652) (lf 12886310976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 129757943210180) (lf 118753631862796) (lf 129757943210180) (lf 129757943210180)) (node (lf 3277089) (lf 7748299118475156291592) (lf 3277089) (lf 3277089)))) (node (node (node (lf 106501) (lf 3277145) (lf 101161244229644) (lf 106501)) (node (lf 129204361732267) (lf 954842291477315600) (lf 909828285973217336) (lf 129204361732267)) (node (lf 1728595) (lf 981897974504865844) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 93464864456746) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 89619861766160) (lf 765693308298412052) (lf 13892968591)) (node (lf 7852236853) (lf 123151745187864) (lf 936856480807256132) (lf 7852236853)) (node (lf 119311441649815) (lf 117661971955796) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153056760108089528) (lf 107758515617860) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14429642887) (lf 123158389948512) (lf 8707908119275567382548) (lf 14429642887)) (node (lf 68723839311901) (lf 116558702215196) (lf 8707908156658962727000) (lf 68723839311901)) (node (lf 106390194929471084095537232) (lf 1004411577682149384) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249050865) (lf 122609640112210) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269911) (lf 16107724912) (lf 7231952437086679138354) (lf 1269911)) (node (lf 1035945575865442498) (lf 981901278542774356) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870068535266164902) (lf 1004396185324437524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244337) (lf 8707691939896383438856) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 107759924707340) (lf 13355786375)) (node (lf 1433647) (lf 113259361976336) (lf 972878682367131704) (lf 1433647)) (node (lf 133605361344659) (lf 7084387493895012302902) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011731837160) (lf 1004417078058942514) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 936836693155233928) (lf 1080953530431176720) (lf 7748461254658811691028) (lf 936836693155233928)) (node (lf 7010591510958326464662) (lf 16107044888) (lf 7748569368537659473990) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 8043735292514105196622) (lf 123709622509781) (lf 123709622509781)) (node (lf 2072701) (lf 1004417079401119814) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 107215269134388) (lf 8707745999584586399782) (lf 84628054252200188107194376)) (node (lf 1135011022429847708) (lf 8855446047466539712540) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 942183) (lf 1062924286098661384) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 122610042962008) (lf 3293443) (lf 3293443))) (node (node (lf 6509830169) (lf 1080981569252753494) (lf 882803391284674610) (lf 6509830169)) (node (lf 129207314800843) (lf 1008901980485484590) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 1004418175557320724) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 8707800026287440527368) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9731907717) (lf 3260781) (lf 972891874627551244) (lf 9731907717)) (node (lf 7583834129) (lf 8265123208911926280208) (lf 7748542341442337062972) (lf 7583834129)) (node (lf 64327135158293) (lf 117660227125306) (lf 64327135158293) (lf 64327135158293)) (node (lf 1126035163082014898) (lf 909832140437930040) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14161436819) (lf 819744752848519196) (lf 7748515297854340235284) (lf 14161436819)) (node (lf 1581241) (lf 11544002588) (lf 8707809069770579001418) (lf 1581241)) (node (lf 1126021967331868874) (lf 9298140914424935563348) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 140754468946108) (lf 1004418179181199434) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 8043618171440365453450) (lf 13087719478) (lf 91267250487334) (lf 8043618171440365453450)) (node (lf 9445602264933595545760) (lf 119858310889524) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990819) (lf 103360468844556) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 129757338304620) (lf 3293461) (lf 3293461))) (node (node (lf 19596607540) (lf 9663873040) (lf 8707809056576439468082) (lf 19596607540)) (node (lf 100949364644900102929432590) (lf 138550143057966) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441600868458) (lf 860288695038050342) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3227975) (lf 945837291111350284) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 81371645247500) (lf 90117)) (node (lf 30239724199943) (lf 7084252365015470014480) (lf 97864320254002) (lf 30239724199943)) (node (lf 131405532717255) (lf 8265123225404600696878) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057873069) (lf 1004411579695415334) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5033271307) (lf 3482023) (lf 972892974139195404) (lf 5033271307)) (node (lf 1466419) (lf 94568469200920) (lf 7748569363040101335100) (lf 1466419)) (node (lf 48933972254741) (lf 8265123232001670463546) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781798452) (lf 105015709237304) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 46730922074131) (lf 13087506460) (lf 7453376399873705295892) (lf 46730922074131)) (node (lf 94905178124558541550665770) (lf 1135001674567352348) (lf 111058459787338) (lf 94905178124558541550665770)) (node (lf 53332555817045) (lf 8855419057754612645974) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056887) (lf 1044946177043005514) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 1080963977066709046) (lf 7231952432688632627242) (lf 33537050976269)) (node (lf 581699) (lf 12215222326) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 108858027065356) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 936823494652559368) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3195219) (lf 97862709297164) (lf 1335435)) (node (lf 12349390984) (lf 6715398548333900709904) (lf 882806689819557944) (lf 12349390984)) (node (lf 1513271053890756624) (lf 981890277923356724) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584210991) (lf 1004400584847409194) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3359103) (lf 7674593213570546450452) (lf 3154255887)) (node (lf 31339638579221) (lf 138550008840216) (lf 103361878392892) (lf 31339638579221)) (node (lf 118761551593620) (lf 8855419045659984740416) (lf 118761551593620) (lf 118761551593620)) (node (lf 16577798361) (lf 1004411581708681284) (lf 16577798361) (lf 16577798361))) (node (node (lf 116558232961156) (lf 1409187) (lf 7969939277134040809492) (lf 116558232961156)) (node (lf 9224227824150619963546) (lf 7084387479601361141788) (lf 1044949470544724048) (lf 9224227824150619963546)) (node (lf 778331) (lf 860278797419986952) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 122609505894480) (lf 1958111) (lf 1958111))) (node (node (lf 103364831715476) (lf 1080969474624847936) (lf 8707773023381373927466) (lf 103364831715476)) (node (lf 1026937276495052932) (lf 1135012670757371968) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 127556167467020) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 7453250292487068925960) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 936852081955274764) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 1134986279256490000) (lf 936849883737489464) (lf 6862972516324592599178)) (node (lf 102158438002440724053245970) (lf 981901273039798324) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8657969261) (lf 122606955954218) (lf 8657969261) (lf 8657969261))) (node (node (lf 1140957193) (lf 878304191582781456) (lf 7674647256766074994708) (lf 1140957193)) (node (lf 65424767508519) (lf 12482723864) (lf 945863680062013508) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 119861129461846) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615675) (lf 1062957277017636932) (lf 8389615675) (lf 8389615675))) (node (node (lf 31338296188949) (lf 107214061076526) (lf 7674647266661679644710) (lf 31338296188949)) (node (lf 139101174472891) (lf 138548935098396) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709622460577) (lf 936823495659749384) (lf 123709622460577) (lf 123709622460577)) (node (lf 2105537) (lf 1062972121699680338) (lf 2105537) (lf 2105537))) (node (node (lf 1564823) (lf 1008919579315667022) (lf 828760194145517618) (lf 1564823)) (node (lf 1663051) (lf 1008923975818674262) (lf 1663051) (lf 1663051)) (node (lf 197919140266084) (lf 882810540257738772) (lf 197919140266084) (lf 197919140266084)) (node (lf 3359031) (lf 846751502910849032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 1044943972181000204) (lf 13356032135)) (node (lf 131403384971431) (lf 131951059927056) (lf 1062950674914705464) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 8855301946572114755638) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 1044940128856637490) (lf 1990771) (lf 1990771))) (node (node (lf 5570256915) (lf 100066497314840) (lf 828743703081713684) (lf 5570256915)) (node (lf 1515577) (lf 1135023662652096536) (lf 8707809067571555745862) (lf 1515577)) (node (lf 1794139) (lf 8265105228598277226574) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 1044943978019749958) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959644171) (lf 117660831105076) (lf 7969930279830390702118) (lf 3959644171)) (node (lf 516143) (lf 837765199745728558) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 105013292728332) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 129749620613212) (lf 3293449) (lf 3293449))) (node (node (lf 10805813393) (lf 1135026963804553306) (lf 909824987438334002) (lf 10805813393)) (node (lf 15906513093) (lf 105564793733166) (lf 15906513093) (lf 15906513093)) (node (lf 15906726059) (lf 1044916484390510612) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 74774576070664) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 936839987327189004) (lf 155659)) (node (lf 1324114369164140550) (lf 9297861653864642740240) (lf 7231970454783723536440) (lf 1324114369164140550)) (node (lf 8191291231262545068174) (lf 12214255668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177957) (lf 945860936248999974) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624270987) (lf 3277173) (lf 118753430536204) (lf 13624270987)) (node (lf 11289920815357227335731) (lf 981870486713761816) (lf 8707800054874742849596) (lf 11289920815357227335731)) (node (lf 64327672045589) (lf 117660629778496) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 105015709433912) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 981874339434151964) (lf 8707754996888236507156) (lf 46732801155093)) (node (lf 103916399648923) (lf 9297942725255005323292) (lf 945870277131780176) (lf 103916399648923)) (node (lf 51133398294557) (lf 9298167939321234718810) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 1062960569982378058) (lf 2105595) (lf 2105595))) (node (node (lf 85835946946058649289785356) (lf 954865386523361338) (lf 828755797709619242) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 1080963977670688822) (lf 1630403) (lf 1630403)) (node (lf 893029) (lf 122609103093772) (lf 893029) (lf 893029)) (node (lf 3490077) (lf 6567707497755597504520) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 846777889042399244) (lf 7158066364012550996100)) (node (lf 127555698213000) (lf 7895990169053459496976) (lf 7969885253729721565240) (lf 127555698213000)) (node (lf 123709085573265) (lf 13825065012) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194343) (lf 882798991828877354) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 3506559) (lf 747678909788897300) (lf 9731956871)) (node (lf 7852171315) (lf 981880382318559256) (lf 7674737355146901635140) (lf 7852171315)) (node (lf 47834326425623) (lf 9298239982621621616704) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248886969) (lf 936856487451033668) (lf 17248886969) (lf 17248886969))) (node (node (lf 3691192343) (lf 116559776604244) (lf 945837293393559572) (lf 3691192343)) (node (lf 35738222026781) (lf 105563585773596) (lf 972892976018292818) (lf 35738222026781)) (node (lf 1827035) (lf 860285394489851912) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 1062963868517261392) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 14228676692) (lf 8560226092389193351210) (lf 221199)) (node (lf 12027664488512300269574) (lf 14631141466) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257863) (lf 129749620613132) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 7674647250169005228040) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3293533) (lf 1062952873400696844) (lf 1105927)) (node (lf 8633913991695749628042) (lf 8855256889685120040976) (lf 7969939296925250109496) (lf 8633913991695749628042)) (node (lf 118211795902611) (lf 981902372551442484) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507192107241) (lf 1004410480989077554) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435957257) (lf 927831143100301328) (lf 8707664924895688933396) (lf 5435957257)) (node (lf 93696104730989123407855638) (lf 1008911876090232856) (lf 972885279436898372) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 123159932829786) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599003) (lf 107759924928580) (lf 16980599003) (lf 16980599003))) (node (node (lf 48932092911641) (lf 954870335063883822) (lf 7969822193439333613606) (lf 48932092911641)) (node (lf 106115557073053) (lf 8043735265026314502172) (lf 106115557073053) (lf 106115557073053)) (node (lf 1153045214564843680) (lf 972852292678778888) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162371) (lf 118753631895640) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 963886881576763476) (lf 7674692309255023198258) (lf 1318945)) (node (lf 12175328519691862294538) (lf 1080987067414872160) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1908967) (lf 1004411578487455764) (lf 1908967) (lf 1908967)) (node (lf 3522871) (lf 7969876220142187741192) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13745036271621) (lf 3211625) (lf 945866977925742604) (lf 13745036271621)) (node (lf 1071961176664260774) (lf 8855364976076177129488) (lf 882808887232200764) (lf 1071961176664260774)) (node (lf 64327403610195) (lf 123157516910646) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852679219) (lf 105015306780722) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 117658683621400) (lf 7674692292762348781588) (lf 10403094675)) (node (lf 35737953542169) (lf 1080983764853276696) (lf 1062958371496099910) (lf 35737953542169)) (node (lf 67626072694811) (lf 9298140911126400680014) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672121417788) (lf 1062972120894373958) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 131948912074804) (lf 936839989743452198) (lf 12550643867)) (node (lf 1564847) (lf 1008901985586118702) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 122606686879756) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 1062977068226936936) (lf 3244301) (lf 3244301))) (node (node (lf 15100813457) (lf 1135039058432458864) (lf 7748569357542543196210) (lf 15100813457)) (node (lf 15839346884) (lf 9298023799943902789678) (lf 15839346884) (lf 15839346884)) (node (lf 16846250155) (lf 1062930883168428052) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 801722100888010764) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 828755793682972684) (lf 1204357)) (node (lf 12282290311) (lf 837764098355052560) (lf 846777891189915704) (lf 12282290311)) (node (lf 1712209) (lf 954865381221548084) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 122606687322150) (lf 16175177901) (lf 16175177901))) (node (node (lf 909820593553129611) (lf 3449251) (lf 129749620588556) (lf 909820593553129611)) (node (lf 133603213631667) (lf 11543150616) (lf 8560235109484052758588) (lf 133603213631667)) (node (lf 119311307530389) (lf 138551351017536) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023655) (lf 1004410481660166204) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840614172431630340) (lf 1134996726765027356) (lf 8707773011286746021908) (lf 83418980840614172431630340)) (node (lf 138001394393243) (lf 927827290380206108) (lf 972891874896052304) (lf 138001394393243)) (node (lf 68725987057693) (lf 107764958093380) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 945870276460675135) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736230924) (lf 1008913531397734458) (lf 7969876238833885413418) (lf 85837127663781805736230924)) (node (lf 1459221260487139394) (lf 954865387127341114) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15906709733) (lf 115461539381260) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 7305577260705321746440) (lf 3440927) (lf 3440927)))) (node (node (node (lf 73733) (lf 3424599) (lf 936849882931986444) (lf 73733)) (node (lf 1342130966965346314) (lf 864770297587728400) (lf 7674755362948341383224) (lf 1342130966965346314)) (node (lf 16174948497) (lf 15033172020) (lf 16174948497) (lf 16174948497)) (node (lf 16040943791) (lf 936853737262678058) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 878287698908119056) (lf 7674611227969055965204) (lf 13892706443)) (node (lf 7852204085) (lf 426008) (lf 7969903274725300846660) (lf 7852204085)) (node (lf 119311441748167) (lf 123159127523406) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753999036600) (lf 1004418178778546244) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 12282159251) (lf 119858311487578) (lf 1044916484390486036) (lf 12282159251)) (node (lf 68723570860061) (lf 8855301932278463594524) (lf 1062964968565866578) (lf 68723570860061)) (node (lf 53332555800657) (lf 882780300131205128) (lf 53332555800657) (lf 53332555800657)) (node (lf 8657969217) (lf 972892974609006674) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 15033720928) (lf 8707836073776157229098) (lf 1319055)) (node (lf 127008023109831) (lf 1008919577772163150) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 14966226956) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 7674674271766769500168) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 972885277557686284) (lf 9597689991)) (node (lf 15839109290) (lf 7896071233846752313360) (lf 972878680756518968) (lf 15839109290)) (node (lf 133605361377491) (lf 1080987063388209204) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303419347153) (lf 1004413779524010034) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 936836693155233928) (lf 981874338628845584) (lf 7305739396888977145876) (lf 936836693155233928)) (node (lf 101717107859607) (lf 14227767320) (lf 1062957271984472132) (lf 101717107859607)) (node (lf 1549291054346977364) (lf 138553498501216) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16846250203) (lf 1004413780866187334) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252200188107210772) (lf 107214597963828) (lf 7674692302657953431590) (lf 84628054252200188107210772)) (node (lf 864795044787617948) (lf 8265123215508996046876) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 942181) (lf 1044940126038065160) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 1062972122102333528) (lf 3227907) (lf 3227907))) (node (node (lf 6509830173) (lf 981902377450422358) (lf 7674728338052042227762) (lf 6509830173)) (node (lf 13893197963) (lf 864786790262145070) (lf 13893197963) (lf 13893197963)) (node (lf 1974505) (lf 936830092729516052) (lf 1974505) (lf 1974505)) (node (lf 3440955) (lf 7748569334452799012872) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1188963496839159814) (lf 3178861) (lf 1062960569982205964) (lf 1188963496839159814)) (node (lf 4362461201) (lf 8855391997673941401616) (lf 7969885255928744820796) (lf 4362461201)) (node (lf 51132995624981) (lf 8855446061760190873654) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 1004410481391730744) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 138551552344088) (lf 8707709960891962720276) (lf 14161207443)) (node (lf 12953526455) (lf 783720903631814684) (lf 936859780952752202) (lf 12953526455)) (node (lf 138003407855819) (lf 9298122900026426048596) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653501) (lf 936859779543466058) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627467) (lf 837769597188259894) (lf 8707836071577133973542) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 105564659515444) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 97862910623756) (lf 1925315) (lf 1925315)) (node (lf 3391763) (lf 127551134302303) (lf 3391763) (lf 3391763))) (node (node (lf 1400995) (lf 783705503086870544) (lf 8707800049377184710706) (lf 1400995)) (node (lf 61028197556295) (lf 119858445107246) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930661) (lf 122605479559188) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342661) (lf 891794094777597964) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 93466273333260) (lf 1204359)) (node (lf 12416508041) (lf 1008900884195442704) (lf 7748515317645549535288) (lf 12416508041)) (node (lf 62128917192721) (lf 1135009369000722484) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484269) (lf 1062972118746890278) (lf 16980484269) (lf 16980484269))) (node (node (lf 1206980094371930122) (lf 3391869) (lf 129750157590540) (lf 1206980094371930122)) (node (lf 1089971177395601554) (lf 117659287601176) (lf 8707836083671761879100) (lf 1089971177395601554)) (node (lf 972894631594852500) (lf 8855392024062220468288) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577880247) (lf 1044940129527726140) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670533) (lf 100067102187574) (lf 936830092528189460) (lf 117108525670533)) (node (lf 138001260044443) (lf 1080949679992504348) (lf 1044949469739319376) (lf 138001260044443)) (node (lf 12839492374438441861148) (lf 122604673400840) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056383) (lf 972891875097378896) (lf 2056383) (lf 2056383))) (node (node (lf 87971467575444) (lf 1135014320964337722) (lf 7674755355251759988778) (lf 87971467575444)) (node (lf 11953940565910645915652) (lf 954868685662224448) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 122610042732556) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 7969660047360073564168) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3293529) (lf 1062950674377408524) (lf 4630618117)) (node (lf 102815948431499) (lf 963849490866274320) (lf 8707773031077955321912) (lf 102815948431499)) (node (lf 50033618231379) (lf 1008919572671742004) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 122606955757610) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 107212047810576) (lf 6789203541226405904404) (lf 7600842263877932630150)) (node (lf 7852171285) (lf 131948911951896) (lf 8560226106682844512324) (lf 7852171285)) (node (lf 118211661586583) (lf 119860995244116) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753059381432) (lf 122608700588100) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 14429905047) (lf 131952939393136) (lf 1044916485195890708) (lf 14429905047)) (node (lf 68723570810909) (lf 117658213859356) (lf 1062968267100749912) (lf 68723570810909)) (node (lf 106389051217826615441096736) (lf 909832137216704520) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249050849) (lf 1044950569250971730) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269903) (lf 16913031292) (lf 7305739413381651562546) (lf 1269903)) (node (lf 963883583311200390) (lf 1008922876307046484) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908841) (lf 860285395295158292) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 828737106011947016) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 909835981346619404) (lf 11208351879)) (node (lf 3154468903) (lf 116557896908816) (lf 1044936275599786040) (lf 3154468903)) (node (lf 8929206034056162730178) (lf 102266795671606) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1085498367919587536) (lf 945860937054306354) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114359947894920) (lf 1080971122617221136) (lf 7969822183543728963604) (lf 114359947894920)) (node (lf 9076653869361651925158) (lf 16912449560) (lf 936857580318883910) (lf 9076653869361651925158)) (node (lf 14564384981) (lf 8265096221399022469198) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084829) (lf 1004418178912763974) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1269787) (lf 1335348) (lf 882796794214907942) (lf 1269787)) (node (lf 1135012671898615964) (lf 9298167905236374257692) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 942187) (lf 1062972116733624328) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 127556167467100) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 1135024764781297750) (lf 7674737345251296985138) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 1080959575597154350) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 972858889748545556) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 936823497069035528) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79174032212100) (lf 3309933) (lf 114355383959564) (lf 79174032212100)) (node (lf 167130062766096) (lf 9298140877041540218896) (lf 7969903270327254335548) (lf 167130062766096)) (node (lf 51133264076869) (lf 119859250413626) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329415253) (lf 1004413779926663224) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 7969876226739257507860) (lf 7748434236364146507923)) (node (lf 1531963) (lf 954857689472204828) (lf 945866980207509578) (lf 1531963)) (node (lf 999919527894007962) (lf 8855446078252865290324) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609606910140) (lf 972888576562495562) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1286173) (lf 954870335600754742) (lf 1062940779310055462) (lf 1286173)) (node (lf 1153027620231151776) (lf 123156845822004) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8929278100447367282850) (lf 107764957872140) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 666607512983797768) (lf 3326229) (lf 3326229))) (node (node (lf 19596607492) (lf 954842291477086224) (lf 945853786067976242) (lf 19596607492)) (node (lf 100949364644899552838074382) (lf 8855364992568851546158) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1639378441399517284) (lf 1004403883113906214) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260743) (lf 972858889278226444) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 828753594659684364) (lf 155653)) (node (lf 1324087980348203014) (lf 85771570872336) (lf 8707908135768241799218) (lf 1324087980348203014)) (node (lf 113813078204559) (lf 8855446057362144362542) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484331) (lf 909818390569893926) (lf 16980484331) (lf 16980484331))) (node (node (lf 5033385995) (lf 3178869) (lf 115454895603724) (lf 5033385995)) (node (lf 32439284441139) (lf 85765396856856) (lf 7969930291925018607676) (lf 32439284441139)) (node (lf 64327403610133) (lf 9298167921729048674362) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724904574675183108148) (lf 1044940129259290680) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004497941) (lf 954852741669879836) (lf 7674737328758622568468) (lf 29139004497941)) (node (lf 94905178124558541550665754) (lf 783712100559470620) (lf 1044946172009840714) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 9298140915524447191126) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 1044946171204460618) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 1135014320695902262) (lf 7453313361573549899818) (lf 51129237020685)) (node (lf 614467) (lf 954863188104085558) (lf 614467) (lf 614467)) (node (lf 860261) (lf 122608834625548) (lf 860261) (lf 860261)) (node (lf 3375389) (lf 972852292208394248) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3227987) (lf 1044932977064558604) (lf 1597579)) (node (lf 15570763942) (lf 7084333429808762830864) (lf 7453376419664914595896) (lf 15570763942)) (node (lf 15101206735) (lf 1008911876090232884) (lf 15101206735) (lf 15101206735)) (node (lf 7449927727) (lf 860288695306485802) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301739535) (lf 3383707) (lf 7748380189865518874644) (lf 5301739535)) (node (lf 64325255864371) (lf 864786790262095896) (lf 8707908141265799938108) (lf 64325255864371)) (node (lf 1761367) (lf 9298140903429819285568) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 909834889686761540) (lf 16577798329) (lf 16577798329))) (node (node (lf 954848892909928580) (lf 1409091) (lf 945837291782946836) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 102265050841116) (lf 1062963869054238800) (lf 9224227823600260169882)) (node (lf 778327) (lf 1004393985495842824) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 1044949475577888848) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 13825761358) (lf 909820591002435626) (lf 270363)) (node (lf 1630279) (lf 13825835086) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 127550328922124) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 7674611221371986198536) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3178845) (lf 972880879511109644) (lf 13221568645)) (node (lf 8633913991695816810658) (lf 7084369458605781860368) (lf 8560226100085774745656) (lf 8633913991695816810658)) (node (lf 102158438020455122562727954) (lf 1008922871206674484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584194641) (lf 860288695843356722) (lf 7584194641) (lf 7584194641))) (node (node (lf 44531361882121) (lf 864780748316999696) (lf 7748434233061047418900) (lf 44531361882121)) (node (lf 30239992635415) (lf 1008908577555300376) (lf 8560235113882099269700) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 123159664394326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255135803) (lf 1062957271447494724) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 878301994572759086) (lf 801732000922091558) (lf 31337759285257)) (node (lf 103916399599773) (lf 8043708243428550230044) (lf 103916399599773) (lf 103916399599773)) (node (lf 1153045214564909264) (lf 1004417075240370184) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 17248952545) (lf 115461539659858) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564815) (lf 1080977171206242382) (lf 8707691962986127622194) (lf 1564815)) (node (lf 12175328519692063694914) (lf 1008926174841929818) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 197919610052710) (lf 882786897200971796) (lf 197919610052710) (lf 197919610052710)) (node (lf 3408183) (lf 846751504521461768) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 1062958370958917644) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 138548129792016) (lf 7305793462074738245692) (lf 131403384971407)) (node (lf 1744981) (lf 113261912113206) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 1044957721042681906) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570453523) (lf 105564055535640) (lf 7231970434992514236436) (lf 5570453523)) (node (lf 35737953558581) (lf 1008923970718318616) (lf 945864781184254022) (lf 35737953558581)) (node (lf 51133398278219) (lf 9298122896727891165262) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 1044957722384859206) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 119859854393396) (lf 936839988132839462) (lf 6107389979)) (node (lf 1581247) (lf 864786797510000686) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 81370235961356) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 129757338239068) (lf 3326217) (lf 3326217))) (node (node (lf 12953329821) (lf 1135026965952036954) (lf 8560199075189475590194) (lf 12953329821)) (node (lf 13960298692) (lf 7822284274044454305838) (lf 13960298692) (lf 13960298692)) (node (lf 16040943819) (lf 1044957719029415956) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 1062924286635638792) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 9518817189505810874372) (lf 3359055) (lf 91265639432204) (lf 9518817189505810874372)) (node (lf 12282355879) (lf 783720902826508304) (lf 7674692312553558081592) (lf 12282355879)) (node (lf 8781650092566125297806) (lf 1008906378532012084) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823917) (lf 1004418176765280294) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476885643) (lf 3309941) (lf 1062968266563715084) (lf 11476885643)) (node (lf 11289920813158069854226) (lf 1008892084880637976) (lf 936852084371357756) (lf 11289920813158069854226)) (node (lf 64327135043605) (lf 119859653066816) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 101162855161912) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 981891931620196380) (lf 891794097865015316) (lf 46732801187861)) (node (lf 138001394393267) (lf 837755296490618908) (lf 8560235120479169036368) (lf 138001394393267)) (node (lf 68725718605853) (lf 9298239996915272777818) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 111058459639871) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 963872585778118714) (lf 7674692304856976687146) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 1135007173199233078) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 114362027737100) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 6789068426640514777096) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3391829) (lf 882806686598234124) (lf 1089541)) (node (lf 15570763912) (lf 8264925050528321617936) (lf 891813887463702584) (lf 15570763912)) (node (lf 132505178595473) (lf 14227767348) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194319) (lf 1004410480452206634) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 3539327) (lf 6789167512429386874900) (lf 11745239183)) (node (lf 64324987412501) (lf 1008901980485435416) (lf 7969885260326791331908) (lf 64324987412501)) (node (lf 65426780905495) (lf 116562057658446) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248755897) (lf 936856481008582724) (lf 17248755897) (lf 17248755897))) (node (node (lf 5838675991) (lf 116561320181844) (lf 972858889547218964) (lf 5838675991)) (node (lf 68723839311931) (lf 7822284264148849655836) (lf 1062964968028864594) (lf 68723839311931)) (node (lf 1827031) (lf 1004400582565707784) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 1062972121565462608) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 14362894422) (lf 8707800044979138199594) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 15033794656) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257831) (lf 129757338238988) (lf 15638257831) (lf 15638257831)) (node (lf 3260711) (lf 7969795155348894924808) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3342685) (lf 103361878130700) (lf 2617319431)) (node (lf 130304812884139) (lf 102264245534736) (lf 945857082992246840) (lf 130304812884139)) (node (lf 133605361361107) (lf 1008926169741606964) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192107217) (lf 891817741525762098) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114908697059465) (lf 954852740864573456) (lf 801722105317441556) (lf 114908697059465)) (node (lf 93696104730989123407757334) (lf 1080969471201902616) (lf 107759924904004) (lf 93696104730989123407757334)) (node (lf 48934106603545) (lf 131956025983066) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980598971) (lf 122608700784708) (lf 16980598971) (lf 16980598971))) (node (node (lf 48932092846089) (lf 1008913530592428078) (lf 828753597075750950) (lf 48932092846089)) (node (lf 139101174472877) (lf 8265096193911231774748) (lf 139101174472877) (lf 139101174472877)) (node (lf 9445746397715736690848) (lf 105012488011784) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3187075) (lf 122610042765400) (lf 3187075) (lf 3187075))) (node (node (lf 2214830105) (lf 1080980469741125716) (lf 846774592655032370) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 1135030262943416416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145189) (lf 909808494965243924) (lf 16175145189) (lf 16175145189)) (node (lf 3277113) (lf 882780299929878536) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9739988966106397196292) (lf 3260777) (lf 972888576092618764) (lf 9739988966106397196292)) (node (lf 1071961176664260750) (lf 9298086833846011674640) (lf 8560172059089269456956) (lf 1071961176664260750)) (node (lf 48933972369429) (lf 131953610063926) (lf 48933972369429) (lf 48933972369429)) (node (lf 7718199347) (lf 97864320278578) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 117660831105048) (lf 7969840197942238478356) (lf 12013707411)) (node (lf 1405158271937331252) (lf 1135026961187029016) (lf 7748569370736682729546) (lf 1405158271937331252)) (node (lf 104576584825608357357961290) (lf 9298167932724164952142) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852565098911132447113276) (lf 108864469893190) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698127515) (lf 131954482479156) (lf 945847187387596838) (lf 14698127515)) (node (lf 1581121) (lf 1080959579624177710) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 105014769303564) (lf 1892547) (lf 1892547)) (node (lf 3260685) (lf 1062977062656868447) (lf 3260685) (lf 3260685))) (node (node (lf 15101075617) (lf 1135039060579942512) (lf 7969930286427460468786) (lf 15101075617)) (node (lf 15839396036) (lf 113261375242286) (lf 15839396036) (lf 15839396036)) (node (lf 15772246187) (lf 1062972117538930708) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 828743699054886924) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 909820588183601164) (lf 1335429)) (node (lf 15503646887) (lf 864785696119324688) (lf 846777892800528440) (lf 15503646887)) (node (lf 62128917192783) (lf 981886979388424244) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 1044940128051331110) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 7785381900) (lf 9887580933094851559428)) (node (lf 133603213598867) (lf 105564659515416) (lf 8707809062073997606972) (lf 133603213598867)) (node (lf 117112149942421) (lf 8855365002464456196160) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023639) (lf 936853738470637628) (lf 2023639) (lf 2023639))) (node (node (lf 83418980840616371454885892) (lf 1135014318951071772) (lf 909808496374530068) (lf 83418980840616371454885892)) (node (lf 102816351084699) (lf 954848888547082268) (lf 8560262142076933308496) (lf 102816351084699)) (node (lf 68725718556701) (lf 127558314950719) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 945870283775557712) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186389) (lf 1080966176089964602) (lf 7453376411968333201450) (lf 103914386186389)) (node (lf 1459212463387459588) (lf 1080966176693944378) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638241477) (lf 115455096930316) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 7453151213295266594824) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 945857082320945164) (lf 4630585349)) (node (lf 102816082665643) (lf 9664102416) (lf 7748542339243313807416) (lf 102816082665643)) (node (lf 132506252353681) (lf 16107044916) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 936842187357421610) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 94568939913232) (lf 765693306687799316) (lf 11745222791)) (node (lf 64325255864341) (lf 116553870114840) (lf 7748569367438147846212) (lf 64325255864341)) (node (lf 135804250415315) (lf 131955220676686) (lf 135804250415315) (lf 135804250415315)) (node (lf 140753998905528) (lf 972885278027612228) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 14429642899) (lf 119859855065178) (lf 1062930883168403476) (lf 14429642899)) (node (lf 35738221977629) (lf 9298023790048298139676) (lf 1062968266563747928) (lf 35738221977629)) (node (lf 53332555800609) (lf 1004410478170505224) (lf 53332555800609) (lf 53332555800609)) (node (lf 8657838145) (lf 1004421478253002834) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564833) (lf 15033983072) (lf 972870985785737258) (lf 1564833)) (node (lf 118211393151111) (lf 1080977171810222158) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 860278798225293332) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 7969822176946659196936) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 107758314094604) (lf 10134560903)) (node (lf 129754989961386) (lf 8265006115321614434320) (lf 8560262128882793775160) (lf 129754989961386)) (node (lf 120410953375891) (lf 1135030259721961524) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303419314385) (lf 936853737799548978) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114358941237384) (lf 1008895936393117712) (lf 7453313349478921994260) (lf 114358941237384)) (node (lf 135802102669479) (lf 14362001432) (lf 7748542346939895201862) (lf 135802102669479)) (node (lf 12691792317210438565912) (lf 138554572243056) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16846250171) (lf 936857586962661446) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252196339615170568) (lf 107214866432052) (lf 7674728331454972461094) (lf 84628054252196339615170568)) (node (lf 1135012671898730668) (lf 8855419025868775440412) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 827459) (lf 1044909887320743944) (lf 827459) (lf 827459)) (node (lf 3252619) (lf 118760074543192) (lf 3252619) (lf 3252619))) (node (node (lf 2214797329) (lf 981902379597906006) (lf 7969876243231931924530) (lf 2214797329)) (node (lf 15772377291) (lf 11677368366) (lf 15772377291) (lf 15772377291)) (node (lf 1925227) (lf 1004417076045676564) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 7969930263337716285448) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188963496839159812) (lf 3195245) (lf 111058459639820) (lf 1188963496839159812)) (node (lf 7583834159) (lf 9298113855443775946768) (lf 891816086486958140) (lf 7583834159)) (node (lf 64327135158341) (lf 105565599039546) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 891817741928415288) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 107213927710748) (lf 846758101591228436) (lf 12013756563)) (node (lf 12953526455) (lf 94568469397532) (lf 7969939306820854759498) (lf 12953526455)) (node (lf 120410684874907) (lf 8265123246295321624660) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754468946156) (lf 1004417079669555274) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 14698111115) (lf 864791194952532022) (lf 972868786762481702) (lf 14698111115)) (node (lf 869299194305118368) (lf 1409076) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925283) (lf 105015708942348) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 127558315049064) (lf 3178773) (lf 3178773))) (node (node (lf 1466531) (lf 79168327057424) (lf 936846586813218866) (lf 1466531)) (node (lf 43435743043599) (lf 123156980039726) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314408036) (lf 860285396503117862) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162439) (lf 909808493555515404) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 828760191729549324) (lf 1335431)) (node (lf 15637880999) (lf 1080958478233501712) (lf 7969876246530466807864) (lf 15637880999)) (node (lf 1513271053890756686) (lf 12885426228) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9298240007368016167084) (lf 105014501474342) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1206980094170578948) (lf 3416479) (lf 6936723450620822208532) (lf 1206980094170578948)) (node (lf 1089973376418857106) (lf 119858310889496) (lf 972880881390387260) (lf 1089973376418857106)) (node (lf 118761551708308) (lf 9298113881832055013440) (lf 118761551708308) (lf 118761551708308)) (node (lf 16577781975) (lf 1044957721713770556) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 107214598930486) (lf 8560226080294565445652) (lf 85771907383428)) (node (lf 7010609527555859234970) (lf 1134992876326256668) (lf 1062963868517236816) (lf 7010609527555859234970)) (node (lf 12839492372788973043740) (lf 860268901815189512) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023663) (lf 1004421478118785104) (lf 2023663) (lf 2023663))) (node (node (lf 846764701413228692) (lf 12886237248) (lf 7748542331546732412970) (lf 846764701413228692)) (node (lf 15369674949) (lf 981890283426496576) (lf 15369674949) (lf 15369674949)) (node (lf 7449944167) (lf 12818546700) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 666607517815701512) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3359067) (lf 101162854842380) (lf 172037)) (node (lf 129205167038635) (lf 981863889644191760) (lf 909828287583830072) (lf 129205167038635)) (node (lf 50033618214931) (lf 1080977167783411764) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974385) (lf 1044940128319766570) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 819744752043212816) (lf 6936777493816350752788) (lf 1187857)) (node (lf 1499191) (lf 138546787024920) (lf 8707800059272789360708) (lf 1499191)) (node (lf 135804116066455) (lf 123159530176596) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 1044942878508122180) (lf 2056315) (lf 2056315))) (node (node (lf 963870385950048390) (lf 131954482970736) (lf 1062930883705405460) (lf 963870385950048390)) (node (lf 11658900734477227950108) (lf 119857237147676) (lf 1062977062656868444) (lf 11658900734477227950108)) (node (lf 106390194929471084095537184) (lf 909801897895477256) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050817) (lf 1044957723190165586) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564827) (lf 954876383787122766) (lf 7674674294856513683506) (lf 1564827)) (node (lf 1035941177349128326) (lf 1080980470345105492) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1621357445551800420) (lf 1004400583371014164) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195187) (lf 7231970428395444469768) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 936857579513495564) (lf 13355835527)) (node (lf 3154436111) (lf 117657408552976) (lf 1062950674377703480) (lf 3154436111)) (node (lf 8043744303020015894674) (lf 7822257256844736544822) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837136) (lf 972882534818578482) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1204243) (lf 1134996725959720976) (lf 828743701471100948) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1135020364117164056) (lf 8560226107782356140102) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 8855392031758801862734) (lf 15101272279) (lf 15101272279)) (node (lf 70926889558109) (lf 1004421477447696454) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1946378251) (lf 1597492) (lf 891803993469665318) (lf 1946378251)) (node (lf 532543) (lf 9298239962830412316700) (lf 532543) (lf 532543)) (node (lf 13060808272824844976194) (lf 105012488208392) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3178761) (lf 127550328922204) (lf 3178761) (lf 3178761))) (node (node (lf 6509830161) (lf 1135024766928781398) (lf 891810590539431986) (lf 6509830161)) (node (lf 14027415749) (lf 7084369475098456277038) (lf 14027415749) (lf 14027415749)) (node (lf 16040960235) (lf 1004421474092253204) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 945830694713180168) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138699) (lf 3342701) (lf 1044949469739221004) (lf 1138699)) (node (lf 167133284139054) (lf 8855446040869469945872) (lf 909830484996472892) (lf 167133284139054)) (node (lf 64327672078421) (lf 123157785346106) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329415221) (lf 1004417078461595704) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1220629) (lf 837759151358033948) (lf 882786896999645204) (lf 1220629)) (node (lf 32439015923739) (lf 981879287236476956) (lf 972888576361168970) (lf 32439015923739)) (node (lf 1126021967331868826) (lf 9298167936022699835476) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105000063164) (lf 1004421477716131914) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 51129237069845) (lf 963877534855512118) (lf 6789203553321033809962) (lf 51129237069845)) (node (lf 1153027620231119008) (lf 131952938975284) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876069) (lf 107758515421196) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 828737101985054728) (lf 3375385) (lf 3375385))) (node (node (lf 160535408967684) (lf 1008885487810838544) (lf 972875382221635634) (lf 160535408967684)) (node (lf 114912858300615) (lf 8265096203806836424750) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639378441600868452) (lf 882810541465698342) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3293511) (lf 81370034634764) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90119) (lf 3260747) (lf 846767993437601804) (lf 90119)) (node (lf 1324114369164197927) (lf 7822122127965194256400) (lf 1044932977870307378) (lf 1324114369164197927)) (node (lf 131405532684431) (lf 9298167915131978907694) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726061) (lf 1004413778718703654) (lf 15906726061) (lf 15906726061))) (node (node (lf 5033517067) (lf 3195253) (lf 1062964968028782604) (lf 5033517067)) (node (lf 32439284424723) (lf 864776894657298456) (lf 936852082760745020) (lf 32439284424723)) (node (lf 64327672045637) (lf 113262583201856) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676543674628493180980) (lf 1062954527768805432) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46731190542357) (lf 963859940924637212) (lf 7969885233938512265236) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 7084333436405832597532) (lf 1062960570519355466) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 9298167937122211463254) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 1044957722653294666) (lf 974959) (lf 974959))) (node (node (lf 51131384569877) (lf 12483584058) (lf 7674674290458467172394) (lf 51131384569877)) (node (lf 680003) (lf 963870387358842934) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 111063492804620) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 74772964802568) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3277139) (lf 1062947375842476044) (lf 1335443)) (node (lf 15570616456) (lf 95667175669776) (lf 7674737348549831868472) (lf 15570616456)) (node (lf 16174948559) (lf 1080969471201902644) (lf 16174948559) (lf 16174948559)) (node (lf 7449731119) (lf 1004403883382341674) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 3408255) (lf 747678908178284564) (lf 5301985295)) (node (lf 4094074931) (lf 11677319192) (lf 1044938475428446268) (lf 4094074931)) (node (lf 48934106587207) (lf 8855446067257749012544) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577667257) (lf 909834883244310596) (lf 16577667257) (lf 16577667257))) (node (node (lf 116558702747780) (lf 1597612) (lf 8560235087493820203028) (lf 116558702747780)) (node (lf 1548349) (lf 8264979100320919928860) (lf 972892974407680082) (lf 1548349)) (node (lf 778319) (lf 860280996443275272) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 1044949469739343952) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270359) (lf 13826023502) (lf 7969930282029413957674) (lf 270359)) (node (lf 47834057990151) (lf 14228488276) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 127558314950668) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 765686711228645384) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3244381) (lf 103360267517964) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 100065222246416) (lf 8707800052675719594040) (lf 8633859947400709554314)) (node (lf 120410953392339) (lf 1080980466318344244) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584161873) (lf 1004403883919212594) (lf 7584161873) (lf 7584161873))) (node (node (lf 2214731789) (lf 10939924496) (lf 7969795161945964691476) (lf 2214731789)) (node (lf 65424633258023) (lf 12885426200) (lf 945863681672626244) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 131955757547606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 1062972120760156228) (lf 16980599027) (lf 16980599027))) (node (node (lf 48929945329673) (lf 11678277678) (lf 7453313359374526644262) (lf 48929945329673)) (node (lf 139100906021037) (lf 8265069172313467502620) (lf 139100906021037) (lf 139100906021037)) (node (lf 1013431976446263456) (lf 945860934235734024) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 17248952513) (lf 115456506323026) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826959) (lf 1135020368882270286) (lf 828760195756130354) (lf 1826959)) (node (lf 12175256455500754599946) (lf 1080983768879988826) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 197919610052708) (lf 1004410478975811604) (lf 197919610052708) (lf 197919610052708)) (node (lf 3424567) (lf 7674728314962298044424) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3342691) (lf 108859436351500) (lf 1122313)) (node (lf 131403384938639) (lf 7822347307946563190800) (lf 7674728343549600366652) (lf 131403384938639)) (node (lf 51133264076883) (lf 116560447045686) (lf 51133264076883) (lf 51133264076883)) (node (lf 8255348851) (lf 1062954527366152242) (lf 8255348851) (lf 8255348851))) (node (node (lf 82814444134824463330082835) (lf 1597464) (lf 7305757411287486660628) (lf 82814444134824463330082835)) (node (lf 31339772813337) (lf 1135024762163740696) (lf 1062958370959097926) (lf 31339772813337)) (node (lf 67626206978123) (lf 8265123242996786741326) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419772) (lf 1062958376529264710) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 123158389325876) (lf 8560226090190170095654) (lf 10537361555)) (node (lf 1564859) (lf 11678351406) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 122605478772748) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 7785406556) (lf 3178765) (lf 3178765))) (node (node (lf 15100813469) (lf 1080987066810892384) (lf 8707773027779420438578) (lf 15100813469)) (node (lf 129756332376260) (lf 7896071250339426730030) (lf 129756332376260) (lf 129756332376260)) (node (lf 16040943787) (lf 1062930883168165908) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 747678904554258444) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1044926379994693644) (lf 1106053)) (node (lf 11745419399) (lf 94567664091152) (lf 7748479288848530505784) (lf 11745419399)) (node (lf 8781650092566125265038) (lf 864793387331960884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980517101) (lf 972882534013272102) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624369291) (lf 3342709) (lf 118755041148940) (lf 13624369291)) (node (lf 11289920815357093109778) (lf 1134992876326060056) (lf 7969939299124273365052) (lf 11289920815357093109778)) (node (lf 102762974726248130400518164) (lf 123158187999296) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986667575) (lf 122607895478328) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122309) (lf 1008913529384468508) (lf 7674755343157132083220) (lf 46732801122309)) (node (lf 103916399583387) (lf 864776894657495068) (lf 8707809073069113884752) (lf 103916399583387)) (node (lf 68725987057749) (lf 9298240000213807661152) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105583) (lf 111058459811914) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 981886984287633466) (lf 7453367404769078444074) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 864793394579767354) (lf 1728707) (lf 1728707)) (node (lf 958565) (lf 114355585286156) (lf 958565) (lf 958565)) (node (lf 3359007) (lf 6936642379230459625480) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3359063) (lf 891813885987192844) (lf 872488965)) (node (lf 1400875) (lf 9297942718657935556624) (lf 8707755016679445807160) (lf 1400875)) (node (lf 16175079633) (lf 14362001460) (lf 16175079633) (lf 16175079633)) (node (lf 16175194287) (lf 891817740988891178) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 107212047581200) (lf 6936741465019331723284) (lf 13892722831)) (node (lf 4094107701) (lf 1080959575597105176) (lf 8707755023276515573828) (lf 4094107701)) (node (lf 103367511432038939215151126) (lf 117661569302606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15638143161) (lf 1004417079266902084) (lf 15638143161) (lf 15638143161))) (node (node (lf 5838659603) (lf 117659288232022) (lf 8560262109091584475156) (lf 5838659603)) (node (lf 33539064504349) (lf 8043645193033766928412) (lf 115456506298450) (lf 33539064504349)) (node (lf 1827023) (lf 860288693024784392) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 114356994695248) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319067) (lf 14631067738) (lf 936842188766707754) (lf 1319067)) (node (lf 12027736550504384708614) (lf 16107536496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 12818743308) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 801715508247674888) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 936856480001851404) (lf 4764803079)) (node (lf 12617883818) (lf 105562780467216) (lf 8707809059874974351416) (lf 12617883818)) (node (lf 120410819158163) (lf 1080983764853276724) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192074449) (lf 1004411580500721714) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114909770817673) (lf 954870333050617872) (lf 6936804515414115024916) (lf 114909770817673)) (node (lf 101717107957927) (lf 1135012667535654936) (lf 8707908145663846449220) (lf 101717107957927)) (node (lf 53332287348761) (lf 138553095848026) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315739) (lf 909835989198389318) (lf 16846315739) (lf 16846315739))) (node (node (lf 84626873552489231146975240) (lf 1080971124630487086) (lf 8707691956389057855526) (lf 84626873552489231146975240)) (node (lf 139101174472861) (lf 8855392004271011168284) (lf 139101174472861) (lf 139101174472861)) (node (lf 843877) (lf 74773166784520) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 1044953867785855064) (lf 3195139) (lf 3195139))) (node (node (lf 2214830097) (lf 1135023665269669972) (lf 846774594265645106) (lf 2214830097)) (node (lf 14698537163) (lf 1135039059036438640) (lf 14698537163) (lf 14698537163)) (node (lf 16175145189) (lf 1004413777510744084) (lf 16175145189) (lf 16175145189)) (node (lf 3359035) (lf 882780301540491272) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188959098322862084) (lf 3309929) (lf 111056849027084) (lf 1188959098322862084)) (node (lf 1071961176664227982) (lf 8043735258429244735504) (lf 882808888842813500) (lf 1071961176664227982)) (node (lf 51132995625029) (lf 138550679928886) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 122607492825138) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 131952334995480) (lf 846758099980615700) (lf 14161191059)) (node (lf 1405154423445291032) (lf 1080987063388209176) (lf 7969930299621600002122) (lf 1405154423445291032)) (node (lf 104576584825608357357961242) (lf 9298239990318203011150) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 122608835002438) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627475) (lf 138549404860468) (lf 8707809049979369701414) (lf 12550627475)) (node (lf 4362575929) (lf 100067101294644) (lf 4362575929) (lf 4362575929)) (node (lf 1892515) (lf 93464864047116) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 1062977070374420584) (lf 3293453) (lf 3293453))) (node (node (lf 1008911880453062800) (lf 702640708586242064) (lf 936846585202606130) (lf 1008911880453062800)) (node (lf 1695823) (lf 116559910174766) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 105013293514772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 846758097832804364) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 936842186350477324) (lf 1597573)) (node (lf 127005875364007) (lf 11543904272) (lf 7305793459875714990136) (lf 127005875364007)) (node (lf 53331750412305) (lf 1008908577555300404) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590573) (lf 1044957720237375526) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 1062977062656868364) (lf 9887580933094851559428)) (node (lf 837769598262853778) (lf 1409048) (lf 972880879779774524) (lf 837769598262853778)) (node (lf 119311307415701) (lf 8043735284817523802176) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023607) (lf 936852082962071612) (lf 2023607) (lf 2023607))) (node (node (lf 83418980840616371656237060) (lf 11544059956) (lf 7748569341049868779540) (lf 83418980840616371656237060)) (node (lf 138001260109995) (lf 981870486713958428) (lf 8707836094666878156880) (lf 138001260109995)) (node (lf 12839492374438441861204) (lf 105012487356424) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056431) (lf 945870277333106768) (lf 2056431) (lf 2056431))) (node (node (lf 103914654638229) (lf 1080971125435793466) (lf 7674737340853250474026) (lf 103914654638229)) (node (lf 1459221259480481796) (lf 1135009372222488634) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676933) (lf 122609640030220) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 7674512142180183867400) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3227993) (lf 972878680487821324) (lf 1409392645)) (node (lf 96218878664843) (lf 927820693310439440) (lf 7969903268128231079992) (lf 96218878664843)) (node (lf 1080987069898670224) (lf 16912449588) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911023) (lf 1004421475568648234) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 878297594512916496) (lf 8707628896098669903892) (lf 13892706439)) (node (lf 4094074901) (lf 119852807651352) (lf 7969930296323065118788) (lf 4094074901)) (node (lf 119311441748119) (lf 138552290541646) (lf 119311441748119) (lf 119311441748119)) (node (lf 135255501242552) (lf 107764958068804) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 12282159239) (lf 123156846370912) (lf 81371645837332) (lf 12282159239)) (node (lf 68723839311925) (lf 113260167282716) (lf 118755041181784) (lf 68723839311925)) (node (lf 70925010313297) (lf 891817738707189768) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105597) (lf 115455097012306) (lf 2105597) (lf 2105597))) (node (node (lf 1826977) (lf 16107462768) (lf 6936804531906789441586) (lf 1826977)) (node (lf 127007486173319) (lf 963886880033259604) (lf 127007486173319) (lf 127007486173319)) (node (lf 15503777959) (lf 1004393986301149204) (lf 15503777959) (lf 15503777959)) (node (lf 3211569) (lf 828737104401334280) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 1044942872669356044) (lf 11208302727)) (node (lf 15839232173) (lf 9298023783451228373008) (lf 8707836081472738623544) (lf 15839232173)) (node (lf 133605092909203) (lf 1135039055815114804) (lf 133605092909203) (lf 133605092909203)) (node (lf 9445818464107210014928) (lf 936846585403932722) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114359947894926) (lf 1008913528579162128) (lf 7674674278363839266836) (lf 114359947894926)) (node (lf 100617327796375) (lf 15033171992) (lf 909835984165224518) (lf 100617327796375)) (node (lf 12691792317210438565912) (lf 7896161339924160348238) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16846119099) (lf 936857580520210502) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252200188107210760) (lf 105564055535668) (lf 7748515307749944885286) (lf 84628054252200188107210760)) (node (lf 1135012671898730652) (lf 9298140883638609985564) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876647) (lf 1062954524547579912) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 118755041206360) (lf 3285391) (lf 3285391))) (node (node (lf 4362346521) (lf 1008923977362178134) (lf 882803389674061874) (lf 4362346521)) (node (lf 14698504331) (lf 954858784151732270) (lf 14698504331) (lf 14698504331)) (node (lf 7315742795) (lf 945837291984273428) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 936823495458422792) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9731907719) (lf 3244397) (lf 945870276460675084) (lf 9731907719)) (node (lf 7583686673) (lf 8855401004873196158992) (lf 7674755365147364638780) (lf 7583686673)) (node (lf 46734814781461) (lf 116560715481146) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 1004411580903374904) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 107212853116956) (lf 7674728321559367811092) (lf 14161240211)) (node (lf 1515703) (lf 864785696924631068) (lf 945866978596896842) (lf 1515703)) (node (lf 138003407855771) (lf 8855419056655101018196) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606910140) (lf 945866978798223434) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698373275) (lf 12215148598) (lf 1062940778773053478) (lf 14698373275)) (node (lf 1153027620231151800) (lf 116559775957044) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 122607894986764) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 129750157590623) (lf 3277077) (lf 3277077))) (node (node (lf 19596214276) (lf 864770297587499024) (lf 7969939293626715226162) (lf 19596214276)) (node (lf 100949364644900102929465358) (lf 131953073193006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639371844329750628) (lf 1004400584578973734) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3211591) (lf 936830091722391564) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 909824986230177804) (lf 1597575)) (node (lf 15637733513) (lf 1135001673762045968) (lf 882806688208945208) (lf 15637733513)) (node (lf 1513262256791076880) (lf 954868679756480564) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1957999) (lf 91267250511910) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094371930116) (lf 3506557) (lf 7231871355800711905300) (lf 1206980094371930116)) (node (lf 8929061901273685835922) (lf 123156845821976) (lf 1044938474623041596) (lf 8929061901273685835922)) (node (lf 972894631594852500) (lf 8855401031261475225664) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577781943) (lf 891820491177246788) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 107214867365946) (lf 8707800032884510294036) (lf 954848892909928580)) (node (lf 9224227824150620029098) (lf 7084369465202851627036) (lf 114356994670672) (lf 9224227824150620029098)) (node (lf 1826911) (lf 666607518017028104) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 114362027835472) (lf 2023647) (lf 2023647))) (node (node (lf 103364831715482) (lf 13087801408) (lf 7969903260431649685546) (lf 103364831715482)) (node (lf 14295801989) (lf 1008911881190768704) (lf 14295801989) (lf 14295801989)) (node (lf 7986815079) (lf 6376095756) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 8707529810309797806088) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 882808885621522444) (lf 4630683653)) (node (lf 102816082649227) (lf 1008885487811067920) (lf 7748569360841078079544) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 1135020364117164084) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129722695761) (lf 1044957720505810986) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973581) (lf 878301992559493136) (lf 7231925398996240449556) (lf 1140973581)) (node (lf 31339772796967) (lf 12214255640) (lf 936856482417868868) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 131955623329876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615723) (lf 1044942872669577284) (lf 8389615723) (lf 8389615723))) (node (node (lf 31337759301653) (lf 138550009159804) (lf 7453250308979743342630) (lf 31337759301653)) (node (lf 106115557187757) (lf 123155772080156) (lf 129750157590620) (lf 106115557187757)) (node (lf 106390194929471084095471648) (lf 1004413776705437704) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105585) (lf 1062964968028782655) (lf 2105585) (lf 2105585))) (node (node (lf 1826971) (lf 963883580894396494) (lf 7748461271151486107698) (lf 1826971)) (node (lf 1035945575395639430) (lf 1135023665873649748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621357445551800420) (lf 860288693830090772) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3277107) (lf 7674692286165279014920) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 945864778902454284) (lf 11208417415)) (node (lf 7449468967) (lf 119856431841296) (lf 101162855137336) (lf 7449468967)) (node (lf 8929188018558074372242) (lf 105565330604086) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731804368) (lf 97862910967858) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3422724115) (lf 1135014318145765392) (lf 8560117993903508357140) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 981901273039798296) (lf 936857581929496646) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 9298113889528636407886) (lf 15101272277) (lf 15101272277)) (node (lf 68727329366109) (lf 108858027245638) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 116561319460916) (lf 909818391979180070) (lf 3959660571)) (node (lf 516155) (lf 95669054767150) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 74774576095240) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 127558314950748) (lf 3211529) (lf 3211529))) (node (node (lf 6510092321) (lf 1008926176385433690) (lf 7748542335944778924082) (lf 6510092321)) (node (lf 15906513099) (lf 8855256906177794457646) (lf 15906513099) (lf 15906513099)) (node (lf 16846266603) (lf 81370236551188) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 945830696323792904) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1812045835) (lf 3285391) (lf 1062963868517138444) (lf 1812045835)) (node (lf 167133283991568) (lf 9298167898639304491024) (lf 8560199080687033729084) (lf 167133283991568)) (node (lf 51133264076821) (lf 131953878499386) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329169461) (lf 945860937456959544) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15944596496403) (lf 878304192388087836) (lf 8560172037099036901396) (lf 15944596496403)) (node (lf 67623924949035) (lf 1008900885000749084) (lf 972888577971781706) (lf 67623924949035)) (node (lf 1126021967331803290) (lf 9298239993616737894484) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140754468831420) (lf 111057050501194) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 51129237069837) (lf 981891933365026870) (lf 7453286339975785627690) (lf 51129237069837)) (node (lf 1597507) (lf 138550008840244) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 122608700391436) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 846751500762972168) (lf 3408153) (lf 3408153))) (node (node (lf 160535408967684) (lf 1080943082922508304) (lf 972875383832248370) (lf 160535408967684)) (node (lf 131405666967755) (lf 8855392014166615818286) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091627) (lf 882796792805621798) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342663) (lf 1044916484389896204) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p37678 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdcaa13c5210e62106c29f542583d20deaa11c3810b120e5aa10c08126f14e062c39380a83f4e243cd541da8061cdc393541b871614bc29683c0a80307aca00454d8e921532a0cc6a50d561c9aa0bc147090a044a3ddc0870461036e44a87ba81ab036c0d980d48a9b14a40f6854ca82b02bc06952d38b1e162c9695413a8264af42c69324a827161c2c492bea82303e423142cb86c20b2aa07c5f50fd5503601a8396a8170e2c02e80b9078150260da81c501a5501e4299405913a1e1aa01c6c90d8e15eaa00c0ad01b14ffe2f2863aa7fb0d943a182f506f94fee1b2837ca7f31b2c37d53f782c213c2206c52f017210329fac6cf089a13f29f9c0ad01a94fc63f1885990b621629f7c6c502ca0c129f6c3670daa18a439345498a5215229f1c52b06ce1b5c39353dd8cee03e414d53d9815a068e0f480d0834306840d781a28e9b15743a685faa7a70ab424680df02294ede2c281fc90ef169402883ae8ebf02342b7856d0ad2092c0b7802a8eb707ec3aac06f0d771e742fac8970ebd008e01192550b2a48742c99257276e40da011c0231f6a00cc3ad92370afa1aec2cb92570bae07ec3cf875510ee4f4c32085f4a7a71aec2cb925727c6496235dd21d27b2008c7da921d00661d6c91b83850afa4f4a35bc6bb0e1a1ada3add2590afa1d6c1c093dca7cb1ce437a475ba4b215f43ad93dda43a165c92b83dd24a6490436f863f03f617e49e4c7a70f3d1d6e9e487f10eb61e8c9ecd3bd206d4f5e36586f4a79f05ec08e53c98afa0e5a9dcc6df0bf54de601780c501311ec63aa88770bed1d5e3fa87e88047008c92b857d24b2165c90e93b90fe21d6c3d193d703f51d462b2855f0779008e2f887510b7616649bc80228e9b21cc44a885e804740dc01c80230f621d343cd93ce80471d4491b9037012246242ec807d0afa08cc17d802327921e7a3a8d2590ea2159c2b293d9243a011401587570cd219ac92580f923811d5e9f290db007a49643a893dd0afa07f43d0875711164f6490e859724ae494c9f5c6df09161a1a9f4c0bd00f54f9692c87510ace15949ee93d9243a011401580ed238219ac2be859724ae4fa4077924b27ca11c492953e9a06e4f9e01c81fea7cb1e843ab888b0d0e4f8e36f9252a7c318fc9efc5d70bed4f762b3856505760aac86d91c1008603b401553d980820e0492c857d27b2010c86d82bb276a4f6e3f8875b0f4607f29ecc0410ea249642be85670aca00ac9ec87f10eb61e8c0fe82bb0556436c07691c0a7b30e049da839b21b611d4077924a8ea31d4401c9036a7af165c020921c8ea31d449e747a7912221da3a8c04b00b248ac3cd874d0f4e015c8a585a104121d44435c25b23111d4602c922b0b42015c8a5879b0e9a1e9c025820904b2159c2b082470ea2186492b47518afa1e743a8886b00b248ac2d093d58c8217029e9c7a30eb61fc41cb53d18eae222c34353cf8afa07ea9dbc03924b215f42b3856307024edc9e793b103fe470486d82b901da0a7490882fb0612462404085d904661ec43a687e910e60e6c33f85faa76f0e042be87a30eb61fc49db839aa79f15f492c93cd855607fa9e5c6a102760b72400c801112a1fa29e4c75510ee4f1a9e2c0c31f69008e2b180230042496401c81ff05560a748e053798b2e495c2eb838524b215f42b1807d004a00849e290db26f2494c36f939b10e61d3440083cb09c61394230924aa6f3165c92b85d7070a49642be849524a6492c36f84e527364de41e553c5a78a40da9e3c6410bed4f1601e925900fa4ec43cf875524a61dac9e1c18501394f0600c801100f54efe40088950f354ef601d93bb8b2207ea9dcc38107264ede2439252a76b163401f848d07354ece23c80e102294ec62c782bb03fd4ebe350813b09854eb60e981ad0a7a1e3c4528850a75704549d4c7a10eef21fc3bb53a7900222543b353a5830a027a9d1c62d0cb94e860d981b104de1c7416f539f8c5e09ba093c6cb09f90486093801302414e76294854c8bfb1a8c35487268bf317f42a885f88cc34e5408e465b8cb61c3c330539b8bae17ea9ccc3e120014e5e2ab85c0a72b03ac07481c8a717170c9c587a6881b18e4206426d86d609b237fc52f0c72104237ec6fd0e161bfa9c9c52f08191ff642787fca72322149c7c89510011fd63a687f4a71b168c104538b912a21a29c4c8950f614e1e3fb8802a70b000c9c1c5d904614e0637085fa904f1d5c413537f8ea221aa3dfc7570f7d1fde3a887f6a6fb201444888248f531ea444b87bc8f6b20243da537b8bf64de6400889510e54dde44b87a884d30dac13448098eb620223d9c7a9112e1eca9bac49726e14dce44a87a6a6e30e241d1536f8b46170a9b6c0ef092604929b5c1e303354da609a813900554d9e09b813300550dee1b2837aa6cb1b2c0b684fca6c70d040f2837aa6c31f3c4528898a6bf03b414d535d80ee01e4015535ba072030c7db53598c8e19149305357836206e40cf53558b021a029a9c1f1003e15b410c5351836606ec0cf534f890e11bc928534d83e215ac149821891b7236c9a682b30542473a4a7c7130e1608ec19148db855e4d3a45bc8b7129e09cc46d534da69a4d3e15c82a7238d4d368db82ab24294d2e3228647254922de13a8279116d4d2602d805f03914d1e234847b22494d16019803d00723dea9a1c1df06e5) (ReplayFast.packedGroup 6 0x14f4a39c6eb28cb21fc429437d86ca0df2a24c1e527f5510e0298055039150a60d68862a82f16348ad540d8c5a195a445c6c111154fde317826aa7d71f5c42e53d381f24ee633b829ca763003c00d8124a75b1e040ab53a58dd2161c37553a186d6521a9a1c521275922b61b59448915700cc3ad48a9a2ae51ca453c031282d229601b93a49147161c9f5489d8b0e4ee244dc52328f1225e01a9442912b0daca32489386ba50a21cdc381073522461c0940c8f77176c3dd488b8a464fda441c1b52741216e01e93b0909f00fc9e948418e6e1be21e6c385079914fe290853e87530e0c1d443af87060eba166c36105990f261c283c885930d84164430386be0c0a3f3c35d26850dce1ae8372872f0e041cb439387020e4a221c38708850eae1c183aa875b0e0c1d643b187060ec221fc387087d11061c3844089e3148c27843f78a4e0fda276c52309d91e3e3f3878e8fcb1f9c3f247d78fce1f5a3e5c7e70f9506b642d81ac8f17216c3c5481190b620423edc85b10811e0e42d87828f4b1f6c3d247718fb61dc23b2c7db0ec90036427800c9097213c425483b909e20ea40ec84f10391dbe427876e9053213c414488191062202407c883101d20ce449883281cf2274073487f913a226a41fc89d107d20b644e882c8fa322743e8485f914a217a3acc8a50eb120f6452883c905f2294417480d914a20323e7c8a50f9d1f0e45287c283c321fc0f0486790fe222a424c87f109120e643f88388fb321fc3ec47cd90fe1f32423c891108d20664488818900b224440247b991221ee23b5c8910ed520d644b8834902f225c40b47b7912e1eda3cbc8950f2d1d2e44a874a904322544104709915a1c22432c8a70e11218e455870890c322a4384485f91461c222aec8630ab91e66430855c8f2f217c2ae479590ce15723c9c8650ab907863cc81e0835b1e540d6478f8f2e06b23b9c79303591d663c781ac81cf1dcc073400d8eb200323a9c75300191d3e3a7800c8e971d2c006478783a6148429f8853113a1e1c0af818d11361b0c3748851114a1f3c156830486030d7c180430586be0c12183c35f060d13be29184ee895f149425744b18a4a12c21fdc52707f50fe629383f8878f0e141e343cb870a0f2a1e2c385078911161c384448a7b148429e45398a4214e229dc5210a754d1e2419346a903077ca4043a387120e8a093c52b024d0df60f6837ca8db07cca36546186ce5182a35c38f28d5509e0ee9426a87f176ca1f549d83d250baa08c67728214ed61c093b4a937162c9f3549983ce15223a8c0590ea14fbe1af93ee90ef0e0c43b53f58a564fd29cfc36b273d525e2ca937484d70dac135427186d609c2208c52f0821090e0f98242848f07cc123424583e6091227cc52b09f10f6e1c683daa6bf07d49af440b8a5e102a204c52f0811103e297840e85b70da416d42df86d20b7a170c36905c1116e1c7845a864b0d9c192431f86ce0c7a18ec367063908660f88218849307cc124429783ea0a5a14dc1f50535118e1c7846288bb0e3c22e43bf87160efa263c52d098d131629684c4898714b426142d986d20b6216ec36905b94d8e1b39362853f07d414f429983ea0a6214ec1f50539092e0f9824a87830e2c1e043bd87160ef21dcc38b07710eee1c583ba88c30e3c23044bf8a5a12fa260c52d09810dde1b2837686f30d941bc437586ca0dd2280c52b0a0113f629584fc89f714ac27d44ff8a5613fa2a3c5290a8d151629485448a9714a42a5548587165212a34c38f28d151460f99450a85b0794a1653af8a5a4eba9eec1f527b94f2e1b493caa92b054ca49c8550f03224c3c0549181de04923c8c791035950eea1d83988f8f224c3e3548f80b60722a46c62f0cb1456e34283990fe2223284fd09f22b5522e3bc888ca91316d42d686b2a90f1c9c13381c8a90b018c2db83c0a90702d4058802a87330e041cc54818a421cd429e494f82e6253a8abd15708d6121424090f8a2af455c23c847521f5455e891848d2581429636586f888bf0e3c22f509fa13e42942469156a13f11e423a909ea8ff11e4961547d891a11e4962547b83a621740c6878d8fce1e32a3cc1650d8a10ec27745418a4215021d1c045074551de29081d30a2214f2a3ad47528ee061c0c48f7aa8ef3e740c18f86a8eb3e3c7bf81851f8551ce88092cb08da4b1aa38d137259a11dc997546f8e1a1c5437a445f8cee117a8b8c1690331456e855917108ee456a22fc0f908bd51b61c685ed0af50c861b38320a8d703bc23054698a5614b422d54678b6a16c43935465846a0c7aa31c38f01de117aa30c6cd0641517e1c7845ea8bb21bc3b1c84f0ec5516e1c585ab07795166833907507e24202a2bc1e30692514a191c367064551561b386cd0645514e0b5819ea8a317b40488248a89f078c06b426f86d609baa26c36503ca0dd2a25c5830b85512613594478c6e18cc2bd439587020e52119c08104655116a22814d028e3fb2a22d037028a3fea1bec74906f9510e2c18398a88303240658f7ca87f021c119439b8b120e6a3f8c84f0fe150f6070803d057611e49d893a902251de64278778a8771fcc3bdc7db0ef550e67ee8fe308ea3f32a1bd437091611cc7ef54379fba11e47f15435821a0632a19c3650e9207b41bc54318e9207b41bd542f815a035aa16c34f28571cf41bd54298e5e)) (q (ReplayFast.packedGroup 6 0x1c4c0da83e31ad2382406b865f0192191c52056218f3a4dfc3cf87a70b0a1904b104e199c3219040fc879f0f3a1e9c9bf9621a72e17dab0fc5a1009e0ebab0ec5a12895586e2599462ac3312ccb0bc5ab077d585633680e5088558465ea8275186937e6b088df8ac2703bc0914abd95722adc2828abcac230da41b2960598162acc1748c1c9c170d9c1b493dd2aee382c6da8e1d08f20aec01e858f03fa1e844339604ac1f07fcb06c6852c17219c3d05609808e4dc2b03c66b0d0958161b383690532198c3428e1cac070d9c1b480dd01be0a5c6fa56018b2a0e8aaffc337112557f61af86c310bd57ee0d981bb033157e6afc8c1d065a3042afcc331066e31d2afbc32d02621a3c14282e50596224c3e187dcabeb57d4afb8cb308322982afbc41b082a2962afaca63196a105c66855f3962230dc1998c10abe301041c995efa9ca07eaaf6c56b077a57a2af5c1f303e209aaaf4c457098d579e39f85d30cb1545633a9514abcb1b0c37555e3a1ae0aec92447db8056520c3ed55e1807a07daaefc26d04de08e4108857aabbb1c34262443583d610d43a2939caa2f029ca8b558183ba0294ac08540abb7078c0cf55d98066163c15995d780e21aec0fe55d582ee1b5c27e55d38e6e1ad2ae8c7410d69573e05480ab005557363a09498ab97057c3618304ab930d1ca2a55c78e76186c1a386faab8b1cb4282853eab871d042a455c186960deaadfc68f02620b32adec1e92b730be4adc418f8a26063aaddc7c70fa51e563d28794a8cb519437755b98e864feaadbc50d0a1633f2adac415168156ce21483bc9607061c0c48ffa95fb2bf45e4850716052bf6282851315f956c609d84c6a9df0764a774a8f8a0a2a3aad7c6c128e556b60ec8156ab5704ac0968b8682cf059c0cc40f381ee03cc0e45453833e514c0b48248ab5314341e555a783ae0cdc39782eb06e54fbe1b3816b03911f5e0b5832289e31b0439a816509e2210c41e87e50fae22643f393ef054a1ba2ad2d4ed2afa00aaa9ac2470c6254d2ad1c6390172103aab3c1312acd56861e983e4ab3f065c9ca559daaee236aacdc7d10fbd56662f18246ab2f0d4430d8256ab2b05aca30559383ce514aa1ac1610a1650d2a91c16b2a451f26098868f035a1f241654773888e130a060c15f06be073c060818b017e030c3b98781029d03063c487850f021d64060814eab0b56140b88296ab23013410555698c7255a2ac7c26903820b82ac2d3dd2b0a0a62ac6c5eb0491562e0d4814eab1304140e6818cab0f1b0437547d58faa0632ac2c67509f9560e021807aab030fdc407c80f10ad55fe1a29452aafb059c08c819aaaf70a149f75579850a0c123e5c1310f9555de0768296aaeb04ec2625573a8ca1ba23e5c52506be1a3c14282cb0e131f2c384557188c61282a39c72d28e555bea41826eaacb5594223871509f955b61c7838d09f555ae38b826eaad302e413755678d1e0b2aab2c44709f6130c1eb9368aac71034a2894a2aac30f5c0ba84feaabf010c03d955d80360472aacc3cf2ab1556e33f810d226d204e3c78812aab31c2c387955789fe55560dd9392aaa70bcc9fd95518e1a1c3caa3554f9142063a3eac78b0fa955363c087728f0f144c3c351f18c8247c23edc23704d90c1e18387db09e1552e1af87cf0eb20c14094828305b91f6e3ed87d4aa9306ec27f5545841a09ac134871d2a89551e106826f2a8b070416f55438b6e018c1df54ff867e53faaa0c235294702e4a51553f81321dc43f9553da6fe1faaa9dc043288600aaa9cd29d21da12349345537a8ca14f2a9ac5ed272554ce2d983beaa6303b4091552f8e9207b42a5552d907e214aa95c78b0fc554a6a728398aa071ceca6454ffaa0608d41bd81af036653faa93c71729a954960b3816926b9548e11a9454a9f7057ca7d552182ce05a4015551f82de0722a7dc33329f550ae0f4942aaa3b1504a498158aa371dc443e55198d321c9aa8bc62707ed54563388726aa2707943a3837aaa23170ca87d37f0f3954363f188590a8154060b59500aa1700ec04e550980b201eaa83c74b0f3607fa312c1cf2a0a0ccc31255058a261cb429f5503846a1c2c387832303765352a80c23529ff5354a7ec717064553ee3618306a9f3178c12254f78e8a5322a7ac7470cbd53ce37594f190fe1f7a430c861106612c2a77c5412926055aa76c11b033553ae39d94a6a9d309a413786330491539e2c893db80824f6c1c954e58f4a1fcaa71c07901a953861b9878302ad537e9b382dea9bb029c1fc53a58dae1402306c60d0af51a36309865a8c4b1b0c0af835f0a261cb40e9852110a2214c3e7940510fe0c1c182818d031e1bac37493a50102176433580df0bee21cc9c480db0f2e08c4146868d0c4a217aa6dc745294d5366368816f052a0c92a6bc0ad29ab08d413654d3907a1e12450c78d114153460b286c5060d533e0b284f0a99b092c12954cb815a513aa39d4730a7d53260f3854aa98f05b427f54c5888e13e2a61c4792569530636084f0a97f162ca4d94bda79217eaa5dc3cf081952e61e794b782ee1b5c27f54b5820e0632a59c71d098952c60e9853ea95f02b413654ad8c2a1bd2a55d3f10a7d52a636584fea94f07ac218854a8f071e0c3f154a582c21b0421d84eea94718e413654a188624e72a4fc8270fdd521e36084eea8f3) (q (ReplayFast.packedGroup 6 0x86c7454da3807235343cf87a71b7e36a26a9c3f1075935362aa8d531ed637242c58e3d114e35340fc836906d6015c10c859b2c7a3b8c1c1879b0f2e5984731866b1ee1354e71e8da31aa538f62aa88a71a9a086c74282a12cfd368e2aa80391b45354e2aa81f71b4615546a98e3d010200e43cd87a3271e1dbc3f88099013a032479283e307be59ec75e8f031eb60e642ed850b0795354e453836906d6353402b82190ad2155410d8e8506ce58e4126824b1d3601f46d182af007207dc3d1876f013a06247ad4d4d8aaa354c6d18e451ed639d42a88d4c9ceb15546d18e451ed6354c01988a71cea17549c38e3d0bb63c0c1f08eed1d7a59540ff538780660d9c1b5824b00fa3d560618f459a4607ea6a6c555114e58f4771804f0a9e59ec1f183e11e4a3c0c1f880831a9a0eb273ac5551c8a3dac6d18d53006607ec2aa88a72c7a3b8c3cd87a3271e1fc44488ebd07c60f847928f0307e2020c1e44e458aaa368c6a980330b1637247228f03010639d43cd87a30f3e4e3c3b787a7079602742fd850d1eb539d62c58e5b806607ea722c5551b46162c6a980332ca638f40fd80810f461dbc70ac0c3013137262ec85d71c7a594c7814dbf9bfa17642eb8dbe9a2f345c01a802f1af5345e698803b1a2d36fe6b696531b0d36ee2d085c09a83015cac14d3b8ece34de9c783c894d70714392840f1a6e350469d864701920fc45354d4da70e0f226a3d6690fd534be13b827917c534ae13b85f69a3b09dc13c8aa48aab3854453821d043e34746dd8d470b1e07dc6f788a71c2a0da41b5821d1b76351c2c78d2f0b1616442aa821f1a3a16b410c804b0f361e8c6a68d2b1a62355c3a583e11a2e020c69d4d4d8ec65992697c21d1b76087c6978d4d0d7657826ddd6611b7636fc1548e449b770ac46dd4d47914e087c70a8d1d1a8e07f268ec03d006634726a3cd47114e087c6e48d5c9a57037c0708f451a5537264538e150f461d8c6a680332c7a372406196669a9b00cc10e963d1ce9351e70a88a7043a351c0198e5b1a9a07f272dc2b3057636fa6a6cd470f461fc44488763114e00cc10e963d1cea1e844338d4d1a8e3854453836906d616b410c804b2bae370a6a6c8a706d20dac2d68219001e16549b88465114e087438987210d6a16541b488a706d616b410c801b001e0d9c26493710d0a198c14f8e5a9a8f3854453836906d616b410c800f043a087c6978d1d056600f40fe879b0f461e8441087790fe2219c9da8d310b2a5a4c9b884650922351c6a6866901c24ecc343850d08893856453821d043e3d542c794972bde34c4697804105663852b3ec5d72cf957be01994971eaa163c453836906d616b410c804b2bde0acc0fe87a30ec61fc40378891018635eab4bc6df273557be01994971eaa163c453821d1ce257bc44856958dbe58daa4bc8a706d20dac2d68219001e525cb49c8a70e261c8410e86b4ad1f1c4c39086b49eab0da4453836b043e07140da80d1043a16b410c800f2d1e525c7458d5d1eaa36bc0a680c313f15a461b3836b2d055a3e7648591114e010410e83970fe61e940fe96611d160a84735568d8ae2092a6ddc2a12cc236ea7a2d6251e895a2e3348684ad1302040418e292ca63a92b43c2b303f95a1601a8399281e01bab41c257049e5a062f1824aac47588c0fd56738fd64dfca2556679ac6599c6c04dc980de01d402781451b9139d673a8d75009e59cab3fd6611cc559f631e85f6ac730d9c1b4836b048a58e4121567b8b0a164475e4be584f209dc5f256798fde19acb3bc8670d0959d60278070ac23584460e55d7807a0514aeb5673818601ba776d6611dda59b4764567190ce1a02776d6711dd959be007801b02453bb6020963d1dda59bc7b8567180825984b1e82ab1c9a398cb37d66b03f559b61558e48acd71e74b34d37f2c39599e0279665828a01c2b31c79d26fe4f52b30c36706d20dacb2fc299052e15ac00d8218acbb020404c565ba6fe1702b2cd63d06d20dac2cd85a10432015c69b56578ad20862b2ac7a30fe22242b29c36706d659462f6809104954edeb2184429cbb00cc15593b69cb719ac3348e5d0922396ab27c5d90f2d59362ed83c89e2b0fc478f84e51e29374678f81851ba1592e1d78443104e1feab24c5852a224eda9e6c58f2799591e35d81faac8b149c05381acac8720a43d15641801a1e8ab1fc7250e26104c32f81c5081e368c6c08d8707e2191c535563d86d20dacb1dc5b700c60862b1cc56900320862b1bc58b03fe58d69e4939aac67020cb1443a98b420ea2b18c4b32c5f01641df562d810e176c1e5562b81060272b14c7a30ede0272b13c7a110ce1a0ab12c36706d2580e07c8677053d387602394969c1f07dc691cd230131382e1b3836b29f1309e089948b0d092f6e613827317b537f62bf93c69bf30cac60d4df5810202726b4c0210245229e7058df5114e0aac70e4d238ed61e7a453cdf91ad21abc6fc8d690442348c0198e0b1bea229c70e858f0cd6583a6dac59526e1229eb128dfd1bf235a41108d230066229c3d181fd0b1e3872453c4650b2a1de4b048e0f0442348c6da9603114e3872b12cdf91ad2088469180330b223856b1181fc9ad338542c28d691bfa01049db96238f461fc41cb4e198086584a704cb0f161a0cb458e428985121e5a6b4ce150b0a386470a8725038a) (ReplayFast.packedGroup 6 0x2bc42818ae302320aac01c8e652c1a3cf421e84e51e0e4ee414e856b0ae20f6c03e80190122506c71f8ee51bea0e9c3a953b99ebe2a14294852b151e2af41a28aa2957b3d7c5428ab71eea0ae474e4ab99ebe2a147ba82bb156f14a42958abc950b2a140bd93b91bca00f436c8f5f1eea163c24582bb022e1de44468688950b4ee46f28f5f0a5214ac7ba82bb15722adc2838a84ac1b14b42959386a77358349dc8f5f0a522a0cb1e8507153d58f62958a9cac1b1c64388861b0de94ee69dc8e652c1a0d4454982ab1ee94ee6b068da706921b647af87110e3e03b414e93b90cc63cf47ba84710b1e00e43588681111a1fc41cc8ec12c4b011c24b8122ac1b1c6438886f8a917522c34355ef8e221c7c3594a8f951e57bc574851315d957be283850d15e1575e3078436ab6b183c32c4835906a1faaad8c5290a5e14b452e8cc5082e32ba3a9c76b0ea5564e2968ad4ab2300bc061953dac8e01d2a7bc25b0411525e077846290db219c43654758a5a14ac9d55353a6a6369a9d5c0ef08b94e1e1c79410a6a701042c183970fd64dfc9a94d6b9b0a52146b5537b80b20eea9a9c5830a5a14bcb0e8d85290a4dbc6b54fd18e5a1bba7e2c73b29313e9e5a88b4b8a0a2d2a7cbc42f29ed3e560f882249f2756d459b4a8f95162a3c5464f8b8a86033c21b4f89aa7a17027c0c741294d1f061cf87c09ee301441044f5b81920262794c2ab05763e2a771c55b08891f0602284390f8250dc0228f290f82038401680131ee2154c331866d1f5e3b8c7e28f891fa20f841ee8fe51fc63f6c7ad876727120a7417d83091f013e2679480450f823e240c28fe29f13020c7948045005a3dc42ad809d0ece4e3c1e584e51fc53e061198fa69ee301147948f711fa2020c3e080e1005a3f8c0c284e5013a111441087669ee3011479487c1005a0f841ee8fe51fc63f6c2c58f5b1ed71dbc3d181fa9ec30b3c1374f5b81922292794c7c10576163c79487a110b53ca623c8f258cd259da778cef111393c7e36f86809de31b7c2c384790cd259c443c47c1808e01147d08669005a3e7423887c11f3e1b7c2c786810f62223a3e0c045008e3e7423886690b1e00b4008800f070e10e41f183e11f2e3e5404184e51de21f041e588071012209c3c9843f0b3612941df8f9307e232b465d84091e2b1c5c27c47c18cd217542ed8f89049a092417d83091f160aac072828f1c7a20a43e04ef19f1e51d47784f098e7e1ac438e86569e070ae40ff4ef18b1e0ae4b1481fe9ddb1b2c27c4ee78f3607ea771c2b703063b569d581fe94d715fc5358ecfaa1e07ea75bc083013101fe1c380e300fe1d2a74dc69509c13a56184829c9cff020c73f4e858b42013c1d64e7f8bae0f22119c5d9046539d62d195909ccf0b3c14d4e638ef6044a72ac08f01220c8a728c6a12b61393602081fe9c8b020c2eb937b0791368e1a495929b3b00e40198f808f57082413f87b90f55358e02083948f53358c6bd42079b3a1e6c0fe85530a9e0a343d482069b3b4dcc06d8da29ae338a412d85549ac7358c6ce8d5d1ae20aa4a734d9d8912367271ec0e50cda1112431d64510c538ce03e824a9c5f17642fd4de9865a2dca6e8c86710f1372627284449b5316acb184da3840e15641464d8da6e608226aecd5d0b22361e2c78ec89abb36bc6bd8d4d1ac658946c980411ab936062ec85f69abb0aec0fe866908f258326a6c36706d255da64ac4751cfd229e2ec889c8aab229cb3085548eb7020c27283ca8aab15546a68585192a1d6cb118e488f631e940fd475b992a15543ad8d4d0b0a0f8c1ee81fb1cce39443cf86410bae1ec264ac555007235c23adc555114e32542aa88a70eb600e4b308d708eb735346ae858503f61e749bf875a9abb1554453963d1ab935b6010829e9abb59847264d5783f2354e9e485f6992b598472a45559aa635342c288a72c7a15540fd8c950f3e1e9c6fe85d90bae38bcb298ece992b35342d085551aa62fee2c2966303f529ae2d0863f0b8115562aa8da9114e58f47738da31aa635342c281fb0f461e743b7937f0eb63ca41ee8f091ec2020c04c809d017a030c0c28d571a8237a23adc5a11ab915566d18d4d0aaa229cb1e8725038a1c4c0da836b06ca0f8c1f0840f01ae197c3ad8d811b1a361cb1f864707e232541398bfa8eb707146d183e307c2354c6a68585114e58f41b4836b26a607c40de875b00ce015c0229659043207ec2b4879b0f461e749c7876f26fe29ac049802b1ada0204b2e8df501923b547788dd10bb603bc1e58f15079135b66a68e331a4f191c2e24a6b9b460f8c6a988a706ce0dacb1c824d049601f404c809d0192349a3adc7250aaa1c4c6d183e30cbe07140da80d707c2354c6a68585114e58f41b3836b14d6030c0fd87a30ede597404c875b00fa5a02693cf1f03123a523adcd531a9a1614453963d1ada38bc6938e33009e03143ad4da39aa635342c288a72c7a368c0fd87a30f3a1fc49bf88911d3e36fe2d085c29b47354c6a6858503f6354c6a685850f461fc41cb87a30ede229c6bd8d312d12015c04c809d017a3adc0c295831b85357632385c09a6f34dc3cd4d539aba35342c28da31aa61ffc3d281f89aa700e40208d7b114e3534019965900720004b1e83e307c236046c68d531b0d368e6ae8d4d0b0a368c0fc4d5d80660a841558d5d114e)))) (q (q (ReplayFast.packedGroup 6 0x168ca0d8c7b007e153c2ac915a98f716842d1963f28d2153c2ac85bb2c4631ec0208e0d283611d48ad564fac1607f2b1fc4c92c7d592e7208d6aac8b00f408954859c9e52146fb4e0d8a5a14bc70694851db53496296852f1a72521469255ef8b7657bab1fc7110e3e16ec358544b8a5a14bc1dc4dfb8a5a14bc73b94851bf535ae296852f1ad54d4eb1180ed2c463904388871f26a635fc023944b024533ae3b287fe99b333642878ceaac7b4d4c6bf56239c82359aaf8c2cf0531564e0208396a92f1614a45c0412c4516f643485bca82315fcb2753c785d63dd60a98f618f060dca686cd0d16b93d6e01081249e5b01344554d0d9a1a141c6874e418072038c2c2812f0a5614bc74e87a30ede1fc472085e107be0f841ed839700fa3d6c7574e41825e12ac12987230e2219640718e9d0f3e1e9c3d187f10ede00e42c293c71eea3d94720965d01923cb41ee8a851ec23d4c23d8398a78f12ac1298e9d0f3e1e9c3d187f10072161423284ab038e14a40db852f07323d841ee80d71eea57d47964f758a5214ac32093c70bf22f2c5e385d90a0a38ea7b0cec71c5a17649e34ef182f60272772c0ed02393a7601c88969d2754440fd4e6587e2369a703c6690f2d225e2c281fa8b3b178c124412f81c604bc6f08dcf0b3a37cc6f08dc7090e160401d83990fd24e3c04188970796156c7038df31bc2371c243852b0872128465d4e07890e160401d83990fde219c296852b1bb20e3ca088e651b79225e243858100760e643f788670a5a14ac2728dd9071e504474e8dbc8b3b37cc07187110e3e1ac42c08d111bb2139433488971c0e372c2d0859c9c0f14b429783b90b3616762ce83e30bae37b244bc1c7036e14ac6ea8e071b96385c44b8d209c0f14ac29783f119613446296852b157b1244772486180264dc2097c861025d225e06980c514bd218638885290a5a1c7c358849709c11e4e24b8a84825f3dd40718abd18f604bc1c0858300761e4c4308ef91e2211bc33483990fd21e5c296852f0b46168470394851da5218601d80e30b060e0463d852d0a5e34447a48861090e225c3f5937f1b7e3b6ca42936f1c19344601d846f0eb620041cc486181c6160c63d8f491a92121c70b83991a8e3b6a3c9cf75157a04bc0718c7b0aae1e4c7a484870076160cb3983989027204c1fb47939eea2af4097846f0076038c2c183990fd64dfc77844b18efa20bc258412f825e3aa22cec3850eb620243c944e98a5a14bc2d185a11c025214751412f9d9a31ec75984710cd2038c2c08d110992147c2748e4b01da04bc2ab85d50bae176c7638e2d0b3a221c9bf85c28b3b1c8c0e386810d0a1b8c1598e931ce60c2412682971ec20912097c47109ca19a42c083850eb6201c4048867104e1e4c340843f088a16742cf85a10db61b74097886089d311c43348f071042221473244e789d2139ca1454698a5a14bc70894851db9506e296852f1c42521477753d18a5a14aca4b4f75a7a2038c7b4941b28d23aec2c0846507321fac9bf87f30ee23c0404185290a5e0f947ba863d086e02f404c4f759eea16f2a34c7110e3e512e24b86b0a83711947ba8001000a00ec0178ebb1aa22ae424b8e171e723d347708669094e592a9e8c7110e3e2a1435853cf808e4ee62cb93709eeb14b429785a30b42384e70994851dc13dbe2f1861c9ebf14a465e4f3d8b0a4f9a783c4e51c793bc62ab944a9d831644af84e4d8b22393271fc01100424f3a6f2ccc5082a331a6d3c0510b4a0eb2478c66929164eca071c0e31d823dd4388871f0d62369c294852d036e06fc29584e10922125c7af8f3d1bca066c0c288f11e0e139459e48f18a5214b427084971bca124479e88f11ebd3456295852f07e213945a248f189560f8471f8f6f0bb23bc2071cf7501c6119447840e380823dd468a866901c616341cc87ef10ce1fcc3b886811ebe14ac29784e50a1a1b7c7838f6f0bc20f6c6d3807d013934567ba858d07321fbc433852d0a56345274ec66b1ccb0aac34240e39eea16341cc87ef10ce14b429580e31a2b3cf41c794111cca19ac55e8c7b1bca0ab43424c7b892651d2071c0e31ebd0e9ea4a853c81c73dd42c683990fd22084334844501c2038c00583a7087e04b43f788670fe61dc468a87110a52147c38f852b0a5e31ec67a8cd903b2133c359868105c6144c0a98e9d0ef931ee7ba8439072212642c683990cd21fbc4338685099216341cc87e9104219a422280e101c60e9c21f812d1c7a1fbc15993b90db61b8c63d4e9d8eb2369c052809698f73a741d385290a56332c0ec851302a61df43c087cf0fc20c14ad38c7b167a0d0464653b990ce163434048f1891a11d44788de49dcb1174a3480131cc7158c9b84e178a5a14bc9bd4adda7a21fba55ec7110e3e1ac255cc49528e92ade24883a2955b15c42314aab9cc61fca54ec5290a562d4467c850719f912ae295852f07eb02442f683da87e712ac25483f507e650a2542c5290a5a1382478d4751e791d4e0db81bf033d10f6a7886e6874f3d7c5428ab71eea2af455c8de5074e1b7c7b782ab1cca14a42958a8f2bde1d4c1a2824d2aee0b3c21e47538a5214ac54e8505153d10f671f8723038e14a470b8271087a141412d8aac887b14ac12d8aaa874f2ae46f28f5f0a5214ac5428a8f1b4e2adc7ba817b2b2614bc57688f115ba) (ReplayFast.packedGroup 6 0x16947b8575bad422ebabacc7c305991ede3db879d03f55d5e0e8833911255d5641f87de8cf719ec3cb575383d610c406b575180723dacb2e574f80723dac04d574d8d5e1662aa7c1612a9e561a794cf291f420aa47d741a58e1e529a0c9d3bf079506460c881a50325069e01e81fa82b3111caea415582b2069c0aa574b9ffe1904800574983520632ba3d45107d55d1684d82ab204d5d0615d9740ae87144ca82940703255d0624694e68f0f1cb43c3573f877a02d4134573da7825cf421b4c3d987a290420b8c52ae7b18e4123573b8b4a01443d78208ae1350bcb845739992231b41748ad8ae6f05bc9ae57358ba208b2b99d359248e19049225709ae12035aa70c1d729c15cc6028938cae5f0e742cc572d8e4a1c8c31c94e91f16510ab95c1d92b5d5ca636c8686ae4f05dc19257258e9210daa74c1bb29d209a2b91c06109720efab90c44709315c7e3ae806eae3b190495e5133a62a190498b50ffa1fe44cc89d51398c8e191489c47fd88c2131a3d9c7b304111ebe3d787fd10ed5c6e0ef950cad435a8450b43af8fea0ebaa00c43128015c2e0f585610abe5004b85568581965a12a50c1eb294153a6187808d29d15c0e1878248a75b5c0c50b4b878992075c1b9950d0fc22e1c9d6571983c6027a5c3c12d02562e1c26e8b88ae2f0414b8ad4950a815c4e54a827913e15c460858152ae1f283c13c8b72813f027cb86c1c101a15c2e06c9709815e18eaa40d48127e21f9aa86c7352a1a1f9ab83c4df086d5c160f493faae0709dc5b3570196be09dc50756ff96ce09d45cc4a0d941a09dc13a8a14941b2d9413c8a0cadfb03cc23156fb8276083416f56f982162beab7bc76f1d6d027e2b0855f0e4a5bac068969d015a18ea04dc09f0006026ab79c0352de55bd602c945a976b105c5da56f380de503ea078890910302b4b6b4857815a09a2324c85711021922b77c70f2ddd5bc650e8b6d84e62db2b77c71d0d655bb65ba8b99066e2ec25d1c2630c752e5e5d1833706522e5a5d1cb8f06622e8ab75c1af03760342b74c1e303315b9e3238baeadcb01641de56e381922872b70c66b01be0a3a7c4cf89072d5b7e20096aaadbb19045d7475188021d42b6dc1152db3002c04e56d783c60342b6ac08d048d1bee38b870f0df5591e019964691e311e44784d578b16355ab69c4df2b851f6eaf587daabbf511caef47c98a4a1f22a8ec1d92a3913c619b84f0ada316043424f1f8b0e3c7ab67c03b072d4f562bf93d4ab5f1414ad75581882e56020c7c1d3031d556e28a955a8f0f0cc43c356cd89025af2b56c5a72d595b2e01c81faa83f00f4a0f4dc988e63722b64c03b07315b1e2c4939aa7c315fc9f055b78a0e56daa80c3452a01529628594a4ab271644ac956a78e8e4fea09bc1372d4d50562149414ad8b00cc44b4d9d80823672af4c6992bd1572e19995caac37124cb0d55c78d9a571aa91c3472a4554160e995048fcf1cd43f3567f884a59fab61c4df2b994d962959364ad8306bc0dd80d6ad7f07d40f9835506b605ac192564b88f2592a9c1c08127055af62c68398ad770f4c059840aad73010c09155758d4255d22d4c5a70b521c9aae0c1e52b815ade6658a5f082e32c2b5ac16d09f95ace0f38546ad63011403d56af80c20eeaaf6c01b026a57b2b56c5dd0b2615eab55c5af07795aa602e81c8ad4f084c16f56a599a633042688adaad47078c05581c8ad4309e45cc5133890e123489952b1a5620aa415d91f4a563448415590c2a183430415582a92219430686082bb23b94326958920705764322958c2ab055244ea8e8d2b105564742b23d64700d95a7ea8a829cad3b14bc05781c8ad37075c0a948ed83e20e2c2db940291d723ac476857aad33211c4124ac9ad325a6c60f810515915a6e086810715615a665438b0f02162cb2b49c43b0a164492b40c6310af559fe1e79673aab2152c0d781b309fe1c5c9c95671814a106431083f88e9307b43a48548acd31c3c38b86f4accf1cdc35856658852598e057966183d2035aa0ac1e328290de60f28378acb310cc32e565583a60632b25c03d057623c2721cf110956390ab1fc66b051957be294852b19962cf42898cceab93119c6784dc981c23722a94c05700f5544665c84cf197952167208d7e9dab00f476a4fa79f4e2d32a34c7f328971e9474e541f856207f2a0dccdd19f6105c5394ee389ca3b8c3ad53a987e213946585353820a30ca742c85b283e1eea706c2352b912a16296852b09ca330a3c9c465150a1e4a701ce851a4b1ff43d147938f263da42428f4c8f27122c23f8f58825f506c0978d25006616142dd8e0303fa397415d93530f25380e2c284e92a2137ee43887a5112d35ae3208cbe98f703b40924abda7525912097ce170b7604bc05e8d6b1d3a1e8c3b78e41114a3b82097ce17157a3b64294852f086e385c2c28abd1db21c8c38885bb0cb20f8c1ef8d6b1dc23a8c09780371d3a1224a944abd8b76592c70b8e03007a2af4158821b1bf52af627485851a4e543c0fe44e98b42168c2dd964b0b42168c274941a8f2714b4297948489d30aec2d085a30b3616ecaf7963f28d231ec274944b1c06086c6928abd0f26588a55ec5a10b46506cb1f946918f613a42a785590a5a14ac01881fd0f42219c8ad8abd1c19456e23c868498f716842d18c7b22b61234a0d515b8b42)) (q (ReplayFast.packedGroup 6 0x10a406b579d889a0f3c27c579b8bba1872bccc1f103ea0b6abcbc7170e1e1be2bcac1cd0a7a21544298781280a5d26ba48152af131494a5286c1107e2192ae5d5cb0666057c3ea4af384ea2bcab8bc0330eaa5b12b80cb6904ea2e6ab7dc27516bd5a0631a9680a75b18cc9d654e98e3a3dd2319c6330c5e2ebaa49c511020e14eca4981508c671c3c31994a729d15a8639987c385d61f0aa74c6332ec25a823e1c1d70f85425e17294e89eeb136c84b482f8256076417397168c6718cc5d647c3820a0cd47ba477d8d1e04ac38b871d0efa1f0c4179788970f08341134633952e18ccbc88b8692630b9c5b94633adf618cc31b8639013e1c745c384c912621344b50978d0af62e9c84bc4490273130c25f813907792e1eb7d8b872f26425cb805793a0322e62b80c1d92e0221743f28b992e360c9c5ba87170e1e569c37c8bb097230e3c1c584be970f18cc31b809f0e3a083417b82db0ea207d45cc8927170e2ea45ba82eb0af60a4c5c884cf06525c6aba5c1f5071e19dc2bd56fb8c7224e4b7d8bad0e622a5cba59791899e2ea2ba5d55317065d2c1738b74ae9756f450b95b90e1e0be41bb832703ca2be4ba58b74aaa70bccaa9978f841a220ab7dc639127218cc31b809f0e3a5becade95b905f2072c0d881e52f222eb4398978eaf235b941de820f04455e3e29084c5098e13241c7854112462e9454b8b83142e2be4428857b06c204ac05284530eb205845d54939975a10545d24937926e24e42bd56fb85e65beaa4ac68f02621c5c38e88330f8e5e22a3bc4d103b2041ca4a947689df1b140b284ee92630e3c1c58939097e133c498578d83e607c442b56f9adf22a4c54c810d15055e2e9b484c4af1312bcab38439050619e2bc3cb6704e6285abc2c3490ded5e0e0448246af0307640959772aeff1b040b0977d8dd22286450818caef71f443c857778d860c0aa9bd5372bc95db63e382ca8b9b0cdca40409f813e5db42e69776aedb5db4219809eaedb5db450b4191820e0642bb6d76d013e18bc5cc827316cd2a46548827315295de61848244aec70414bb157778c16196abbac60b085e196abb9d4950a755dc657c976f83ca56e2bb6c09f0b9e5cc2bb5c13b05c15da6082833b2a0a144c42a88530f0250140a881a92ca95d8e19d97429fa354dc7e8575d826212baa32c5132a0a0ceca325759aeba5d6458d575d820a041c623575982162d3ab7cd7592df22bd2bacc105020e2ddaba5c1d90a82214ca0281052e2a54740d480c3031551eea3d853e9433106c50c573d841a0892a03c2f50d65286620a8a1899d7501c29e40d9809e587c675806e813f027c06c573580b2102a04fc09f0b265cc6387871d05f21aca5b5ca1b04ee2daa384c3610d1e1c24adf572d835e13f206cc0d9175d5c96289833929015c6620a81a583b2456206cd6a1034a036484bcbad170f1054b7f86391749036604f859301b2019c5cc87330e2e1c3c38e86b305ee1ac41719097153e2dec5c38337064e1be45e650978e66425ab85c12b29dd1d3e03785f50e9d52ae39a94ab0fcd5c063988540aa9b04ac0a940d981b22eba773d7590ef90366b508baf01b210c406c8ee7013d54f63e382cc9dcf104c2f8871717322eb4b8c8af903be18541ef8bb12dd613fc19c95af17550366a56809f0b26089c133822d05c61c3c38e970b01b2078c35884c917322eb47738af916ea53a619a971a96db283450e8b6d174152b6b7f8baea7e32a5496eca9104ea2a82957d395027910ae21580d6a2b31cc43248540a13300cca9e5063aa9a054a04fc09f175d415e39794e09ec3075c08283351ec205523c1c78302a90ffe07a81c8813f027c1ff905720c609d43998b670c722e940d28bad082a425e54b822105c6019c387871d05ee2e0c09594ef20e313243585063a01e0ffa82bc70f0e3a1744359501985d60ba45b7409f975e0ffc38b870f2032104cb9a82e3013e072c0f481e303d62e6457c8bad0e6652b45d883392a0a4fc41b9502584ea2daa80cc0d507fd3b9e5d68415174a18e40578b6701b209d4773500fab7a2e62773c1e9173134de01996c5009e1d521ffc3ff175d1d4609d82de87ff1744b5085610afa5da49e090970c821d4401c96cb0f361e8c9c49373271e1dbc69b976307de18e41ff8e7f048e3b9c8d04d378c8219149e085611a6e18e412391ab1dcf02049c18277013134de2b0855f0c765b9412c92dd270646ac1318f7122cd1d4632086452782158c2b0857d20fa1d441f7863907fe091c8389019010e34dc022909900f6006c02b822505e65c0414d82ab204934de2eb8d3720ad1d463a890630ac215f42af87250e4618ec21b825928620df40f6821b201e53a402885a52886082403d9373005a3b9a84bd6a122b2425c50b93ad019218e4bb19320a2b35d2c74e87a30fe21e6c9b980390c8e5a84bb48561142e4eb413b863922b2011403d804b00a6015c9c6826922d25cf4a18972d2e4945662af96e50afa5d7421b837d2916086c957973122b15d762be83972eb95d2e323907f2d42158c9d68639086e0df4179974b16e95da6baf96a0ae97426c15582bb204e4d7cba55529808a54a282bc1fb2d96010482b4d8d9b1a1e6abb3d6b92ecb006c03d5763886e5d8617c837caebf0be4116575da57a191c96753858bb217dc439887d27121e949c281fa9ee3) (q (ReplayFast.packedGroup 6 0x3f3c23c8fc8b06f19ac34358358cd21a1ac19ccbf195a105465e5647809a591ac18ccc5099a2b5a3aac0330eaa07f2c17c40327fd2fde0fa8bf697d319dc5f4582d8102383aa8bc5912ea14b4e01e9636966316249694a8d89661382543ca8d150d203e4079516950f2a1c598582b81e61172c14c71d0b5e04e4bee582783be075c56b582583ae07445445823a24a11d487e582189ca26c2c0ecc8f303a3242c0fc5852ea13196636841518c9607620a8c86b0370f3c2054a8d950e075c0e88a8cb03308d40b5834506456026361815f0dd55ff611a834704a1228638b816f300e0c92375c8a10dd55fa60778678a7d754149f594faa96b0d449fc4b0b9f76030c81e4b0794ee2c2c19d8b06a91f1c9439185e704965ff404481c897ff06a41824a7797fe09e453b548b983a09cc5ea4d2f80f6089a68ed3c1044d329e81980c31f65327e30997d4993707cc1274c8594ae0cec5194c63a7a63942604c0510415301628a94b497eb09dc5ea4acd84ee2fd2522cacd14892cd619783311669300619d8c8481b33ca486480d921812f9615b912094e72f945398c9a97ff29dc1398c0894e709cc5ff4a51839a0414c044a2994a229cc13a8a28965f14145974a2f945e295a5f3c41b15b12b365f3827915992fdec03802a97d71c9439197e9291e08625f4c0f908c12f9e5f38c6296675f042634a2797d2289a583cb3304ee2c1a53bccab04ee2faa525c591291529165228a7714952f9e13b8bdc9417282c19b83391401282e505833514852f7e0d7854a97b709cc4cf4bd391b209d44624acd84e62f7a53bc2751445288653b8a20955f1094a974a7d97b609e413b8bd294ef290413a8a32945f28bc13a8a8094a709cc5634a27949e289c5314a2b94ee294c5154a2d94fa28b253bca7704ee09cc64f4a7d959a09e45574a7797ce09e46004a2d945a29f2529ca5304ea29da5f4cd2f17ed2b3665382731809289e13a8a2693ff27fc68e89f704ea27ca557c27717d127fe56689ff04e62abac0bc9f915b209dc5534a2d945a09d452a581581de1262c09c279159160461988b24b01f2fd41398a6097ef2fdc1398c90b01b543c0fc580b8bae355ac04c2852b953fee01c8ffa8efb1df456b55378a2654dabebc2850a265f5ac03c7250e4603c41ff58058476024ab9bc1732e6d10ae0f580af0855600e3998372b0030c9c12b57ff85ba086c17057fd811a5f8abfdc2a723e95fe68e582ab25195fde09582c897fb09d45fe57f5a516190494457f3859e089a603c275180d5fc6057840aa1970aac8654f2d8b223cb2032c0ab00c95fbe92b864124a95fb602788aaafd700cc3aa81f6afd3017cac753398896130a899d1330c8e191499c4a8783be074c0ec8a86afcf30dc6198505186146ce8b9825b23655f9639287230cc15f8e2f3824aafc30b8c116539d83d64e72befc7312f295f762d783b8ae1b06c4b8657dbae365f12beccb350a0e3292634c12d025631a2bc5cb912f152ca61948335066e2ca2bebc1052b952cc656581cd16615f560f98252afa7323cbe2d7c519a15f465a0827516115f3e65f827517dd5f3612a832104955d0e0e99742af970cd45a157c98e2e1c742bb867908a200aa5aecc9919523094aad8b3096172d7413a8335066e2c2a5aec335066e2d72ac7c7250e2e1c8c387958eaf8b09d45fa57c3801e004405d430b81ea0c2c14b57c180ba0ef2bd3c43101a912be21c84aeaee70a14ab35731811a0722ac7d467043153a6013857908c1525624c80ef02394eb6ba5849ea6c3078cb60819aa68706ec1924ceb820e145439684d12f292ea60d897a695a313442889772924b141c0b09342831f144c675818e91074d84abd477d882a2b42319c263110510d62889794826f07cc0f881f52b1d02169d680852f865f045d693ad0ba61c3c38e86b3152e4eb4315862d010a027c2e9973105c60bdcbe294e90e3a1c3c35884c917321c5c5c18b75175252543f087e72b4e0c9c4208bb0810b027c9d685d30e1e1c7404297c3086a1ae4a6d84e10ba604da21aca970c66132421a8bac8c67174cb9882e305ee5f1409b8ba729b656ac5cf8b7b17122f0c0eb810b0efa054a09bcbad0e1e1c7426e86b0810b027c31993ad2f862a5c314862d0c56249429885d30e3a1c3c35c84e1026e5cc45d384c92f26021209bc71d026e4f2c09d96ab2e96131a492cba7124a5f1e2688a96924b2a5cb9882e305ee2e9c042cb990ba602142098b750cb617343078bb0810b1cd405e862d0c3e07645d28b67124a2e0c0958084af8b18ac31483a6af8718cc9d697872e63174cb9857c189be10d21d3c927124615ea084c72d074d021626885210a825c54a7788510206042404257bf803a0ef2bdec7170e1e193437a57bb83a20cd41b957b983e2088abdbc4530cf15ed60ee84170a81173628785ccaf0f5e1c5cc57b38ad615c431d5749820a0cd40e683730fc21f8c3c0878b2e915ec6b5584c6a75b4eb45d757af866a23d2b6ac31f2daa0c82bd6c7170e1e5bfabd5c72d020a144cbca57a981aa035cb60957d0336010cae757a78382035a548ca9113e15e9619780c0af47112426157a182da4fd2bbec1af06f55bfe30786f48e9f1454bbe408586c6203405394dd2a2e1d6402780850e9d4eb631993ad2dfd0e9e0ec84d10216143c1d353adab7a4eb2bcfc1e3015e) (ReplayFast.packedGroup 6 0x148c2908f5d1be2121c28c8f4f02f64db26f8d5930fde20e429285210902134a6afc4750732527c674c5230a4a19a421f47ed8a4e148420f87ed0725207e29185250cd211c440f9699087d207e29185210dbe11c428b476583d601ea26ac5230a4a11d433484d50735170636f851689ab527c21f43b5876a207c7b943b594963b2c3b28d5f008a170474683b51be2149c29285210b2a5804731846519d23d5c7bb814909aa20dc40c86450839207e5258ecb0eca357c02285c11d1a0ed46f885270a4233a47bb863f0afe107440f8e1f8f4a507a3b2c5270a42536c2e08e8d076a37c40a2881f0eca032c03945c1876a37c42e08d5f1c3e207c3b88db1018a22947b34e3d8a4e148c2eb83c49c3f387c71e8f729c3f0ed46f885c11abe00c42938521043a387c065804d3117107c0378765103d57263fc881929b7032c20f45c1a9b6572440e886f14963b2c02283b51be233a47bb863f0afe17042d1821b1c3d0ea629385250751572671e94db84423dca7a3c083078d398e291852126e211942488db11ece3d1c0c28e63281b5a6428c4e6d830a1462731c5230a4a03842204ce98a4e148c290859726e236c41f084651ece3c3c0c280830a320f1c422d38f10890ed61da8f0f19d220542938521083e03246d84e3d8a4e1484681c647083933a62938523271e0f1c0418db0969303bc01543b59c7a39b42938521076a0f3c6598f771ece292c7658047082633a470e8f730c7e149c5a48cdd8e8253225a4d491023e03ac27e81270e161c5c32b8b4919ba14546774ce98a8a5acc2a3870b29225cb21dace3d1ece292c76580470a4614942098e63076a3d5c2a296b30a8e1c34a4881b11e8e130cae443b59cc6292c7658e3d1cda3ddc02385270a46104c70e8f730c7e0ed46748f971eb6622a1dace6d1eee292c7658e1d1ee618fc73185230a4a104c1da940d1a050ed67368f7714963b2c70e8f730c7e36c402394db1abe62d41da842b00f562d629184133169398e71e8e6d1eee3d9c5258ecb0a4614842098cf51cc638747b9863f0cb63422731c0471eae119c7a38e6328d538f67368f770c8a292c76584951c7a575424b85230a42104c6658ccd0e8a1512a6dc5230a4203146658ccd29b6297ac5ad8b5199938f65258ecb092a3d1c2328e6d1eee149c2908db11c7a1914c63c0c9084138f640a88211c7950363a2940cb18b013c1d54e6d94960f847654e3d8a461494220843f1c7a0374331829d1cd9629640c879e8cdb149c29098a4851b19b414658c38e7a0dda109c01b04260a5ac60c5d7079562fe017806eb17b1cc429f58bb8836106461d54ab83be52aa306c3690d2e1c9a166c68b0e3a0b34100826e8c07180c30658b98c5e61cac58c063316162de34a86b2b16b1d14316854b0366103a9a4d349043162ce15d82ab217d62c62db83bcb15f1a7426258ad86225632c53d8a704d562aea8a8298ac1f163cb0747d582be1f54a7d466f8ce619bc39358a98d321c9c33984c684fb3a743cf87b904f9629e0588248b14b564c3f6841c820301b408095e08f6f1edc13e47ed90321fb2c51c42f0cbd5e76367979cb1431b3419255738232046ca414303ab360c0a29cc72d0a1e19fc36195730a71627e34986910af5627630895e6b137492c92c84752439626634a84db0d61625e3a19704b1271cc4c4958958e6e1bd2c49c1dd08361502c48d1c1055649627b0c4bb00c20efa03ac695098901ce03a800100e529ce1758f60945329cc514588f8bc20f6ac46c5b30e4d622e53e83db0ac217849b883ecb11315841ed5881abf2620253ec3e927720f92510ca7d14415f76aa1826f0c725f72c43c46f090e4cc2c25c4252b4551f6af5802b2906015c13750ffb09651f487f427183e209c2c42c38d07120faac41c55f26e162066498329190161fe30e83eaae1f5c3c5be584bb0964b42bdfc56f2f7d61f64918927005561ee2b597c0b0f3157c2b4861c9bd30efc02e9392972f2e5c5b88de916fd2ffe3f087dd0f8e1f3c5ff82cab0ef1c5c3858658b0eb17242e79402b0e7174c35dc73f0cbd045e06186bb00d9044608b8005022161c60269641ac8207dac37c5d71bf932ae398872d195561b66848d0f0a1a2d62c35c5110a062d52b67ccd3191e0ce459f564b8b1e592a2c4c5892d9d2e8e2f38ba2966317c459857a38d325e8aa6ec62729b957b634c95ecad9b00d4b6658698b165b2ac33c6cb298d1d463508750abd304d4af4559586925652273c52309cd0fce29383f29027149c4095565aada5592c32ccd1199a141c5a0586383d6152ac30ca991776133c5db4a9b8996134454d4315811a0c5407a8178b0bf10544db585d80b25aaac2dc5a70c7561664549157090611a48955857a8a20f92c2ac1f930a7582c34458518b5e100cb72584f8a2e613642387eca0a311e4828584ba66211dc89d5849830a0454005809690eb205c43a85f8b08f02b406846498e62192429f4ba38b622e8ac22c55b0d0524e649c8bae8eab1614027875495a3074c0838ad0b0871df456c564d810e5932236c46d08fe4cbac20c48508fa11ac8924fdf890e11bc7ef583f890e505ac1ec48729cd1aee35d81f6a9cb4344871847521b1393672694e52b2560ee2d19648b07360e4246847724a160e6911847924353e46c1c8f911f3211d47d05839b072123423b8fdeb073))))) (q (q (q (ReplayFast.packedGroup 6 0x32cc546881b0cda14842098a69071e352c22989b32d0237c41d98d030af60f64aab4df1ad02102420783d9038262bc2bd4ddb8e1e088435a4d4b8a4a14846624a69951a0f3c2098a691519344ea798372987706c42a34a8d9052206c20998c69037344c29185211996206c61d84131bb6344c6f88d4b08ca2a32746c6cb0a0137c640d8c3b082629a26edc40908161c5caa44a6989f213ec38b95549037149c2908d13076a352c534881a9baf05dc9d24a699a26352c61d805d0cda0ed436584f909fe06f423285250a42149c6718453096a1b2c4e189c10a3e29a435486f52d5a1c9a6a5cd130a4614846a58dd709b633d26ebcd131a96149c2908dd709b6336a6ebc4131876352c6eb9393081206ec25984fa9baf30ec6a58717298a344c2908cbc9a9714942908d1319892f7e39d8bde9a2713749de8c3b082659cc26e8f5697bf2f7ca544d038d9e1b4c2bd4ce18b1e11c437182b9306930ee292852718760f3c65784dd0a4e148461d83cf196529a6293852114d2336a66bc0af081d30ee9de85230a4213746654a699eba121c2458ebf2c12378a414c5230a42332a411c0af289d206e676867f1875205600a8027023d1fae0088f5a883b0114a84405d876a01742c0841c8ecb011c24a93708bb71facac943cd890e3d8a02ec82308260f941e68823076a1604293852100ba176ca4f83928bb70ed441183cd00ba149c29185250a4235f475c85db1d421d946998829102a206c410884919d214647588185096637142498e8d079e335a3b2cd130eca3ac4674944b10551d9602c85230a3e149429084b32c624dec2b583cf080a340423180f300261d9202ecce11d7211c4758848b1b8a03bc6be84650a4e149429084130192107c40a87f507523a84259961b08ba15ac1e7963114d2338c0f580d300ba0f02670c5810a4e1484243848d1b3e377c01d83970fd21fac3fa88170752338420f8edf008601649f443cd90460ed41e68d031a3f37c475a4d038b023d1c41bc47d1d711fb60219508879b208c1da8581079a3ad46cc80c90fd90f3641183b50b023d1ca118d7d079a20da411c66d076a148c2908d03281a0f844118d991e963bec6aa88071006209c42488171052352c1d184650a3233a40c28f33092a376a411c66d076a208c2328d1f102a4e3ca6d8d551b3e122c6eb54db88ca3bfc24596091b99347e336882308ca0e8c1da8ce10916375c4148d1e9baf58246b24ce19b3e20a46a748238cda0ed42098ce10746375c6748823104a205c40294db1052355469e54db8a4e1484a6d8d189baf0e8c29385250a42375c6ca8d19319a360cae483a89baf0e8c2928dd71aaa3bdc69e8829102a1fd4b0f98cd1da1375e1d188071006212440b88291a9e0e8c29185210a32061468fd6091a3d20a62938521105133862918521092e1244670882519d2365479b8ef71bae3554c67c185100e632e424851899c3149c29185250a42201442398cb1b3e36246b28519078e021c0c3807d1ade35e412695990b3a1034a5b8ce709b23382c65c847100a148c2908d551dfe39b46e6540d9a060ed429185211ea2632c6d58f63319e125c2488deb1e820614a068ce8b19f36acc658d031ea219b41da85270a4a14841d18d59018a107c40a87f51042587c6748ee91e8263362598cb8b19719b423283b526e23d8c023848b1bd5340e1da8d03319611f47b14d038a4e14841f098cd08ca340ac66c66d076a149c29098cb08fa367c77f8d551006205c20f80c50746353ac65c5270a42340e6819422b18f1d042a24829818a107a40cc03b1aaa20041cb47f9905222322edc3a90ff20f3640c85270a42191cc6340878a4e148c04385db07995a6615a96d09e77512c405486f8e761512422ce3d108a170220ec63f0a4e148420e881d10de171a336c66d2d323ceac64c73f0cad62d634a86b0ad33165c2ca84130cb6191c29385230a4232d4668967f19991ec63d887fea847149429084d28b7b1fd42de4f3b8cda0ed42ca8da50b2e3db42918521073a0e8479d817b1eba1b7c28d884d1ee71e94c344f3b882636947b685270a463d741f4881f1e763dcc59b83cf16793dce0c294911bc53a560768e9490eb391433f949a8cdb19b41da8f731d7e164c7628eb90dbe149c290864510ea10727b9c66d076a3ae429385250a423dcc75a847d09a6340e41b88191a053dce75c85270a4614942908f731d6219a4238843f2846208a7b9ceb92d326324c5a83a91ee63a82c5acd7d0a4614843fd88490a320614c5a8dc4b1933a9c29385230a42191c20e8815103a4e3c43783c50aae349ab4cc5631d72122cb4c8dc4b16b158cb4cd61b1d4216841d487f510d2349a336c66d0a4e1484ac9949f8fd6508e40b8d02a77b148c2928cc29ee7148c29284b31eae0f3c6614f578a4e14946574f478a4a148424083931abf20d42694d558a4e148c7a3466d876a19b46aa85931abe15f44488d590082508a6afc7ef1092357c6ac8d4f090e17026afc7e90fea158c2be85270a4a00d46af8f570902121c2468f4b1e6e377cb0d98c51dbd3d5e2be8f569aab15f46aa8f5d090e3d5e06587ec8cdb19b41da4e8d8a4632ea731c4811be3121c7a545c18a4614842e0466d9be219143364df1ab261fcc3d28df10b264ef46d54df1ab261fcc3d2885b1bc615f40208d5f1e76010cac987ef1092) (ReplayFast.packedGroup 6 0x349ca878e9c9bc337844ff4ef18d2a130a04fc26f273e027cbcd4c0f8bc6303a770c24d2b313aae2b88eaa90d721ac8a5428f8cd60a3a610c7390cbd303e2ce8245011209ba558c0c90072020c7074959a7a64f2a445c0ad04dd13b6057852f185225644ab83c3079e0f4c61186c10a0a2ac4428883d09da222ca6094cf161e056c60781e3282a0d9c9f794432b4a307c21d8c21026a4d72558c3cf184630a4282872d0a7a07645584ec98e725232088d43b02213b0e04286589d7b1a84bb54ebb847a1b541924eab847222b2752c331050a55ecadd95669d3f1cec2a44e91829a59d2738c3fd31613986334960e9c930aac15c82bb217938fe71f82a9056e473a71fd0f5054e4332714c20d04dd3826286954e98c7318c9e54dfda62a08849204dc38b16096c3229384966b096c9c14b239c122ca459a8b229b1b121cb644d878a5a54626bdd515053d0c060af8300984f19a40708c269ae305c422784fa9adb4e540914b498b1e3c0a416c04316911e3e1b0812b0f1d123e29e848f105a214a6aec705060934c63a38376869b0d34c614bddb16255d2121c24301125cc25e8d83929c92e565f48e50851b03941464b8f8ba6196a5b2c5cb0ba215ea5b1d2af03912d7e1f2988f07d928965c884c3039203bcae743ffb1664764154910084e307cc138413386d204cc1ff87258d2e0b720ccd5210331081e23c960e84071c94103820304a5284e1fe96f48e4b35ec39280c31a62284c1b583672ca23a941018ec30bae1554c3489f30f3619049b9938f1d7a3dc473f8e9f07de5bd2509c36b06ce594475282031d8635ec2eb872504ee27ce2c58d5330d11c966bd836b06ce594475282031d8661a401c8289adee1e8a103c2071ce20a2410187250e2627cc5129659040e39c4144836904ea28365c582e9154127ce392836b06ca2834af396f0851315541b3836906d60d945b28b811ae20afc12282431c9215c46b6420793e62894103827506ce0dac5ee82450ae20da41218021053e39241018ec328a23a941c285d50aaa1c943898ebd0cb2168c6fe857f17162e54144887293e70d9c1018ec317ba2894103827304ea0dac122857106d2090c010829f1c9217540e281b5044203446ab8a13050a2842103c2031d8607140da836b06ca081c3208a0d1d7a0a1e11080d0840f0d941018ec317ba0da45c08367171e0dac12285710486008414f8e49050a17546ab420386ce0dac1b289f30406382c6b88b6516c60ca45af420393e60d9c1b582071ae2178c1258d7b04060ae47644203807200840fb879b0f461dbc5e88e49040638fc1434b1f8042004408e428780720dac1b38d712ca258ac752420386d60d9c6b896511d4a020c1c283270aaa06d41b483651b8645c40c180df012a1d2c1398203163d081e4f9836706d6357471496510bc63a941258d7b070a020c6bd8039004215545e88e49054e0a1c0fb82070f3600249b9820497a30d9c1b48296850f35ec1b3836b054e2f442aa8039054e07dc14398711a62361c05e93c09b0f1e7c3dc87a30ede09ec19580949abb0c9c68bc22f049d27ce2aa8e91144638a46b889f31a6201346bd8d171b1927ce7488d5d144635c47148d7b13e600e475287bb27121e6c6c381fa9abb3a4475e8d5d1af600e474e87a30ede186c6bd968906ce0d9477883569abb3a445118bdd9ae228961b58ec9144a370c15d8b5e944b0d9c1b4836b16be55dcb364a23849a382a4f9d65300725a242aa8a2300a23a7c4f982211ce1288e71485551ae208c24f9d6531ae20da41b596f507fa3aac7308a251af6032451182e913e528962aa836906d60d945ee8a25057e03246ae8e489cc35bd40e281b51cc20ff406b4e61838a5bd43928429272538ee9ca96b89c2f075c0ed89fc9c27035cafa4de185ce29126d0c4a710ed3546296852f14d10e066d08a4b1d760e0478083e11eca61a43cf87a7095638ec2ec858b07ba17dc3228f2287030e042c78f688f270fc42538cae870336841c08d5114963aec01c81fb0f461e7c3b787a71bc21e4c7098f689bc3020c70b8ee10a5214bc6f08e411c3a2ae47a68f39094e026405e95b11e460f8c21b967d1ec9384e73080390576583a1c0cda1007214b42958e131ed2163c7aa8f01095638ec04081fb0f361e8c3f88f5b1d760e041cc874b08ca11d406e845d1e713d6e2558e3b07ba5d440628f22912354fc4484f559ed2163c6d0808300723d52709c52d0a5e01340278e129eaf163cb2798349cc319ac3348e612c1a3ce27a7c7230e2219641f1865e9e8f1cb47e84f3381c211e46f8c6690889378e6f190cd08ea43126f1c48d08ee47ea6c6c08104611ece0b880fa846336342a8854f0f6608c26c6c1fb1a3e1e6c2ab93890461352e2c296c52a1e36fa68fcd8d03f532b6284889a9877142ca1a94d311352a3626f8548907f1a5425f4831907e20c2534c5ab077105d60ba8a6886eb07a41ba483783d6151a40dcb3f26a62b5a336c1770dae0c821ecc5ab2c5d0ed69fd835680bb104c40d83d90a8a0174209881b151a0f646f1870d1876352c1da8527106e32b202ec41310362a341ec8de30e1a30ec6a5805d0cda0ed42939371001e011c2a381b1098a516c68f8cac987730ec3b94de38a4e14946578d4b87b259fc5464d1f9e9e12146f14a6982e200aa41bcd1f090220da1ecc5270a42)) (q (ReplayFast.packedGroup 6 0xd4038494b86ba0d8c4a5462786c6189a8eac7150df132b687e8831195943f621d975c9c7f41548428475212938a60ec9714929b53ac03d490f9c7e26e246bc821110a60d2431c90f129a235c0b088630eb12e460e681d511652ca6096969a93af02b471449d59362553c48149cb8a4a148c4ea49c386ba0d8cb2c491d87120e341f24863814a028c4e146278c4e218a24dc4c91722126a475c50703a61cb4bbf4565aeda1f4a24dc4c9165224744eb95cd099200a41c48017071e126c594891d121215cc2b685650aee23ac0148389002e0e3c4e5811f020e4d1c87e846721f1247626491f7123a47528fbc4c92b9a26d2791cf23090211a4928494d86ba0d8c1bd894ca3c3095c129833f0495270e4e195bb1299475647384cd135546c619c95892a56569a82bc0391cc12ca64d684cf11cd2c8e1ae836306f6250a4e8c1bf0e4d0b6e34b82da938f4dcc604494b86f6252a4afc0390106541a3cac58b0bae1e540ff4937a71e1d6a48cd7af123124b615c82b7226123a63a194248e932c8c59441258e920c9c2bb80290aca15cc1c4856d071a0e3c09288e91f8a0d241a8834f30ce0a7448c8937126a267c8f082a12902140c24c892c91d30e241c78499064e03940338029002e048ca96895f125a274447489c7069654fc1719057133d04960148017123a0494ab649c78aee00a41c4838d138e0acc15091ff25fe4b2c14e959305f60c243f495af2369271e2bb802907120e34c48921d053a564c17d83090fd24e2491b943f23111d261c48749149649a23a4c95d256615dc2b280250ae615b41c682a7056e4754ac987e9271247dc47a89c7065e0cd4776837b133e24d41238749126e141c97e943f236147de1c4838d07d6186cb278902a3ab0e2400b91d51dca43ea8f0c38d071e47f48fb84e523c14ace1c4838d2c3e505c52592b2ac3f0e241c78a4b2581505eaa798210712292c96452ad8072175c4f982791d6d0dfe019858b1aa607ea072c3891496039490e82f7282d03961c48a4b05c6587c93490530712292c7e5803307164ab4027838f25820e34959857700520dfc00b80c3010602643b387690ede1d2c2fa87a301ca038403681f723aa43ec175829d1dca0d044cf4d3185f234c20c7c72d031d59661bd8948ac9f0cec4dd561f864e0dbc4cf95e58e860ddaad7d389287d55b6a9689aaa82f0e3c1c492c1071a4acc4ae8577005225e414d91d5050a255427292c8a81f0aaca0b4071a81e01c2aaac7150e161ad2604c5a5181154b61c4838f22ae4b2ca77d13108ee4caa9c2c36106c62512746c38d071e3a32724c4c930b138fe213838b071a55524f6c51303a61cb426594a52a5a14f24f4c4df12390dee1bd89dfab7a267a4e3c33b1281265e2708e9b098d264e3a195c09323392471f4981899e53ba4b6c029003e009400b987c92ab0e341c789891bae26c249ec38b071e04ac09689811ca2275a1bdc8c9133e5dbc1bd492989b62e421bdc37b133d24760148389002e0e3c24d49118c5e23fe30995e691e70be41a648e18e2e09b2441c6c328690dee1c4838d07d6220c1bd801f0712005c1c683e5127a194403d975e91070dec1c4838d29fe14fcc4283e50c26104c488899713da25b43c3976113d114fe30d988486f7554cadd8389071a0dec29f94ff07d614fc30d89c7133626142938971122a220c479453f8c7a15dc01485650ae6621430e829b0a7e247449488e1123223d448f852711070b9c09581052f4914fe39e83432efa51821bdc63d0aca15cc1c4838d0db261fc1c4838d071e0fac1f285f108265d84af2853f2ada13e40d781bb0e161c5c1bd824d04d914fea7f872b2aa623fc0e7853f13be264c4c089670666220cae4453f8a7e214c43f95c91322255419d95ae91ff243c47b88ff121a07749c255e5ac3e243c28295e51219587e286851313be5796ab681af2b713f8e84a80c31fc52e4634a8b908e9f043433f874e8937047424d55d38d2a13745c855c986665792776c38d071e3bb2addc63907160e3405c8410ab630e2c1c6862d0821555e99392c908ea4cdaaaac62d0811553e0b6956caa93077c19695ae937b0e2c1c680a3014a26f2a9fc38b071e04ac096953e8dff02e437f553f92f639444e549bd937a1bfc4a5553985ea0ddaa8fc2f50d2e0b740d893fc9bf3196cbde865896470ce45914b2996462ca46fc5519a4920abc946550f9656324c9f58c74aa1b566cbab43038d860c0aa79c2b91c7d53960ef82eb2a19536eab496ab04dd534e39384f3293d533e126835aa98b07a49fe54c186ae095aa4fc66f08c15136b2883eaa89705ccc02543ba56e4c64246911896bb074c283947a89db13b45ae54358a26074ca39542388524deaa06c5b30d2a58ba9f4c5eb0622092a9dec55b087d4e962ee85df0e4d3d1e33f84d11e8d4e1619895aea18f44c415590c6a7070acc157929ca6a71864303857aa6730984a8f859ca59f511c2bd85e304d93d1e2878f46a55f1c2c33c51718d2e574a5daca1d176a2f2a862c1351de142f634a93389fa30d2ca264f698f3a155cb2d4f659eca191cb8e4f65a57619149674f5d88361e1a7adc1eb01ad3d56a9c8f5521ca120487a4f55890612149374f4da6965fd2258c12b03b2133c34784b102ad3ce638b826a9e47486c23592229e07440423e90fc878316cc34a83c09e03) (q (ReplayFast.packedGroup 6 0x7cc8e5918d058a454a1fbc32719350bfe4a382ff133a07cc0f88269036656e217fc2c7128e0bfc13c81f305fa20c41fb8327065a24ec12889ea87ef02940ee81f103e657ac134871d0c3e1c5c0dd81c1026e260c1fb82e911dd0fde39a835d0fce52acb8d87e3099220441fc83f7074a0f0c26284ff13b22784347813109cd0bfe4a3827903ea07c40f995eb27ee09a438b934313290bf613881f103e64fdc4e242c7835a251c41889e703e207ccbc6826911aa06cc13c95b913410b1617e82ff058a0b1ca14483183e207cc9fb47c3b1420d4a3c6c1ad128e09c43e1878d11a91f0e0d6894704e2106c20c89c08f1b1054465474f89be1512138c0b90c7209c20d6c9472f1a57ac0d6801d0e1e07c400a949900f6089c256c1f10d5e088a1d3c4df024506b64a395eb03e607c413481b30e1e15e42b385750ade06b42a583df0f8506b64a3978d118e251caf5870f03e607c413481b30e2e06ec2a484c909fe1c7409b878d03ea0c940d6890112ee1a3c4d789a9130e43f4285883111350d7e2bc85670aea15bc1d341ad928e57ac0f8956903e64fdc13480a103661c7409b878d0ace0054387871703764dc400e81c10a9215e401384ff08c2218c26481f5064a187c4df89c9120e274c28581ad07d6186c49741ad8e9e06b447c88fd121624144548912835b06b44c78973131626544cc83610d1e1cacbc441ad8ace15d40f988af0be218741278327035a260c4f089eb115227320d6c1cf035a273c4f18c3b12dd06b60af835f039e149c361872b2b92227c44c8811035a217c2569670915f5f54499893f123624ac454c68f19591d3e4e489db131a241c4ec89d30d820ccc395815f039e1d3c4b048638e3a5ec23e1d7d5074d1e363878a8c8f134a8c15591cc84a3186c12842cb9aba0b2a377c1e703351bb637787010dd91e1624a93328eff12ccaa1475989b601d22bbc4cf165115ce6698b3f0a1a332a2b6c71d0e1e1ac229fc6930b71126e65d8c77198232e47528c66871f455c4548e4929dd0e260d981bb03350dee155960e86ef120423592c282b711f423d8467258d054e28585150a22342a092d043250e061487540a3917a231445c88dd118257dc468406580ca0cdc19a8b5080cb312419c8b148053083c0324025898e138200bc01712b9007e3988e28802f247424d8125003e137cae980252a9e005c014812307120e3c4d688e7135626c4085843b21f24494243912a804b10c426f8903002e00a409195d30146126c1c789ad11ce26ac0968b91020a5a4c0a989b112aa1dfc7768759065e501460289ba803f26d44b6801f004a277a00fc413003e14fc1bd899f0e860be4ae0837702b609dc4a4453f803e18f4051849b2e3622dc13c8337066a0ca446f88b32a46230a0adc01f0e62126c45788bf105e22ca012c413003e028c24d971b04ea0cdc19a8329004a14fc4a88915133602b4a80402592322504a2b891e803f239c4dc88630f0a007c2b682190ba6005c012899f05f256f43c64025804a243c4d3878512f204ac4ae87890146126c0eb815b13760cdc39795a729c21f0c9e387e300ce240c08588592dae26ac46484df2f6a26d20adc1d7121e269c293878512f204ac4dc88631292233c4ae857700520a6c0ad89032b2a22ec1948988804b243c4d385271372218c4a488cf12da1e144bc812b12ba15dc014829b004a15cc0dd81b32b72267c0eb88f513766274308815b0e2e240c1a897cc91eb075c24d83370e5e1f0c9e3890301fa066a467c0a1014e56c44d3415b9386028c24d810520c6056c0b08e8d136122ee4ae878512f2270c2bb802905360e3caca9365131226c40b2977b2af5218e014801f004a005cc3e89111371210e39f948c8f1b01ec1154789893604923c2c2f71372007c00b8927071601ec219838d8ba61a321c5c5d304590dde3a18377067e0e2a051c0a311cd0de639f85d30d65028e05182e3312e0de44cf438b8aee00a414e951e8147028c171857700520e2c1bd82e912f208341c6438b87162524051857700520a743c2951f17b51e16051857700520a7445d951f05d6267a3acc16502be27521c6c29d05b50e2e47d89788147028c1bcc2eb12b9028e171899f0e86028c1bb40e58d2e0b7a051c2e3133e1d0c1bc833f11ea0e3c1c68dd707160dec4cf82e323ee1d0c1bc878d067e210c72889cb064e028cc4b8935128204140e6849b02c21434ac487890f0a50143c0885303da039449e89e92a7d039624d815110c6019c07284df1296233c4de875883db1cb429e40a3871e0e346eb838b1ca2267c8fb874306f625c44b2894312c604b49fd8b23093607b40f4896711761cb4051892490870c9c42188f711f70b9c4ae48f7839a4e144c2897b12fe254c4a2850d1252148c0b0897d2b1204b43c295bd0eb2028c45f484391ee0b9c47d437986820de23c6c02908ca005c08f82e323ee267c1c7838d1bae0e2c6f18e510f1a042c4218915121a242433f843b2255210e0148465002e047c1c7955b13ca5a4c4ee478d92e223dc4b28963039a0584a5289ed1086259c3c69433064e30126f1c57708ca00a400b811f06f6007c1c4856d071e0a6c10c909f23fa0b9c15f88f71bc6041c85f51fd8aee00a414d82e323ee119400b811f130a23ec4a9867f020e0a8486651f7a3ee267a4dec0a1137947de1a198c280e3) (ReplayFast.packedGroup 6 0x26d621d85290a5626d45a58b4c936b14a429585130a1a33d23a9c7531be611c42438dd91a22371a3a9c47d1bb915deb0483ea887710ec0db81bf033510ee4f285770ea614a407e9475136a0d441a7843b16f62e7c6cb8e4113d63a041758a9e936b51d43a980fd0aee26d428489e50a522f344f48c550696365c72089e71d0227ae4f586af1e6927ae23e8f4893cf14a465482eb15e126d64f285770ea60c9c29481b7037e14ac5e2834b06a2066c650852b0a523134685867f0e5e51d44da84671e9126d607e852b0a5231342968d0115d2075c4da49e58aee1d4c295850f0a06279c4f589e513da2f241a58ca493db0d441a78b9c93d714b42958d0506a22f024f3cc5106a22de24f2c5770a061d4c4f283510a562eaa4f2c5770996140c2878753064e14ac4f2971b05d62bb24f2c1c70826513c4f345778aee14ac65d45778ea60c9c29481b7037e27ac4f689e5177e0d2c0cd8c49193a15dc1758ae28aef32742968cf301fa1f9c3f087810aee2b8a4f2c1b7037e066c3a98351064e0d3c5cd852d176e2ddc29489eb13da1cd41a48b930d8a077c4f28b850e461c64388871f01fa29ec37a860f177a09d4aa38b6894f714b45db82e30fce1f843c08577153127b65dd835119f927ae2828f5e887714a4296852b17862f1421d8bba93d314a4296852b1a0e342c21d8cfc93cf14bc4f385030a0a337c20b8a7493cf14ac29789e7082e33624f3ca6f0a1e29ea4f2c68f05ca0a145ff837293c73bf42728f3493c304b471449df85763d224eec9db1be60aac6de49db85760aa473749d989464f4424c49d592ae3152301c6930d221c7430195e693a7118436386f893a319fc28a86e8939f25144bd49cd8576432a4e5c6010c1615ea4e4c605138b18544b349c3882e106467d49c19bfa3f524dfc03f072926b615a8145184d0e6e2c684870dbe2b741cd498b931604d4260495796321434626491786be245c1a58956803b26b400e43f7814607d40f883f704b64544155914085ff0b9c17582fe937b40f44ddc2ab2039239615d90ba91c7239417288e293731a5435a49b5825a4f1a1fbc1f503e645f4155918a85fb058417e401d803a0fda4d8c1cd2fad007600e801505f201ecbdc498d8a1a26324d7c5d3044d26b600e81f1002a174c69749ab885e0e324d4c16d26d5269e2c9861c899b618454d8a9f099a2f0a4d2c0612d51268e39894b09343113424c499f9286066a4cdc1e3133325bc0cd4995812217b412347d38fa61f1cbfb498f816e00aa4c6c161290e5d54bab4289818600cc1449868931712fcaba8699053526262c782b32da2261eb0581f880130004004811286270c4c1ab49858d82141442f885103d9260e02380ef092a048a3d7c7af1811171e2f5857a8b8b171c2a785c4930316bcc46497fa6e64e343a582591c65005e00b92ce92fb005c9a9497b802e55ba4bcc0171d5520b600b882c92ef005c5b24975802e340a0bac01702e9066600b819892e7005ca3e4971802e55ca4b7c0172a4125b600b987492cf005cc4f4965802e537a301c0170c05258e00b8bf692c3005cb9b495d802e54924aac0172d01254e00b97a892a3005cb5647db802e1f6a4a5c0172b9d252600b95de928f005cad24945802e511a4a1c0172a7522b600b88ac9283005ca0e493f802e500a49ec01726cd24d600b93689267005c9ae402b802e00aa2bdc0170af524be19c975729e21bb2495c3312af524a6268971085971f843ee87c70f9e0b2a493c12d0e6a2602492c6df0bf1247e13188a584a602123b6c8a50dbe1db43b8886710fa2476343891b8ab6227248cc8a71ba23c7a48ac03d06f719ac1bd4913868a0472093c12706ad24464d2985f1365243e33f850f0dd1243627e8b5e8cbf1c5c32f41bd837a274245cc1d3117122d62b188b4831f074c0c748b389a222ca1bbc47d06ed00a603b80288e930db43a4490b864e53ca44dc69111352426b5f835e8e9f1d043a7490780824eea482c4db2179240e3a1953891fb00e45a448fb8b1a363247cc585283d23de39d8a8c91eb077c70b48ef8d22599a473c7351955017602e8dd291bf017475648dd80ba350a46cc05d1e4d235602e8f2091a7017472b48d180ba38d2467c05d1b1d233602e8f2a9197017477948c980ba3c5a463c05d1e5d231602e8ed69187017478d48c1802e09640519482917f00dcc2448bd8666602245dc1d328f522e63969536916f15e4be448b58ad64eb2459c1cd292522c6286977e915f074cbb448a9807260b244dc56b1ee92266175974890c70cecbd54831839a5d8a3e4c72d28c91c2629287088f1b1884b8c44f18a0a13c2236c48508d916c62d88bea89cf54f43f043f781460fdc139827713450fde5e980a286bf326c1af4361815e4e4a17fc2c712e90bf62869588858f07d40f882c585ee0b6a138c05d1d2d06b617c95e48147251c0f881f310ae028a09bc1f503e20b6a051c94704e206b40518831086d028e4a382c701465e343c682fd082e20c446c40a3858e251c17f81f503e207ccbc695eb27ee09a438e861f0e2e236405081bb0366070409b83252b721cc445a88c503be230445e852107ee0b141b088dd1172028c17294ab2e36141428784c909cd0d860ef836106a222e445882e5050a057c84b94ab0f921324288850711a2139e466877311a50b161b081f503e2)))) (q (q (ReplayFast.packedGroup 6 0x37cc6de866b054a60fa088d60d01c604441c1ce8f1c8e16343434111ac1a044415a82a31cdd0446b06843b08ca14a4296852b0706037406f84631a5a39bc33181450b1a4ed408887ef02f6219cb948a8e87070e0c3de48a3828a35823dec43b08ca34b4737814513690e0e21d84650f7a19ac1c147bd887611946b08145155626fa1c1c58d276a59dc3f7411381c610ec250960d15160e0c232852b0a5e39cc6e38ecd1c960ad406f866b15361ef469a804f028a044c3ba87790e96223403e88a31d8e623c75480831afd1ef606f80e31ce60ad4545821f1c02169402882bf2c7e1ef49bb820a953700f46e34a8d951a00fc01a8d20951b371c0188d349517354475180e31cee10ec232859127b60acc777428d857e0a841464a8584ae094c11e83568e3f038c388871f0d690a1e021811c81c7038c388871f0d62087414349c38e321c44b7f484f9ac21b7c6ad44e999a6270c56d412f955a0f6a071c28704361abc21d80e3092e1244b118719038e1c4429481b7037e14bc0cd89e30dea0f8c30780d32bea3cc478c8d91030a278c36c964a81c70a1c35780e3040204bc274843b08ca160c6a383928d0f10ec23283930fde219c3f9877b055a19ac427868702f61b644f144e98d5e3b3469a80e309d20aeca4244e9806613a4b244a7b830a2a2a4f6d869277e1d6a4f5c19b13c50e6e15e829a850f279c143839a93c714a429585732bde141c2828b42850f071c0db828693bb00e4b074889818a22421cdc9e3073622244f3843b08ca14a429784372bea1abc1108f311d5e12642c6960d13ba4f6a4f1c5d313cd27762c782ab1c9637dc72c8d2d00a25a121cdc8890736279c21d852d0a560f841f189eb13c627749c38a8c93c710ec55c849713c63c7478c8ef5094e2a124f5c39b07c60f8421d88890a5a14ac4f58ab9092e278c78e8f191dea129c2728c4a93c714a429689e307e23bf477c8533094e33124f1c5290a5614bc6598cb10a66278a4f5c1bf073606dc0cd83e313ce1abc4f58ddd13da366a4f5c1bf036e066c29489eb1b2237544f6c185162127ae2998c329113279c1cd88891aa20f841f18eef1da63b643578edd0a66354476c81c70a5206dc295852f13d60aec6e58ab91db61394b5b822101a527ae294852b13d62ae476d84e5189927ae6c28529036e06fc6e5819b030a2cfa444c9e711121abc777858f1d4610ec23283930fe61e9402084992c1a4f3472748899aa2279a1cdc9e70a5a14bc1cd888914d23bba444c39b13da279c21d84650b1e27ac53d8d511b963bac55c86df1db619a4340888511124e3c41087a715363b4c2728a9db182002c6f84a9b8956229c7184a7b8a5a14bc5348ea293d70e6c4f3852d0a5e27ac36f8a691dd527ae2c7843b08ca0e4c3f7886707220e6c4f389d913d61abc24c49eb8a5a14bcb068a691c9d27662c782ab306d0e6e4f689e70e9a2a6c54e86af070610ec24c89d90872583433189eb0b4a386c7008df700820aac1cd49eb8b1e10ec23289eb07263b1c72582ab0d0e22143cb85d70bb23aa42558e2c93d7163c3f487ef0f2e219c34382ab13d6175c2ec8a7b0956388a54ec9e713da1d341c1843b08ca38847bc8ecd0b4a2cc41c987e90d5e27643318a9c9537279c35789ed0e9a0e0c21d846513b2198c54d8b310dbe388476685a507261fa454ec7970bae17647214a9b93da1d3421d89d90cc6126421c84651ef23b1c4f58041281d1d3638887190dea10ec294852d0e9a37b455c84971e863d4c2538add15351d3621d83830e221c6437a852b0b162a7424b84911be636dc6ec86df0b4a19a46678dd909ca373c255874d1b712a7638887190dea14a42968a9d1be63d6455c8a9b1e92129c56ecadd0a0a331256ec52d0a56330a54ec3830a561b7c54d8e111bba169455c8f350cd2333c4f184ab1c6e1d362ec874c953714a42968a9b1a0e270c5734a9b8a52334c2678ada93db27b42c5858f1ef127b607e89e713da2a6cb0689dd2c1a39bc06f803d087611940ff87a30ef204540c28db2953703f4546843a93db03f44f3843b13da10e4546c6af093929ee296852b1ca64e1c77c49ed88760aec01e846503fa1e8443389ed0dbe581c4f549ed8876119434449eb8a5a14ac73493871e8527a615c81f90f421e7c43387a70d0e156c9c049e781c616144f489e713da27ac6bf49ed81c610ec23283930fe61e9474e963c93cf3d3c071858513d61c6438889ed07c61bd44f38dac93db071c29481b70a5e384c6c849eb81c610ec2328e410072061474e82bb0f463b543b796d893d3038c2c285290a5e27a47668f4f1b6639040c2974f017a032421b8f3093d310ec23283930fe61e9474e8db293cf1b7c4f2c64119a9270e2678cc8936b4ed401f8aaa8ea7270c66d443b8e221c6421d87530de910ee21d89e5136a2a724f2c5290a56054c4f285030a122d6a4f2c52b0a52054c5ab850f16a51d4e21d85290a5627943a989e713d2054c288860f1a1127a62958b3c93cf140c284850b16b6183c5ac475393ca14a429587530a161444665475393ca1d4c21d852913ce105459f49e78a5214ac2978b470a062d123a9c9eb13ce51d44f4848b0ea527a66f98f31091227a24f5c47108de3cc44f4c3e31d99279e7a48f19090e0f8c75949e5887626d454e861b15f610ec4da8a9d0c3614ac7af85071771) (q (ReplayFast.packedGroup 6 0x174cafa443b8c5210ea614d3f507b5309e7ab803920f1308e98c82ab23d9301698884952241300eb2895d507e92fde83a908f0f26419a54ec2bb21d523c615d929c89ef17a41ed41bd89ee06f23bac97509fd044e0708185006e044c3ba8114900b00dc478428b857e0a2a296c0830a591e669e994b7270d15762c385d7070a139433487990aba20144138a9c97d705cc0154bdba18e0aec15491fe97a730d4615841518652f2606b96c101f6252a59ec5130a0a2cf2443c16f00551716443937f0b892f0e0178e14897b12f4a994bc18a8e15140d895dc885b10b49d1480f901e5412069c94b01a52ee639f85d329192ede17b95449387078c4e147358bda07cc4b3443589a2042c1758735066a10d21f3d46d0bc60f9a5cec23f02e653f41364b9386124f4a5c8c05f00b607225c2c0f90cee399a444c03511112da62c0936e96cb0ac47264b6386be25740cf4b5d8b463c025a8c0430cc12d365a68b512256121c87c4b5188de11c48804b4db04644da5a5c6cd06861be25a4d63b05ee4f2a5a3c08d03912d1634b940696630934bbc4b298b1e0aa4b038e1f111d2c8e0e4896f0cc12bb6219861307d9171e1b2951f0c1a276c2e349a58b1607e201fc03f1349260601f8980933f00fc4cf4ae7807e62aa56ec03f26712ae601f93a4955b00fca694aab807e527a54dc03f16c52a3e01f8d6c848700fc1214a25807e2892546c03f1af52a2e01f8e3a826700fc0994a7b807e60aa4f5c03f3151279e01f969e8cdf00fc33749e3807e4d22306c03f0c19277e01f96a28b5300fc2d449db807e54524e3c03f2b3d270e01f93ee81e700fc0794943807e250a4dfc03f288526d601f93a092af00fca334953807e50624a0c03f1281235e01f93ec8bfb00fc2fe4661807e1982451c03f27291c9e01f8726839300fc0e4484f83c6254a3dec03f0cde5bf23bdc0c9117d1d364b386b48e471034a9a471f807e26941de47198016001404c47118e821374c5a46878dbe61142fd43818bc609341228995296d00fe01f83808ccb155c1e44627867252aa2ecd3c927bd14be6918f3c8a5b526c01c8d228a571e749bf8dba8a5305845ae451fb062132e26584d115a912ae64584cf158d10ee300865c872b61a41c1cd251b410a963fa8da0838f11a476041bf857a0a620dbc0210491063e9bd85b882fb003caae4143984630942828c2881c70dbc587403f93ce10ec0e38529036e06fc295852f0e3e00fc24b8143054a05f41f083e30336034c1c1818f01c62a3c4e195f51dea36442728a7a831f0e0c0df871f087600fc24b81b702fa066c1f183e1054a050c6a88d391a7e346c0c78d4487071c7c21d803f092e05f41f183e1054a373c1c18dd481c706fc38f843b007e125c0db817d03360f8c1f082a51aa2038c0a28e771cf635dc73e818f830a34520bec1430e3e10ec01f849701c605f40c783951ab5063e15280e30e3e10ec01f8497028605f429686690a3e11940c78f1f111a1dbc31385d91b9e12ac1ee8db91ace50846ea4627854a19a421d814308ca34fc25589191a51176607181451cf612ac1ee8e271aee508473e452d9d1e228c6f9451f82fa050c38f843b007e125c071884f072a1b7c74781451be50e566f681451d1105f638f843b007e1c4438c86f5036e125c29481bf0a5605f2152c71f087600fc24b80e30286124438c87111bb23a046a48145054a0e5437a8ada872b1c7c21d803f092e12446ec80e31d02050c6a48145036e071c0df83e30336365c0698f19030a03144f742a58e3e10ec01f8497092237640718e81028635240a281b70a5206fc29586d902fb066c547414388761c7c01f8491092e3544071846502fa39dc7778dcb1db60ad401e81431ead05f6152851f0a5a050c1ca817c8a5b00f438f843b007e124423289df1e923d0c2c786df30a607f228fc2a508761c7c01f8491092e06dc0df852f0be20f841f1817d0336365c77c8f19030a0fc459b42a588761c7c01f821f0922125c6ec82a50e990e560c787110e3217c437a80e3072a3a3c72182b10bb252fc6d94395ac9605ec4f1418f8e221c642f886f50a561394667417d8286063c0be438389ca00fc0db83e3038e14a4295852f01ae5ada152c03f07c60f8438f843b092e3544295852f1b9637549d48dce831f00fc1f183e10e3e10ec24b8d5101c611940c78dc11b9637cc6b38dd51b9e0acc2c783f109ca020cc1a9391078d063e0df871f087600fc24b81b703360f8c1f08d51031e0614b258eef1e223454798418f887611946d98d8b0cd2163c15d88d71b9105f60a1871f087600fc24b8f791bda592c0c28dac82871b6421d803f037e1c7c24b81b713d5044e9c788211dc500fe38f80e30876119401f8493022639cc7598ecd0cd20acc4ee8d7e827f255c2898505162d044e21d84651d8104463d28906807f2a2c071843b094258340898111054a276c1c182a5007e583410f843b08ca04fc7378e21057e0e544e387e8827f087c38f843b08ca14b4295858d276a1fbc433813f01ba118c3318684827f10ec23293b50fde219c3f9877b0b1a00fc2648723038e14a428f852b0a5e26d408a813f028606140be81870d0a1a2413786670cca1b7436f818f1c12300c3138ce6854b038cb06843b08ca37046f98dbd0b1a0a94b3c83928223044c071843b0942583454681111b82) (ReplayFast.packedGroup 6 0x4ba2221d08f212a4224a2c8bc117ed052e2c782b31a1611940a5905f210642141cdc3f10a661d3c659414b8b1e19a43428885111e20843d281fd000a37c422184e5094a422c3c9906080ff58040c0849508ca5bd403f858f05660e6c0a587fb25aa19a4342888f0f4a07f401c905a8ff70acc2c783e103f21ebe3d088670f571a14344866925c21b7c971439b80fe0acc2c7960103021254232839b07ba0f840fc87a110ce1a14344866926161b7c98747918dbe309a1cdc2b32c0211941cd86878d0e1d6e2c7906f20e641ac36f89a52c1660d2343c58f007207f4b0787a10f3e19a443387a725ee1a1c97c439b8566580423283e320d2415c976414b80fe0accb008181092a125c10f846502960e6c3ad92f520ae41b23adc2b30b1e1e44447875b0f4a4f9c80447918b1e1a1434496070cc619a48ef92f720d61b8c06492792ea23a548ce475b910a223c3fa87a51b4207f401c906a87370acc2c783e1072a07e43cd937310421d6c1cd917323663dc21cdc53307351d6e1fa84e32baa594412c8f7122e645bc1f9c669094e10fa1cdc79b0f461e849b9883b10ce134c3429607094e198c8fc839b22dd0e56159932d20ae424a0a5c2b30b1e19144d28d570f42156cb3b407fac02060424a8497043e1194b7a814b00fe4c0c99b9179265e0f8484a8395267d052e972915d25ae0f741f0906725be4bac06498691b8619143cd87a30296466203fd6010302125424b807f25f64cac1ee83e1211230143c2825d8a661c6203fd6010302125c10f846500fe4bfc8ba83dd07c2423c98c933b019261a46e186450f361e8c8da814b9a4627ca03fd6010302125410f84a707e61d6c3c8858b0f56457c78680510b4a41d401c98691a3e1e6c3d0825f04ba1fd49b9807f07623024160814a8f570f74840916b007201442d28d1f04b2096c60191ae8f234c1c1ee93248eb70f8c1f092f287e7129cb008181092a087c23285330eb61e441f0907522be00e46d087af0ffe1fec3d2883907e51e46253917b1b421ebc3ff87fb21361e9441c803907e70fcc0fb475b894e1c643ad915f1b421ebc3ff87fb0f4a20e41f989a48eb74044b9d8dc304b2300c80d47198c8a0324c3498a50845078622181e1124914d632283f10ba632d226bc5a50ab90e6e60480ed07350fce17384d686e30fc46834181843e5804b7a875b07c60f740c041e184ee1c620c0c46507e644448898ff50b1661a43d0879f10ce1e9c88a82b30dbe24720a5c8130296031c0c0853506e207821f9c46507e6400c36dcd01010600e40fd879b0f461e7c9b9938f0ede1e9c661809d227a175c9ef98c10bf609dc2868d2887e70e142c782b303f21e6c3d187a10f3e4dcc9c788210ede219c3d387ab0072020c6aa8cc3013a02fc0638d2d226a442c8548de702fe0144604895f05820afc3c880e709ca19a4c1a843f078e1b7436d83f29a5b175c9ef889d04ee34a68848f71214d1eae7fe969720011d6eb0087ab0c521d6a682cd0b0aa23412691c8210ede024438c88e29a431914c348d1ba7922492680c58b0b1e44f261dc6df1ead238e2ad85d5088a138c1ed475b8eb658042489117224219a4159846513ba3fda3adc21f2c0211944718d011876428c88c911700a21694253911b1a360f847fb910f007213942a9c55303f61e6c9c78821277a1d6a2a9c4e50aa2154c3ad937d087d002e9c788213182002c2204d1ba23e162c1f48ff70072347c12c825b180642ca68aca5d04e6322a61dc7ab187534461f88a589a17032401c8f6b1985341e3c98bc18a662f046594d058192020c69d8cc29a031eacb0096f51a01340e1be85470a8a06cc387874504de289a471c7ab2c025bd44718d018c52441267ec6453015339e36f963503f133661f88645196a0e345d248e3ac0210e43d5821f0c52238a664c74f2be9238e23290a3180a446c7fb80510b4a163c159803903f6347c4ee837b0f421e7c12c825b0ab6430c43387a721661a2444e86e3223e2cc487547ab843e580423296f5017a1eac88290a31fee00e44718439180a446c2c797512e9e07ec1bd90b303121e6c86190eb26e60c2460482bd2c05238eb0080bd1fee127401c84650922448488d91170b1e0acc7ab974f03f614343cd87a310421dbc38c8df08efb174cade80e52e7260745e982eb0ef90bfe17f88e28f5702f4b0087ab1992163c15983e903f21e6c3cf87a71042336467390012ea242da673c6451b02249485a4cd988ca07cc04883f51266138c06e844f1be244948948645124933263d580bd043e5bd4b0083e119912cc62f18b3099930acc2c781f90f361e8c9b9876f1992440c7fa90a1222200e4ba8974f01323dc4858818900fa096477090e899930acc2c781f90f461dbc6618fe71fe63ff43d088670f364e3c9b982b30b1e11941f8964d1fd230247b882bf1fd6178c12c8b310d121b8c7f74cc380723ada3d5c0bd2dea44343d583e12006445401c83f1010602643b3876f271e1e8c1e4855103f51eae10f90ab2dea44342d28051017a580489e86451b8642e43d581f304b20fa404883f52ca224cc22795d49957163c15986690ffe1fec3d28827195532e63fd883909a532c634a8138995b175c4f94cab8886329600281fc8327175c0c94c9b84425804022807b2782006c4b9871d09be5742625c05300f530eeb0086298e9e))) (q (ReplayFast.packedGroup 6 0x119416096db0eee1e840fb42c18ede1e8c0fb42a5a0f24c4c9778037030a020c158825fac5207da12ec03701fe0614978916525b60e1404180512c8107861f196010c520f8c005821f2c022ea43a782e30ef9002e110800a82ff1b94371932482971b7c96940e784a60c3c12b40c782fe2e92005d601018e0f74002800b07c21654022821f0296039c1fa825303c1039e07e846509c60f54bd089a902da039c00e86ef0af61724afa41e185762dd20bfc4171759052e0a5817f0576216c3cd882116ea1194bea825301220fd401584e301ba113c6f88181a49a061481a417f8296119457c890104a602441fa802b09c605d422780e727ea575427e946d2ca21c5c2e4888b1991052e03b80530032052c1fa83db04a609a450b8b6704e609dc5cc8baf0e8e10ea0a5c07708ca138c31480e7a48640cc923885b030a1b7c3d1884b0a39031e005821f000a5bd4063960108ca00f442d87a30ede039c0a583e3248605fc819414b90b61e7c3d387a30ede00f40a5925d207605fe04193c28297163c2eb85fb02961b7c81c40e790b61e7c3d387a30ede1de43cd9373057648948a3923924663dc41f19031247622fc13b8924818f002c10f80052c021194b7a80c701ce48e415d885b0f461de43b7877b2061039e1f884650b1e00f415d81fd0f361e849c7886701ce020c1e4855b0d09039e3fa8e652009031e91282bb156240ba005c00500160f741f0924924be40f493180c900ff06142c5974e801700140059249247a497c01e83e3207a498c0419869030a58a2005d23d2dea48c40bf903c800b5bd4b008221043e001403f800b2492031c07390e282ff0fc468240e7892e125492c923124a248f40bf925e818f002c92483e121c6125c92c9263207a097492f400b87c60f7400590d50db63fb2005c465092e125492c923124c640f4928923d24be129cc3484e500161e6a03fc005043e0884b0084652dea16ec033807f01ce031c0c090d7244e125c24a858f1382490c91f84a70cd2139421f882b0f4a5b2c819418187c606047f6814b21c106062c78465092e12540c0924f24ae40ec92e922f0cd213942538039087e590c0fd418182964014817903509ae40e20a5c5d7007261a44f9879b0f461e7c9b9876f0f4e3adc44e8277245a3dc48a640c788ca031c9199225228e43541f1858f00a2169424b8495206248ec91b9235007261a425386691a3e1e6c3d1879f10421dbc3d381e081cf11941ee83e12066435c8a49227248e00e4c348497092a01442d2858f1a3e1e6c4e0923f04b620842538669230e10fc27183f4818f490c1ee923880ff001410f82212dea580403f80c724720f8405f90dd245a453481c925d092e61a41c19252818f031c86a83e11fda348487040c7892e125407385330296031c91a83e1206a1c64927414ba44a0f848178d21245d039e91b83e1206e348492b40c78b1e031c1f0914701ce40c2063c58f018e40ec8a780e780721ec46d040c78a66191438c8925200a0a94439407f800a08842c78d0b00fe40e205fd0dd092a493203fc413000a087c11096f52c0201fc05f80e7092a48a4063924a81cf104c86d90d3018f14cc1f88cb3106e340a05fce1d0922436203fc58f1a160014110807f1c3a3fb203fc58f1a16001411096f5205e05fc81b4005843e580423296f50302125c24a807f0296001405f858f056633f406380e70cd2139412f87ab110a223c41087a5194a111212fc4e50786104c1f88c3909f613e40d7870b0e2e151c32e8bd282ff0fc42098d0681cf104c994839b25c5031e973933522ee4cb42538cab1b4102feb7a80bf25d214d499f40bf882602fc9728cd9266502fe27280bf0c8a162c9ef887310fa4e3c3d298c1000607ea05fc41325d60dc499d4005829601fcb008181092e087c23296f5017e0014975933b0f0a4cfc25384e50886426a002c4950bae001497292e913da419a002c495092e119407382af018e000c0028039212a05fc27298c1100e209c22084a7211d05fe24a9088818f175c2c581fb0f361e8c3cf938f02fe1dbc3d3808313e63adc2fd98c1013a190c06388b081cf26943cd817f0072039a0bfc465212a423c84484a709ca002a073c58b0bae26943cf87a70bf61e8c3b7879b271e4dcc6ab80830a5a630404e82770a1a3dc48bc40bf829601fcb008181092a125c10f822108ca5bd42c782b30aa20fcc01c8083017e07f43d1876f013202f407385d713e618f421b837d19362882073c08300720acc2c781fd0f461dbc04e879b271e35543d0886726e60e141ca817f0aa645bc79f80511ee230244ee837b0d12257c12f82c30582199c36e80e710c9154e1598e6087e70acc2c781f90f3620842a98395211a421c27283f28aa71e7c3d3879b0b1e0e142eb85fb0dbe403484285a51c0d154615985510b1e419467390608aa30acc2c780390f5e07f20a5c07f2c02060424a8497043e1194b7a83e302961544159855325b2415c82e45538566163c05f907920ee41ec253866909ca1a143fc843e817f0acc2c78039010607f43cd87a30f424dcc9c7876f10ce3554661809d017e031c2a9930b1e2645840bf8f7118122774344825f05860b0433386dd2851154e15990568aa31194602931f2632420496f84e5094e110e01c855282970f0c0a584431a160324682855119860fc43b392e5126e) (q (ReplayFast.packedGroup 6 0x1cbc37394f12b4d2cf60548b5e8ae715cc59e8b430a0e333a6e0c35f033e0684021896e9b7b05d427d411388e6044a6ddc1b9012624f26dcc45f071d0b861b4893d0056072407a82e09b6f144c59c4bc997522f226b0c12b02112b8e396947895c3277c6b04adf95be2b842828ae28e3326fc38c4db393d662bc2bd4d7f826a35fa5abc367039126b62818b56806300c44d64dada8b60ee400784db26e10c6e0e4831b0e4d2f765ee8ebc9b3762bc10c4d9792965b5a6c8c2b1056644826c7c1d5141136367b794f906862db253dc3df0a8652a453d4bc18d360b72558cbc11561362e96694c321ed361e04697029b0b02441f54aef95de314a0f2c1e52d4d35de6bb82229b0302341244d7f88961302601c3250da2300a6bdc47f226d35de2d689e29adb178c7b789670de61ad26b3c2630445358605489469a1b53640154b559a1a144c2828b549abb1c7438786b48f5320b43d480f28dab1b4436a897699b359a44a048d786ce1c9c46b8cd8817f02fc6add253028e3eda6abc6d1064935464b386b09a931ce4ada4d47a1ae48fc81992330226490a597c513165d351655c861c9a875e7cb724d3fa9121acc34b821895df2bbc0828b588daf1b5cb934d3b8c2a181434d45758aea159c30e48bf803222fa69cc66f28bd07161e99392836b06d40e280d08cbf1c2c32f495992b24eba5a2c743168934d64ab89e29a5f58e40d997830ad2278a3c2c0190f0934b6a3796669a5700fc1dd46338e864ff417a86330c1934a639b860c9a47011c9ba4d2180de5174b0e4d0792ce1c9a4c5d3dd1315340e2448b4c99fb2d34246947099cf20ec2efc5df19b31b442bd4785801e1e1234ecd870d3a15ea655c1d91e8d32962848ca093ef07644fb4c9b8cf203cc224813c98731d14c514c278cde1282602d4d9064a300e36a857a94cf299c20a8a7097ef030c0394bc1a88a3dec0a48f84974b25d4bdb4b7d8e6e4f5a23bc477091a4222594c0f328bd2af67f8900308ea3fe2558d4451ef92a7654e84890916488a54ed21f091a497a4fdc48721b927d6246848b259111fe241848508fe4b324f6c98107791a7ebc08c5e8d371a7c34d857a938325d44d4c17509fd17a62f4872692bf12dc33c49378e825282492cc0f04d524762f1857a9203258c0798678917f008409e45518076191c2a848b18556408244ecae701f5223e12c80a306d6178c1318628910b03ec4604873938e065c0ca8718895712ac64748658de21bcc393483b8d4e1ab439344bd98be0b9c563406180c212f2415c08901751d7e1dd96e509721d7c0e448139266252c04947ffa0864a1c93b90eb02264a0a3fdc9670d651fe62dc893e8f675bacb7447af8f5e410a3d8d6ef2bcd1ebe06480c31f7d1eae24392a68f2b08042aa81c9127a278a3c9c7370ded1e1600d8972833b06cc0ce477d80b262c4a6d41e183c21dee10f95688dbb164c2f186dc8eb70be4bad473581965bca38cc13d03911bbe90a82bb219d1b76333861c8db70c84344c7150d0f1c2c359466786d6098c2d685fa8cbb0a542bd4643953a4a32314c61d0bf7259c4a045518b4215422a9d4312eb515462c18f888a6b109c1dc451daf662542271c9570431135e076802a888b014cb9a4443888611144fa810d13dd1116083810b1401110e4fd8a39020a281a1f9c1e302d6066a005c93f0de900160f095bd0ba60034005821f000a0fcc1588c1c87e7021444583d505d64b721ead6fb16f90786b0096f5008a01ec02a875900a6006c9e085cb0ba60784006800b05c6087c00283d5086e0df464d8b6c87ab007417180fd0b2a0fcc1f483650e8602141ea85fd088325d427b43d58e9a15c41ea8463093910ee209862887e702141378b6c873715c414c4395957a5782063c0c7142d0dc60a587a285e324d426342c382ea13f20dfc26b16d905c60da81c501ad04561f4809104a503fe4ba84f881c301545d4807a81bf0ac4af0400d83c2002c171821f000a03f4b008595008a094c12b97d5001a0fd439a809112ca038406f84912baa594407f897b0e2e19e44a240ff82e21ecc9fa81c112910386184958481bf00340f0825307ea5804bea85ed000a03f424e844d12ed00360f0825704a6002c10f80052c021194b7a804501c212445c982b1001a0dc40a480df212a2ca481140df807a07dc3d187792c8a037c81490272d2a407a006c00d01fe061408a814b806e1de43b796da81ff4c0c59491e2801b00dc1c28083029607dc3d187a10ef21dbc3e68cc32db602f400680df01fe480495682f0801b0fcc006414b810600dc0c2809d0ede04563d195e081c3580423282b101c20e5416190872112052c84240e1ac020ac4232811505860e6c070879b2bc1038627280e126e620846f88f071b92404483390290cc6302418481be87370e1c84a909320c24034334803d0b4a1e5208ac0e1070e58042328045006e07dc3d187790ede04540c2839b0106330cb2080bd07e7012c03d439b8d0e4c0a1cac03d03ee1e7c3d387a30ede1de43cd93732db6061497b916d25c24cb475b8f710b16175c6954371a11e41b4845814b21190c3e26d82c085871d6c83a42c181e204f2152c43707d109762b4824a83c30784005821f000a5bd412e82b1156509761f083e32c0211940a482a509220ac412e908120ee00f4730425d87c20f8c12e80372c02) (ReplayFast.packedGroup 6 0x136c613957094173f2c06190529407282c6428a0288673be421949fb953a43444fd90e29ef355a41fa4dbb838236ea4fec6cd06a5073e0e789fc93df07740e989ee9eeb393490c4f239e46626a6a9c58b1aa607fa7b5c66f08b53d7e8dc82ab24453bb608c87da8a3f147c7764f598b2a582268dc58b1a3607ea6f4cde914d13d0e00d8f429ea70a744c84f4f8e5622f27a4c1b30a910b7ec5882de9e8f388414d4f3d9e7a46f2781d3831e053d16aaa9894994f1c9c2d4863a8b67510465342df8ea20ee4b5785b305bd3d0e00c8179172135b60f98d6c9e7f0ae490644bb89762c8a4e5c69313953cf6155924893971a444e54f35815a5e0a781d21105724962443ce2105390c7e18f8321047e221a4d6c1530a1e26b277ccf3519260cec5954d7b8d2e3c0a602d5d51df12b7e6028ade88ff35ec23f4c05899e3012781c9451e0518762b8861c9e6b0cdcbe54f319926323c2828c8c9e5f2cfc665898d19a533b6c2181051ced2f96c0e83351ced29feafc9881186d01960328c88829706140a54a6d85722f9220bc41714da29fc20c8cec94db105420d8a6c9e5704ac6384f27b12a1fe6b3487f89e43512c0154f1da59a0aac8eb478d899e1e32781cf0312813c6eacd94d099e72c646268c25131a3152678c2b9054e47623a4cc1f182631246228b150e921b0c2898e16980b33cc2828cf085c31a5c170416f82de301278cc97509f933be39087130d612a0614e97b313cd105e5408d0f082e33ba78bc02b1c4303c47104f138b6a2194c3c4d03939618ae31585b899fb15b44454b4d99fa2d342458d029e23186c1294f0d986e30449f58b109e0f59ac74e4f03842e14fa749c5851d253b761298edd04ad0f561ea8c1c9dfb30cc55984cf185d2d5e07a80f116ae0a62384c6210e113be6b5a8356887f208421f4ef58e6e1aca779c61b04a6095c1a396508bd3265419f96508bcb17942f44eef88aa3bc2776d51115a530f660e8c93158e218c595476d89161db251bcc3d317628dc20a8a3e9dd702144324ee3a6f658bc31a83609dc3532c76ec23506ad3b6e30d83569db32504432835e9daf03bc1434ed388161024ad181b30382523a766c3690d2e2ae26d9d4b31b653a8e0208ea29d8f1cdc3fd4ebd80ea37226e5cdcb17313ade65f8bef04ea3222759d28720f6060c88d4eafa116060c8964d8b9b164ad423892be853f5a3414f43e78ad215841f34ead8e2e12441ce84fd0cf225541fa4eab8e4e222c9f44ea98a22143c5a14ea3807200f47f8408d82d6023274bc0592dbd3a5638a870b0d61398638e8e609d1f252cb304e8d881e3a2638e87170cf22552740c46f265503fe22680fe9cfb165c1d14e7b8b0a5d3a73bcf93167d39ce3a084df273939be348897c934326844be4e698e6e3542730c7170cf139664be87170a7d37560f980f92c0608ec015461d8ac618726dcce4d256d34be4a2826e993f10a41b047bb88ca36e23dac7bb0f6a58b25aac53116a9278626789e0806311e401849d186762742487c72d121d24a60ec8928802f255c00b419986be06624fac48513e9192e1308d2e8a3b192c28e497babd625ea4bcc56112f122d62b888b49293255c4a448ad92ae22b25cec6751ba92d2e0588b9c8e7b1cf45a549cb993e272a482c1351209327e64f801c92af5e3400e48918402255a01ac0351121395e0eb93c69bb71c746ed41178066045a729c00d2e1114e619885388fab0ccc3ea4e4f8882243215bc2b70572438a05dc0bb0391392e015865d82de19726bdc47b1af511fe725847f1e05392e96492cb091643ea6bdc4811af50f9e2b883e69b233644af14e49a51a499c24690ea91331cbc44c4bc18e922f0249ec2dd2f3224f25e0d5f919250b665e081f105b1391e82292991e024a12721cac7020a2caa720c2531c76092a681c4731a064b1a71dc2530612095a71bcec1243138d601c8f4492cb5e644b249898cd22622719cec1243938c611d83248f63174c30887b0981b0ba41758c0c9c5b581417282eb157d38a66358ad705d2323a713d68f0bf5388e1a3824a8cbb0d7c32e83229c4303d40e44e1f9d6e546c9ef4e15991e5b3c70a4e1b85f20d5a70bc1d11a25385666985731a25371e6698ad7191e2cfc6e38c329c270a5caf682989c23334c65e8c8f18fa609c61986c30cfe10f2689c72f1a25381e6698b3f191e54347034e09a5323f043aa927291272584046443d8e5e10f44494e07967e53ec63e4e018ba6379a32ec23d0cba0c82576caed1f850a561af823b06420a544994dfd926a130a6fbc079126624d407984c69bcf1ce42b68658811b02341254cfda8e233f4a3f8b4c993f327c6f344339622307419c8c36801b10cc0064aeda53e352c93a442da7d2094a006c0d5085a379c6fb800d15d937de3468de6885b1cfc6f38613085937ce2e98f950f621ce430485ff0ff537c6525921c9bdb033c06681c89b9f2e646e78cce8d3b1a743934a8395062a7a45cc33311712a0e54a8aa32e4a2a0a6f3c4331bb1378ec0382969bbb2a5c5c1970b1759376604298729bab0c3414c4c29985215ea6e9c30d13cd270e1ad89c306a937465d397c71759373e57c833516e9372e5d8833915f1372654b97911759371e3978a728f871f0c1ad452f807214ba22fd5d508be1b5a4abc55512ad333e5cc971b17590fce1f983548dcf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb8c4408235041e084409084331c0e012478684130be218641ef89c11b2d185e0f9821104c617ea278ca270f7608d41b5824d03e6089c108826304c2185c53f861912fa1b9c27884db2a8638fcad18eec89e325f453f89a11e2e3bb43d7840d146a29845278a4d14ca297c1e184f09e2f38fc24c84492fb91b9e53f836b0be22d5c58c883b0d7a19d433989750dcd3bb6afa98b12035185e2f181f30c2e17ea71fc43707be1bfa70ac22705ee58ea373c2a71f8630dc51c8b4d024205ec70a81430a1e1b9a70ace3f2e9e50e40618e3e984b28fc612827918a5384608d8eec9b5f5a0cb2f8d691321343e100855503e6098410782371e2d277e13c8c6c9143550c9d7963a8d3f390c34f47bb849e228406a96eb0f76186c4ef936b064e104c26485f105c60d5c61e83df296d277e30d89df049e0c9c45080d508261eec26485f105c604841a28e112e363c746444c07980e343a690cf2921920ffc860804f1a41277e12788a101aa5c34b7581b50f763854024861b2046277c1938413099217c41718357187a1b5c6d782269c2b093c19388a101aa104c3dd84c90be20b8c249861b2046409c1ab95d5187b385461e8c8e9c2b15cca4084eb18651a7e647869f158d36be5c284a0914322848288e15044e2d5c51394a32bea62c465b92b1170a36bc23b8f911f86352cac8810b2209385670a8a26a0a3093c19388a10f7617c40908351068a2d5c51384c905c6528cafa8e112e363c766498c1d19562b1a1bbcfc323a23c746df83769f97518c9d5856b0ee92fae60f971b188902ee5c882d3017526d6a5198b1115a61ec13448a1944e528c30c824f11420d144da84a127a610dcafa92b1196d26d6127834506d6007408d8971032a065c5ac826d0392083c106871d0e2e25146f18c9a9143093c30d801d0f760d5c0f78beb0092089c81a820f041a136c3568267114204f44da4beb849e0d5ca5184650926575421b95f50ae63f2a4dac619003a089c1078211206a25f42ef871d29b22fac4da503f85ee08626cbc57321de13ac7214c97945a27fc4f08a2a910b09a40dd81c111091eee3dd8c971b2e40cc5134d97992e1eec2b6838904d9325e1278d970f76065c0ca8c97144e06d4b86822705ee33dcb1d856b315e518c0ad8eb69b7308042aa4cf7844e0bdc4f14c97844e093c3dd81971b2e0d14a5198470ada09b40e082f72aee62c4afa843700ea147c6dc4a7194ea29bc64b8c9919f609e45384c97ae562b4a537ca6f192e09e467b47bb849e186c1ab8d97024201248118e950ada089c17b90352c76289cb75970d064a01d43dd8eb6a06b0844107897d29b21f6a797d71b19113856a5184369b2f128c8118e150232046c80f8d97144d385617b824f044e0c9c30d85f105c62a1c0be83571e5e5bac06a8413206a08642b58cff26be0f7ca5b83250ae61af4a398e14a06b15b4a6b4f2f944e0bdc2b6826d03763a5419293dd093113ae54394ab19a63cbc59f8ccb15ae385427591b093bf277c4cd5033add64daa813c1190236365a5adce9506492d6613588ad04d21c7438b88c101da5fa2504c153135a2d6c504827916b1408e0f88226a03f15b4460826c9b73308c6dc4c81abe63204c088b4299030cec1978c80996f28d460e82791869105666a8cd3082a32da80dd2891f7e352c9384d099f865d42650c5131512278459d4a798a2614346848ca104f229e2808caf1094131262198573189140363718f569fbf3f7c393498f8166263a804c05b081d3f2e76092b899e33b046788fca854f0a9c5258fca99e33b046784ff38e1a47527f8cac109853fa651a841b18652b9657297f89ad300446b44fdf912218ea7e7cb2b192622e463a4fcd812624d26d7d2bb261a11d49914d939b2611d46d74b57991232fc13c8a5a96332d5c58c4fcba3920aac9374a399472307c13c8c468faf55dc9af86750fad2f666128bd904ea314a596cec124cd0c660e48319110d281e5a78b2d04f2281a7e4c1891cf53f0e2c8858f0b0a4b4267fcc93193b2fe413a8cd494eb327467f827914e93f06525926e9d4b13741dd4cbb99822ce42868cba9d0319bca314c499d8249aa1bbd8871891056e0ad8376990730dc28a8b1098934b1423892d08f571eac9364c439fbe3f242388fce962b31242828c4294db311458a85130c3631220adc15b1906121c5364c8382b63a0496545038a06143c6284b5796ae11ec23e926e96af4a74243926888d31c345ab4377aaae0ddc9668469265d2c6694b92a3090249aa574cae90a22143c30d8b1c95d32c6428a861b18a91b9e2848c83189a2ba433f86e6994b05b427d4c83865a14246414b5b994a32a25a9cb5b0a122d4a5abc7150e3a1a72562ca4b2595100e1f2840316bd1e265628788854f0a9c15c8b2794964762198cb5b06622c9a24fc49f15e34f744c84ae585725fea562c2b9054e480a560c7150e3a1c8434e4abd96ae0a6a536c4712581190e5368642951b2b045728af1158a3a94574431786ae4f8c2b941b78bd60c5c0db8a8c8a0325d42804477957a11dc82890589f273ef4061903e8def24fc37b47af8f5e3dfe06480cb1efd2d1e0448b46934b17e49e489a49f1303b44f34f85a78a40da7becb2d192e143464e4f7b940e29bc2868a749df325b49f24aad896a2ab2716c0c31f9912f6b028e2d09793216bc98a96953b) (ReplayFast.packedGroup 6 0x1af425c84b309b61e24b7297bf0ad601940bd81e3289e4d444cc8327049a2e7407e874930862f4cc0e81550f021f84ad387e7180d1d263a48fc32e9e208e45890808e932f645f5882311ce5c6c287951d159d019641d86bd05f21ab42648121150e1d249f180648e930bdc17c82e31c360a645e0899117a639243a447898d7a13242f8979f06c2048454383cf00cb2d3403289e289735b040b880e10992019c2f8937b2c5e13847718bd72f3e15ac1e781cb0f12586c9ee84b91216278a3c4c5f109423b943c4832713c7371c2b98ae319fd1e2625c85730f1112e660e84330ae62d3a18dc3a5054e0e3c17c940d0d5a086c44580bd0c36104c06780cd284610a425984b909b65b94bdf856b063605ec4ae8ded040659ec4da8ec086371324171812106262d34127831b00ca2fac010823b1ea526d6101974f1b25208e83d88a92351166e6198c0b17a65c2c55943a5854e0e3c10d80590c360b8c03d8043074a0be417b859b09ba136c4118a2d145228844ff89a11ac22912411c31729b655a411a824d2bf657d45e08e491659166e4568a268963341488a43a5854e01641c7807b0086086c17182f905ee0e9425984dd09b62d3421b956914510e961d28067115a4dec21284b0871f0e3c15384bbb0a23a5c1f243d7846e22621c7c2a7043628ac4458079097603841c783d71de25c842518ed7289e208c59e43d79dc64decb1783cf0ad626d21c7ca2b054e086c44584bb0c36016403c82f92d8203843038619106e50343588cef13c60e3c77889f52dca15acbdf8ef107ca0f5c010859a87af24cc1eb846093eb0eccaac94e90af6115c0e2459b9dde2d7a1c7d6c1017a3b8c5eb937b2c5e0f3c0f1856b0b36116c1c7851f00ca391c1268ec11975278e09096132d72078c0138bd7144a1c347f844bb854e01e402c80cf019a10c421496e52f7e4dec2b582f905ee33bc7a389e3094612ec24c49e3854e2a2c4cc89e308fe3ada4f1cbdb13c644b499b92c913ea539a65dd0531a12464a0e2c02b131e0712515c2a70c36086c17c940d0d621d045138317049a32ea258c9ff148a28b42588a2a86270d5c1b383128637093cb48831b2d052bb65768b1a8cd719ac1558d21ac4e07e25ebd69d1a552c3e13a8bd6960b096c68f4aed960a09d45874a77806601b2517c3172c750c4e0e483130e4d26d624c8c4908c5268653b8a2e862f528c18b48adafba02d405c83ba89e322b4a6c8898862f26d4c58855f2e7d0a9e15386af062e573418b97a70c360c5c15384f1049a181c00e8593043a172c70d83670bbe254c4d0863b084a631a4d0c7411e9209a2278c317054e186c3039431003a164c2e58aed0f562d5c65b89a109325d2c278878914ca28142868a5e8a9f013c45598bf075f153c1d7875c988743dc15d92be862f0be415386af062d13aeb288ed2893729b444243179a420934153821d0c36164c17184eb036a0354b8696eb10ae104c35586a505ee172c55c961119fe10a431d8953062e0d140f1871f098a126c505c0a3136e09d44ce449badd603549b583df036a25f43ba90270cde056c24d43178d7a0c9c2f88e1b150e0c5c2ef9473136513ae690824d054e087430d85930d56172c3038a27003a0daca518269136a32dcafa8437037606cc0e080b1016a36cc27589470a3e282c62144eb85ee0c9c2f882e31c36300c9ee8e4f1bae15cc61e84eb09553486153861b0b26348406a96eb07be576c1af85cb08661dd42b98a4b24d53486153861b049e087465d8a269a2704245634cbb846a55a453f84372bea3f049428b2d0902499a64ec18703123fda641c35f2ca202447254c49b02a128a621d1631faa3cb495b4c01acbe2b9c1338de2910730dc6198b1111063042505ca4b14150a9e17c82a694db22b4228889888bf446c22f844293c72ba45364899918209a2278ca4b1f250cc6198832f1801127eb7589e288bf41ec0618fd6854f127cbd382a7144d0dde26f86e6854f1864153824d093e26d430d9023044e083c106821112fa310c2648cb70e82137c26e8377268a012462494c906ae13c422f8b3915a6322453a8cbb1131312612683df0a8626641ab94d911823c821bbc61905c604841a294c9032a55dc1ef8fcb0eea126c7e18d9d03f6292c3ce937f06ed310e811849f0c32181c3734b4fb04a344c64e4b079f3a030c7fe42a7854e089a576c43314fe079cabf4ac584ea2fca501ca21160e280a3d5c46502423d52373c7411aa10a9e153849f2f4e289a153c24f093e08343a082010aaa186c81182110dce1374aa184df046a098c5738a7f15da2b1444081a116ae3a043d58c431a9649941538e4c958b04844c88c8318591b9e3a086e68f77264465b46e79cde1ac234fc279169d13c65a6867725623ca40658d20893f1eec0f9824d09e21b9c562861b01aa104c171849f1892132417b84332c2233fcbed8c8f1656144c34f4c498f7613c430d86e703e60934562846501aa5bac1ef8c491d2a13fa562d6eb204e5ba224fc0d5082608bc2f882e3110208d45e08e07093e1324b8d8fce893f11941268235044e08341178f0d093e55dc67846e78c361eec11384f12e1a5bac12682f70dce385475b961119fe19fc56284e11d3636bc2638b8513220c8433680ef0da21182562ce1500ea147c56246e78c361eec11384f101aa104c126822f03e6)) (q (ReplayFast.packedGroup 6 0x309224dcb8514d90e9e01280e100ca0e7c2cb801d0c0e259c1f0824d0936087410883a712fa1244228901e8f0b00740f78916874f09344428211122e25f40d988e10cf1049619383a704b212e409283450f0a4ac49e98ca514e21ebe1d2848b08e2445a3c2cc371472143c612412586ae52dc12c84b91412281c53c8a7480cb038401285970c360f84092874107c6151435784df0746093c0d080650f5e1e142218fef21e243a44a7c5851a150496012861b07c203842cb85f107c606844b48465049e01940928491129e57d42068a26929f190c3ff4125893a0494afa840d129d04963218125162125a61d1824f00ca1ebc3c295f5081a0e9a4a7ca2105ee2bc24a3c2f7044e098cac748b1967e2cec2678a888e2722c4aad8712922f186c1268211041e25f44cc8357206a53641338f209217263c4aa93928f0b190c0928a008e2728145a08419166d19b64a7802a8b3700f401c8ff68aab327409244bb874a4c2c23c911a89734bc48d4931f1d0a446a1d2d121262211cc98f42a7a25a4cdc23c932681c30094070821d008e165c153824d16b2289a153c0250b2e007407086072c12260c30d83e1043a011c1f18e1d01fa0b8c153811926ae5acc9a886a505ee25dc77883a5052e19d4c0c8a26874b19e438b897b272610ec25d42a7803a17c408e8ee502fa00843528977318e24142e58679116e585c2ef8409178210ec572888281c3009402380e1054e03b408e8d4d068a166cbf99576854f0384126861b004a0f8c1f0804701fa0b8c4c182a7092e12e408c8195032e5acc2aa83a5044d155600e93c119de250a1d2c01d04020e3c2aa83a5172257d40158093038202c426084ba8973093430d811d06ae03ac5ad44779fa64b646a5930c874f28a451089a113fe32ac51640e1804a011c2cb83e30eca0384a9884970c360f8477293572d663b9407680fd05c60e9c11393c12b06111402c95f5098212ec2b68972874f0b8c1c782cf1cce0e9426082970cea57d4c0c84ba854f4f3c01240e18c3600941f183e10b2e260c02380fd05c60e9c11383a3092e557c9e095830f1203849a896b3088a016426082a72bea12ea1d3c24f008e03f41719609092e0e3c1d28ba3074e04649ab96b3098257d425d8433841e1f6a1d3c24f05c604746bf98c70402155407e81ef2bea228c13084ba874b15b4204438fb162103445043138fb60862153c9731cc22522088d313263211c49844025854e08840124065978208d4501402585f212e4088802526c2186c1898357004a093415384b902220e3c10d806505ee0e9c9ee84a119fe584475b90ff074a11dc33f8c431e0e4b7a1d3ca0b2d821c4a012c2a7097204441d3944f071e01945d4807700f202a4505894b105a046475b815b0d5a1a9cc318024874f12e408883132d82093415380790436019430d8357023a3b9419294d9004e3962189c35f054e12e403c8111071e086c0328313289e2574054894b2bf65a0c07683210e2a1c5c36883a686270a9c25c8111071e186c17b821b05c610cc189961113224f7432183a520223ada189c07901fa04740908ee5004211944828e732d0619b46788573186a2acc6198efd2fbe2c42088c2f905ee0c4c3c28345054e12e4067807700f204440fa95771331044615384b90626033c03b807900ca242c08889990146245c13a89688223432486083ff2c3a0444438490b86261e140ca824d02f60a9c25c80cd019e01dc03c80bd071e3f0c1ef80931416204c4a3882d114626d475b49018d2a5e2a3c2c313054e12e40678b6286270c4c3c2861b06ae0d9c12682a7097201e450589611bda0f7c6dd47858c360c4c1ab8367049a0a9c25c8079019e033410d80650f0a07d41858e2107be204a3c2ca0b12c21c4e1928d571cb10c4e30d82a709720e3c03c80cf019a0c4c17b824f06be58444c8871300425a447104713926608ec14b4313823a03a433097e500421c8438983132d2112e617c84b88dcf28d431bcbf51869166eac18549832e06544df44b9871e289a1d3c5b912f90e3e17c82a704360e3c126885704d2014cac181b30376066c1d382a704360e3c126885704d2014cac180b1037609ac31b8717064e55a44ab861b0be20b8c1ab832505ee15b49ee878909920a6c2b18e4f1bae15243a784b916ad1526afa8c3c874f0be4153821b071e0934135870f04d206cc42b9569086e15240dd80532b06066c1ef87170c360d5c19284df09ba1e645a68b56871f0a9c10d95690c36093c11b82350dce166ca65838f0e1e570417b856d0f120a5c65b8ae5132257d402183a6871f1e14ac1838e8f771c5cb5a8b5e8b3708bc10d956900ce0b8c3dd888b2d8202b47ad949d0e2e381c47382f70ada13242cd89011322404470984e092033b5c48646e7854e093c11a8237043655a44ab89790c32259c48084370f121b9c26f96b903421eea480c36b00f2222c03b80cf019a24cc38b890112891eee17b82f92abe1e2414b87ba8d3f29bc53a8f7b1efa143434f48b194ca324c13c8cd48f13004cbb24749a9ce49aa25dca2d11ce325a25cc3a51496362a215c36719cd0e9623b909f16ba43fa1c7d5fb04dd0c6e4c7840e82ab01445824065854e12ec1d282a7071e0164032842b1d490196153838f05ee0be4a06821b074a222c03c80bd00b2132430d80670be20b8c18d81711076) (q (ReplayFast.packedGroup 6 0xd6c37986f113922c12049c0d9001a1ff40568957044e0f8c108820f27b25b5cb75804907be0d6c1a98615111e005c0498d0c8ffb03640068af0893f127c113401f8ffa007c5cf47fd8e66395a26cc4d917d10366ade80d888bf262c16040d98862036411382572dd65ba4b86849b041e08443fe8e950f26372cad980bd00ea372422f47fd88260b8c2648dce899b2f142868bcc89370034a56445f824a3822109c64104fd0366b86822701b20b3c5ce821308be02b4c4a89c288bf036411382cf173a5bac22f81eb0e8234d222fc22701b20b3c5c28b9d04263854b86800d010a0f5441d84c1093a2b5400684cd177a042c22f4213844e094c8198e3b06ae084caf88737128e276a06cd70d2dd6036424d80ad2dae270c1a987c30622625224dc0d91c2a003405e849b07a9036606c90330ffa2bde1298227047208d41ab972f0c2d1ff600680bd1c2a584424dcf29219234dc86040d9a066094c19393452dd6089c20982e3017a310c57b87fd280208e411a83570db2185c2be842907ba52a4c5898951d2a132427084a501b22fac05e934501b2003424d8bd717b21904b1b91e50cd64c125ecd86b18a52f5e5eb92050cd64d025ebcbd90916442c6a58f9e8937126c5eb8b592c42526a57bc227001a2bda3fece152066310c129970d2dd6003421883dd0ffa0d5c188883b00ea31123fed4a928de6254b3393e90d8e138401087fc98871664129822703e20bdc6218211047208d413185fb06ad310e129800d15ee58ec2cc82532e1a07c40068431188608f4188896710761314622c51f17b65842621cbfd06ad2bde2148ba295e72bcc57b4c07980e32a2594c4b716512b5600693f08edb0ab43b647f98dea51bc3fc4abf983e0faa098cc6915aa04c455f4c3d801a5844bed97d31656390c56388e72f29082e2d1820a96ef2ddc67d4c1fa7ae13dc37a4477861211da233c46708fa4c424c0c58b297a61a21dfc981077d10b6054842c97fb186c77983ea97370eec1dc800f31052e567978cbc961f307c5878c4696ef2ff464c4b3d972a4f2a580cd7704592bce5798b0095f72cf45cd8afb066a2dda5ded701177930964e69209055244f2600c61516e12fd60f8806300552f667f2875525d52f5e7f092e70eaa4cf234fc35f0d3d2ed631d8ed89767325474549fd8dea27f437e4b7186be2d8e49f884089eb1e14263412f96ce09d45d740f7804a094a047c0f7011e13d40974127abaa049a5aec58f11552d6e98382ab23cd2d665ac90908da75754a2882490da613e25acd33d0a5a4c021cdce3b073639023b6c5870ed92cbe1ad8acb86a61b34c4a4a5587c6094a512d2a321de24548e649f795fa289247ac8f513ed075647a8acb03aa29520e7c1cd039d2b2e47a89f7159515063968540956b2cbcbec444b8042112c6fe498baaea262a493cc45156a31044938c1e8b070834ab443938b060e4a5a9c08516da0dac3934b4f8a261d224fbc1dd13ed2bd60ca811c91732dfc5bd8af511722dc259ecb9b2e362eea58aca4b21a12c1655c8fde95ff1484292852719c52bc61f1802495bb0f8c567c61300492b06448821882d34d440b4465d8042197412548f18246584c47840658c260192415c26110552a368e682a124252a2e94b928f208a49ec08990ec8cdb0a4433645c38b0a60342e14a299b760392281ca290a0631542848c4c94f3292c90f49e98dc227a253ad59d056d11fe264847e94e316140fc4a6f92ae34ba515c70b145505be013816e8c9706ec325497992ae25e2132c5e704c9135e0fa84d6923b07cc48e49b7803a00344db493b803a003449d47a98382326a3afc0590ebd0c8e01387a8852b0a54191466783e2199a409c0791025171e3a185c6930b148c4c24a6d80422b72533c5ab1b5929261268d8c948b104c664479583e21e522aec4710ab927a62c389e894571c5c6e949ad9f4e26b45a94a29962a3112512cbcd178a143457f4753a8361d4c533473da9f21cf47b74a19856e4d7c46d4a09976a286450d84191765281e0dc81c11f99280ebcb979a93ff24b40c481871fd911e67fe909508f242124fac26f124a06eca3049ef9c5a41523a9c41b0ea5097e01c825e93c725bc0cf416982d225ca4dac50718a126865bf8af50a262dea4b9c11b023200aa4b4c5e1134d15562aa8eb2925b433c90981852055245e57f8335173d23c607484c691c34d3c9114885810a24945b641bf810a06fa377c1d913dd03d614d829901ea515225cc73b214909961329782856f12e415b86ee8f0b1c3456047138e260acca8c47139e7e546234fc5df064512e615882af056643d224dd0612122352c7c344779c420a5a092c92d0249117e8978f9b1a96441a1d3d0ef05764a8a1d2d0ef090a4a8a0b4c1690125049647890ec80cb019451340e1a726102c31a83be80cb049401280e100ca093430d83e30e820f842cb94a3062e1d3ca64854507464dc41ab86af09ba004ca5b845d074a32dc3898b56874b117c23b869f08e20e92092c125144d050e7f48c34824b009407080650c3617c412683e1294610dcafa8125073e096425c8597074e126c24e84c90d5a136c0a183450f0a13c20a1c39f29460dac1938357194a050c44c8269036655f20a1c2e32bea050c1418201059e30040e58f312e362a3466995ff0fc21f1cbfb8c7304f229220a1c1432e36) (ReplayFast.packedGroup 6 0x55471a9012852b02f414a80cf019a0c8c0aa8e252026462c451974f15c224cc0bd846510290556ba8902d200a40bc02085a502a90a5614a83232ea218a2191c58f0b22488a14ad18b215a5d048c1420381f6088410f80cf019a01dc03c80bd03e60a54250851d1b0a0b84015852d040607cc29689071d821e8c5e8876f0645080e101847707fd0c8e07983232ca6330c73c452d914620b41018bb31d81147614a81f31f0203ecb7a8221043e174406780cd082601dc03c8067017a14b46c2851c8c5340b481e97411fd9147601588a30a3914b66ba8e872ca614b473c451d805656f40068e2101e60bc45e8892713425842250c29503e6088403c82572e8e25845ba83f7856e236caed8ee4852b088414a836906ce080c7458e83144629d4c1e42958442087c2e585d101f600347c085e3123a07cc06784132b7a01dc03c806705fe093430d89e307ee222c44982952d06128433b89db0d5232c424c815b0fd60adc49344a1801a236c58f8bc1125a2bb21fbc5d10b96247434881f32dea033c0668f81043e01dc03c82211aba147411b8df712c6268427042ff810a18a20b8c00d141904be0069843303a0ba4632800d181a610a07dc0670442087c7c080fb07ee05c45d480e50ba2172c03c82ff2b7a003425e84a130866074c19810b025e075c6358cd10256053c3c087e12b4e600c669832716c504be0069843303a10d42688e770b9a532c67f8bfd025d12866c895311e790bfe110821f1752039407d95bd1f0200345e984bd1ee905c6110821f17520394ade817105fe256a0b8c21f01f60fb40b896c1109e12841f242958bbe0a52250c5d10b9600342f0897727ea30a41fa8b1f10ae128c25093ff0d5219ba280c00d15e50bc634a82f088af163c0fc84518f42219c34296070cd247aa201c921014503ee2e885cb1f0201dc03c822115ee008401380fb12aa357420188b708a2135c2504403804e255401096c109c257a422b98510a02100a07dd6c1175205c405780d703c62bdc0138cd707b224145eb857108ae4314354812101f52f5e1b083d112ed2f361298dd0978b5e8c0704b9584a6095c11d835695ef01e403b95a100560fdeade89b685ff0bfc1fb49b7933a26dc13a80a295c33b042c791832ea240b2529c4871d8103ee01380fb13b625da4a9ce4d24391f062c985fa8e3f3784510446f88de358a355c9c910c90ab615696e08c97372c57c8bb11c2e2e622bbd63b2012086224fcbaf142e106c5d6449b8c220092216c48129cd0e9668a8bf084bb2a9c52989f884873f743e08f86824b127c5e54093ae1a03440568242803f035400f80930d4a1aac55c85d10b96003457889a7010a3b62049c0d50126003400f8af1085210c420995bd05c6126cade80ad2e1a5b5c113825d0241007e00f8ae1003e56f404982e3024205f41d2842d04ae5c3406a84130852516c092442d81aa007c04982e3024256f412b842908260e94b86822704bb62c4092c75915f5007e17b95bd012603f4171812503c650540ca98471f0209742e586af2e1a035438f80750826007cacb83450859007e193800d1b922dd454b95ab003e24ec24fd71b1741097612e8737024a078cc238093032a505417b96d7093e33dc054856f0abe307c2bb425d84ba56f41aa8093024a06540f19847282a0bdcb6b849f044e33dc054864b0ade157c2b4856b2c124d7c1f586d707b50976049812503c6611c0ca96d7068a02a4129825d19ed0496ade8093163e2cbc06a96eb0852049410e85cb0d4a1aac12989531d5659a421641258126048406a8429163e049439b8c1f069634b2092d5bd0126048459780d50852104cb8683a502fa2c7c19380fd05c60034113825315ee62c49f489470eb204943948cff2fa62e5465084ab18792e560068cff2fa63284a554b859e9a2eba582c00d2c212bee6e48dce95c3078cb75819e951701bca2e8dbe934302b444588b714dd1ece38692ae8def3794657456fae1a5bac0f18ae12dad127e2b7849e874b10c41f68497126d0d2e24b83ea85ab0d2c12b41258e4e0b542714093801a024c58295bd0b96174435782f70d4a1aac49b80d50f665c345c2812516e23512092c41306be0b8c37b8dcb024a3d542518dd115f504961ee83a527ba26840928a8a970b0034578825695e7021444583d495ab0034579810515a92c0e5c28b031d5d2e168769045030a4a5a582d5bd15972c1404986a5170a3bacb75936b15952e161f9835a92772e7c8128bca9243248413a893a960b024c00680d515e25f5421496eb043a172c2e886a50d56254c66c842c92a7094c0068e3b047608d475d863b1d5510b6129970d1c36078cb6b8881291e10b44a94a259e36600a3c9c35f2cce3a544e48792934313244d04093812603524d0cdc905ee4f7477847fd801a33b23d7c08510750e964c889a1252e0e9451245afab7a0d6a25dc59700490b3e2d7982e81b31ebc25d4093960a5fcc3fe809301b200345c294ad01b2024c3fe8b85044e2c149ee82cf0862104c17182110f665c342508b4d172a30046e54b95972a1324778851e970b00340f4942b30f24f6424f4b0581261ff42d8c99116e90b3e1f180d88127036400687fd044e5bac9b5842901260bcc16a82cf06b621945d187c2812703641138429001a1ff4b75936b01262c140f4849f0b623c4a582c1f1001a)))) (q (q (ReplayFast.packedGroup 6 0x52a038c59100e2042c7264489920a07120a5d0292412480c062807e8203040476091d882031224866810101f61072080c761228a08248fa8faf019601340a591e920520e1401e808319861d9c3b4876f0e9617d43d1810082971d848a28faf041247d4065902907c248242c598692c8e1e8cba7810502951226866803d041247d43b0914523ba014476091d90912162c90484a71f5e032c037875d0fea39944d044a7841247d400283e107de40a468291e8891308248fa91dd0ec2451402890cd007a07ec3d1847b1f5e08848e382b1029740a40a5920288f7032c455446f8b1617644834209938247642c889071d821e8c3b787f1041248241ef9029094e47a49018721018611bc23d848902f63ebc8fd91ff219a17a6021936c84131d848a289c123b2241c3cf87a70f461fc43b7879b26e64e2476080410ed6481c4e5902924062cd4237847b091246048fd91ff219a07cc04886e50bf2260431e8557141a062428891cf141e0264003820904b209d42f4899517fa301c2188a56941f1d848a280c304ee3ebc7b88da923b9283648387a30ede01042c8809b2a1609dc0038d1e8dcb39ac3728515239e026c0618faf008620b42a4936c939727048ec876b240e1d848a289070f3e1e9c2c891e927be1e8c3b7879b271e4dcc81484a7051239fc13b8faf07de3dc4b7a91dc93830f8c1ee9029241247a490189b7b0d2162c2eb80830e421e6c4c0938f2b511dae52591d907c60f74904902923d2190465647618ec2481c3b5920920521904485c58512151dae3b092070b0a292c8ec83e323ea40a41f08d0b23d11d86814821f0ec23eba253c76b20510ebe253804f11560ebc037452b8b0a14acb62496d8d2e3bd24b1c76f26f11d863b08b268ed7330c8f4476192da258c90480c317ee1d843b58cc313430f848f4496d818625b48ec89a1219a05140a391c70d5e47fa4d0ce1d23fe053410e91c692db1644760974f08ca041c0bd81212199258e06180330b16256ec3487a30ede026400388aa924f283c4f882e7142124860c28720921761a47b489f2913b016426d8ee300f51a7634e83be86671b0c19994348fd703ecb6b44ef98b213bc630434f92da61da045cf9701160684a81843106a20d3a37dc6f50fd61b24363897689433dac44e408baa0612841ef950308621284045873b2a0613dc9fc94b50692514227bc42507e9022ea16808b0df64d4412a826d09ed022e4859365285a128439d8351010a13dc04586f489ef3e5c5b6408ba94609b404584f692175b0c39d88e728d61b1c37a48e78e764f5a45bd84d0731128625083510dfa186c25047eb8d121bd2250d5030862128400d8fc50a863e5c00e801313c60d3e1a7975a8e4300e4b1996ca8d5762b4132872689433e5ca8184310e761aac39084a08d571fac04286aa902b137c5ab47ebac4a3f12355d42d2a0610c400e8f971b463f142a183eb0c0a1fac355819e8fd706ec6c0865784da2db2324cdf52a3638ba280c62905f2195c23fd5bd0b2633bc23f801f0c5111fe31486490b2e158c06780cd102a2d4410d84a305ee2af45d3847f17b61402324c5930d6e1924305861507be1fac0f18567102a007c066895d0392066c0cf80e906aa267c409823f295920562c98cee8fd756f4324478d92ba5baa324c6490caf182cbad464985f218a62c986b683cb0d640f283548c4706845818af88a5b4f74aea95848a3b2f0470394ab2a1d132e04295e716d912861b2871b16a5116609582e712510bb617c8df285c31acc4e5865685ab2a1c00680851506222c49d88e70a7a21543c095ad02562d845c0827517150b1e1a294cc852b502400f41df8926584a0d2c02505a905562f28ca682671f3417640fb8442087c07d800508522ea407281332b7a01e42e880fb000a10a4057960100ee08845d481a5136e05520d2c0052c02136c1ec80e1081e0f84452413380f2174407d8005085202bc10f95692c0201dc11081f32d822ea409981550d46136c1ec80e1081e5aec1f0839b1d5905560aa83d91aba103a0aac9052f4625540e2413383e654d44ca802101c2242c26d97a281f70a5409982c701f605540d2825282ab055480741a58ba2172c21481a482ab055410f80fb052a0b1c066807700f2033c17081df05d6003461a8155043e03ec14a82c7019a01dc03c80cf05c2077c175827517aa215c11b8b7483bf003456c8275154e215c11b8a96834b01dc03c83eb012251b41fa8933088211641614133ab7a069409981df03b22b1a1ffc24d1edd06960d2829582aa56f425e41a5826617c40aa80fb0ba256f42e58f81043e01dc03c82210b761d440d2829505d60ffc3a885f1085230bc3c68c2a87ff003461a4295801a2b6434b82db0ea20b1c1b485f108260a548ac86490992132c1ef89c1270e357424c894115bd0a5630f86230c42222c2148aa8834b104c255829522b2069430f862311162a9214ac00d1921069620981a50c3e188c4458be2826703ec06780cd0ba2172c10f807700f20884006829506d20b1c16d82e102660ffc3548ecd12ee0a4c21483df150228a411b82fe87ff087c110875105b60b1c07d85d12b7a172c7c0807700f200341ef89c1270e357424c815b11162dda14ac1552b7a3e04714417182e22e82101c58f1a41055607d842901f65bd4110821f017a080c14a807d0646) (q (ReplayFast.packedGroup 6 0x342098ba902ae610c07d8067015a532c3be8e770eb201d4c1984c90926041c3c1440d959e0fb219cc33905ee0b7a19cc00d08262ea40ab86a12ffe07d407d95751ca203e433b89330672124417b86892ac22cf219cc3ed004a25f410a875082af055c006840d17a5055e00698432b7a60740eb84132d82055c3c087e11272109c19382570c361054aed83391ced109ec01842682af56f40068911308660740eb86f7025a104c0338157029e147c42787fd17a5124e0bd800d303a104cbab84150c362f4cb998be5084f1f9c668440d801a610c17595bd30390ede58f84d6852b2b5c5f389f88517095c7118252816718d49c981b306c21034059828b2b722db2145c40d0c6a0d8420485ab016653d4bc340b38c6a10242d5868d0c6a4e4c0598409076e0d84206828b0b6e16ac2b48227144e01ec8f0804500490a2e31a84090b6e16ac112419388da0a9a0a6c93f0bf90276145809d07ba445489b83e3227a400c6808192813b0afc04e8fa12242109c8989003226e631c062853314c22b5c14a814d21c5109e89082bf013a3e842139003018a00bc1f0913d1a02256a213d121084e4452237d64d274e124a203c407081a2cc43918e8900325862213c2bf0b2a109c8868a6707de34148014427857e02747d0804f08de4454213900288df0afc04e8fa1200603141f0913d009e62fc2fa879d30d10afe80182bf224211bc88a894f227511be1f0913d22760afc89083cb8c7e242a15fc2bf07c644f4c34879b271e44ec2c283ca8327020cc3481930bae1c842868980884f020c01780c50cca5c7a15fc3dd2229025605e8094853f4e5c4f9409d813a0a2e5259100813b0274890800507de087c11095692156438c14f913d1a020a2cb659002853f0f84258900285171e7c3d3879b01b617c42c586451b864f7c2fb90b9222a156c2ea83d3132a594472082fb00e20a84145409d813a44041f1800507ba400c89e83ef222a39fc7b9880a813b109c07d821f044242ac87189070f364dcc3c493c1013a443402885a51ee23024a7b8259057a0afc85c8071053e0c24af2871e813b241c3d187f10ede1e6c9c785910082284cb7a911507de400c04196c9078e02742859136884f087c32a864f0ca244f42139101126a443485585a500a218f46f782210b92173c871890708de1e6c88a9373181253dc15f90b900e2276ca364427884e001249ac651227a18f4509846f22290f2e2eb80830e4226041e5850d226d244e150807091f3137403a48e19b22351a34cc6991749031e0d080c7117f155457c45058d8214145714665a71e1fd402783f10cca0eb244ac93509e921b65aa986c899b2bf426647d79d1210423e6d63b1b351dde3bb88e124bd1dde3bb924d08ea487a3bbd34f08e2486a340c86d0d011daeb2b824a8ec303ec3b08dec860f059418347619b7208923aac49702411d2e3a584970746157c7c08e9b0eaa13820b8c00d02e11d7632081248eab010c6a188f08e971e24b124735a71639d2355c0890d551b960b587d70639102e45695a284cb1024132840a81d703ac57a45db9f760aac7d445d9803e08b22bbc2271b72007a25fd4950945129e0ba8460892700e4b2e446981da244cabb42ef917e2d1a0fbd527112901ce334915a80db550cad18576806311a425f4009801200c47d140098012129c10d913e80630024253913f043a129c89f8031232a018c2db806700120ef4a518e1480630024253913f017a013c10e9717234100268c28073216200248d080fb1f460514253913f056200f405e81f70f461e843b187cd00da0bbc02782bd145e4652004c0732162461447c87a110ce16ec525918f001211948d296990cd2467424886b68013469403990b1230a23e4253913f017a00242498fa2801323e43d0858505621d540048031232a1dfc8ce44939496463c02293b90bb501ce8c28a4b231e01cc7d180fb2342161424981f90bb24f3c2edd621234517662328495234a26248ce449385664692039d1851496463c2ec919f092601cc7ac91a08bb3019c70e822c80e700cc2c28a4b231e011c05e814d092601cc2fa879d03fa0a84a98917e827704ec51744a78bb2129c525918e8bb303547d18033009a02f403785f50f3a176c2ec918e8bb700cc02680bd00de17d42ed45d9a02a61a41f191a2894f129c07d91a10b4640548cd80fb1e024682253c0fb234200341f191a304a65b72249d1a50992119415984930296163c85887a1092a219cb45919c892700243d0814a8013467c3bb8145056a121400495d88877124ca314209808e125ca98414b8b1e00ccb43407180e200e481440718ec2451403892070b4608248fa8dfb1a4d01c610491f50ec239ac038814b087602f425391d91c3a47fc7ac874f003e56f48e382db240614cc71444a78ec245140a58f2d1f5d10ee3b0914502963ebc026820923ea10ec8ec85910e6910ee038820923ea165470e9609087647fc10491f5240614cc0a58faf0ec24514026803307de032cc45414b80e2082407d80431496476470e8103800a376ca848101803a010c04bc789063501c6866810108ca01c47d7960123b208845b291c680e304048668761228a013404b807123b1025e90190cd029647a41c28761228a0134080803d041247d481480c50106061404b87670ed21d2c2fa810314ed052e10491f507c2) (ReplayFast.packedGroup 6 0x576c1ef83e30852104c0da86190c3601b42f88029001e0124090849927ba236c2ec82230b5a086411a845480535bac1fb83752dd6576cb8681b503e6176411185ad31622e8c3ba809f00522c1204fc219062608d46248bc10a061eac3a4409380da03ec0498af10d6d024e5d496c101f61864126806d017a178c04984b107c20e8caed809f0ada3a5467e8361025e038c0c78ef11dae08a20c7c361025e03ec77188b10a7e155432e828681c741e498a92851f924c4a04fc07901f607cc74794252cca5274386870b0e1e112c0c7865c8127086c046c0fb0d6d01b67c0806d0c3601b404980ad010a09bc30a84cc80db01b404993f30bc6024c1b5806d013e0f8c012808c813f269c2ec408d80da024cc23978f00da024c12683e3011a17c41168593085208d453a80ad03462f04c2381cb2e1a104c1b584c9045a359c111894906ce16ecc5886a913d638a4b9c915909c218842328c3f169e2c4a036c093015a0dac2f181f301f601e403b84e300da0f8c067809f044a098c10880e30fb6343c079861912fa259c3d986b281c7024c07d84e3015a01b41f1809f2e7a033c03b8079011a13242f8861d01c6033cadc94ce81c707cc50c8abd11721a2418f409f804a086c04f406d89c603ec049808d00da1c3c13180850c720894126823509620b7425d942507c20e8c55b875508ca190c5e087fe80db01e404980ad011a09bc10d8341049a01b42cb83e10eaa038a036c09309c602b4137821b041a0d04126823514ea0dd4108808d0be201b416e84559782220a036c093011a568c036963114ea52ec26d850302422f045a687488683024c2718f6f0b2e11541a095a288ab07ccc2b83e5047e623c49995d508aa113c270434189c63dbc2cb8093015a09bc106821b042201dc03c836b011a13240f985f1115a1df4b9196312ac652ec0e2896114da52740e5890506820d6c1fb8dcb16f214145bf44e38126178c0f989c5015a186c042826f043603ec77a44cd86d6178c30b423b86d6178c00f822d0446164c3334093812608ec7b789950b2e0f9420380cf09c50b5657c84cd0436019c17195bd05ee0b52271d5b92959101e2f189a71c1617621b3d2132416294c90a423b880e0934049808d0bc617c4271823b049600640108b1f06ce06d4b86822d044616b421482190d522a043924367856e104c1ba80fb044a2f0469f8741110508ee20384e3049a178c0f983670476154407d8225112601e406680cf12661e5471085b50d0e0c822a8c3670bc607cc11682230b2616b421485df30b617f2271c0d501f6101ca7196c1049a02342f184e3163e3b9436d824a89c7035403b94e3080e023406a80fb044a34fc3a096ef0d125b0412681f30c32038c1f096511caa320c190866d0b6e375466b890c81c70adc06a837506c20f9453e812f156e11942aa87ff01c62382203c24d011a12ec01283e107c60354a7183a30eaa56f444e8e732fe204bc114c6430aaa2bb2049c61b0125059e9a6857b042a0a6a049c6150bc653e4366809301f6382c0f987af1d8d024ea7c86cd132a178c70581f301261cdc42081670452164c2fe86a30b522ed4214840704c908a6a7c86cd1082178c12380191c1608a2149c9ff125a40e40c190dc84531b3437984e30451024e0b3809312d9059e705801e81271abc4ca85e303e6164c34d94f90d9a091c00c97831c16024c2b58293176a4f2c21480e0812707cc4a88d28811b023430d809328ae53e2049c551011a186c70581e302ce1bc41a48d29012603ec17b96ee8aa30234056861b1c16078c2f181f3308e514c4ae807900ee4dac43984db151d02362f1808d02ce09346c380ad2dae02b41b5936b138e078c0f98943047e56e41aa434197762e2454f8b9f05d21dda0b3c08d03c6178ca2980ad06d6078c0f996d7046e24cc4518166811b178c04695db049a53e41a094ac8a6707ccaea96511b79142e03b81e31b8113061238021053512c60128224881b25541b043398bba18ea16ec12f001a24e20abc4b1081a0ce41d1855f2dca159c0ab80fb0d2a1a2426384c105ba2cf407c95611265130600681570d2a03ec20686b30e86607419c86b709921ca41d1855f3086104c033822500ee0864a658e7714e62f4a258c413175110362098ba902ae1a5419c83a30abe5b94022812f02ae03ec00684c5098e077c5e982f727ba5b9c864433982ae104c07d8339175210543ac4339867201140978157001a104c07d95bd05ee241426d889b17a60a6cb33840d1d2a2422206c905109e04741ad899086731a540ab412f881a04bc19c807900ee104c5d4815701f60894c58875907464ee42af825304ae0864a4e86951dea3b82249c0ad1291103619c8079001a104cb60815701f6103434a8bd30926213c48284db11366264499829b023a599c3858e311c362642249c00d308656f4c0e81d717a6055c34a82e3025e0ce403c807708262ea407d83a32772157c12982572dca0c9c26388f11baa432432384273066334463687e108b31e0422c440d801a2442097c413081a055c2098ba9025e03ec34a84c7082b62c411243c189860f04260412f867201e403b84131752055c07d840d2b7a04bc24984150f9a089220ac00d303a132425984db306612c4acb8bd3082a1734be944b1b08639dc9b6810721a23fb4869855121bd124e19c95bd025e))) (q (ReplayFast.packedGroup 6 0xb6633a8318853b15ac34c42758b5637a20dbc717036d085e525902c83bb0f3c64f416585ee45c2053c1dd014e003412e94ac8053077400680a7005252b20aec5130e62058436085290c8a1baa053c1dd025e2f8c0068a0b295a0c9c0ae878d06a20d14bcf8c87014e3e04be9936b03c62b1c6498c1d18ea5e7c006878d1f0260740f68c892afa0764643852719221cac07e811b12965b5c0338217099212acab2889b191a0a740b295c517ba21743c78c5e842f076436185412a3a215442882e3097a1e0434b81510352552a0f6c4d10a71057619381dd025e2b1c00694ad165605746498347183a31d40af81ed2b12501442981dd025e2b1c0e6800d192252b430d94eb2fa662f420986450c8e035407d933c83db04bc59581dd001a52b40ae8c93042e5f4c2838c8d0d96186cc4a415d825e2cac0ee800d14160574289850d0a2a5f4c6468c892ea65e9ca5380ab015201e43858933089e0b0a0aec1dd1f0204bc0ee800d064e2cac0ae8c1d09922b1c0e68be32fa607b4429940504ea56220aec12f03ba0034648872b0db22b1c59581cd064e2f8c50580bd126e5f4c16c8c1d06ae390c4758c8d062606a40ae831f2a0a20c43e4885510a617cc419887f0dd21c141998c8909a2123c01a88b2866705dc0ac8127191612ac257431fa9726072189c72b2b1222ec3c58645113e1bb216cc93716560c9c0068275183a24dc0068c910e562b1c59581cd1c8619fcac488bb19125014209981d10a6538c06a853d01f601dc255856d091109d60af816118ea3234a5b94b9078660744078c8684bb003412e825684e70b7caba425d80da093a10bd4eb03b904be0ee800d025e085ca7597c4842f04bc39b81dd001a282ca56853104ba5f4410b85070c364f5c562986484bb078c3c68351033d085e0ee800d04ba584429881d7001a0cd41758105084e52ac3f087e308261e043c580d52caa019cac5412f842e09cc0ee800d2fa633fc12e81d7141604bc0f1961105d6569c13a87e10a1e1e043c6819b01fa5f3c42794ed2afa104c4a5971b2dae1fac264806700ee33bc0a78129164509d6bcf800d290252ac2688413109e60ca097c21704e6077400697d319fe1cbc12e81d7025e09d4584851305b2109ca4094ab19d61f7c26484cf082619145f7887f17e22ea4ac386950ee62fca16cc1dd001a0b6412e412f83ba0034a56821704e65f4c67f825d14162d0409782d985d65842097c513001a5204a558ceb0992133c2098cbf198e538c06a8905025e03ec03b856d038900a6006802904ad09ce0ee800d19fe0cdcb0840298052093a10bc1dd042e03ecbd3421783ba003410b961119fe097419b82f705c61cbc2bb871100ce04c4a7084c9126d0976553827515b1085e0ee8741045a089403b8d3e83bb085c0ee423b86664fac2f8822b845e094a0eec273144e5e1c30984c90626324c51385d3149e579cc3b861f0c5a321c12e823b191e1cb4ac083c3298e289cbc395e70c5a321c5f18b8f08261324527823b191e07741898c930a82214440694dd0c3e1cb4ac083c310a621fc41e825d003a08ac2e986030e7e0d8c6468f31130a0b6464484db06960e9435981a109521a3c17b834509dd0b6664686c1191e6004487425d944e5e1c16c8313144e293c595822b171e104c2648c9304ba22bc06188308627289cbc386112cd2627216cc9ab191d09cebc38a27003a1cfc30185d30d6108eebc389ab144d085ebc38a27047608acbc38a27003a1cfc3018273042e0972139c22b2f0e289c1398a650c221ec47009597171e0bdc2648a050826425c5234273944e174c00e97870c061cfc115833704e62e3c20982d920e25c6a16cc22b05d60972139ca270c265e1a131c2e5148d08aea458a34842f5e1c51388ff03b60bac1398a272f0e085c5fc95ff0fc6216439785d30c5a2fb4115823b9356603a115d0712f69085e2e986111bf106d6c3b93e48127011c24a9490811b024c26e808c8127021439d86151c16178c0f9809329f21b3468340938c2a023470581f30126150c11581b50d9a24fc2ce821705dd08ae60786cd036908a626c9386836b023404985431c161cec2f186f91b0e0f8c30a808b00da07cc4b388f702421aac53d8b4d102a0d0c39e863305de1672049c73b0c2a01b42f181f32a5e024c4b38b5281271b343a78092834711e40d1809d08e642220d1c47109163fe20adc4711f31024ea28859d002229f2046ce0b0bc607cc04681b301261854437873b084a056c0d186dd2ad616a417f41a39c16178c0f994f930b61b342d487c082b7024c30a815a831f2e8c115415b8bc607cc73440939ede1404c63408d9d3e3dbc280854680db02340368936811b00a40468f6f012603ec036879301f6178c0f986f31aa102362f180291e6a01b430a847f011a513c2d7408d805201b42b1809301f6023410d85e305ee15b474a888b181e1304b6a40e381f60892049c06d0052178c79a80930346382c0f980d10362078c4e186150de21bcc0718247070203540088019004210a41f184bf13da36cc22e815b1779038e01480930bc63cd40d180d1036208ec4e14093812608ec01494f90126027e36688408127101c014c06d0bc6093430c809301aa5bacb86842907c60f7c56e95db00520b7caba82d90f3212640ad8121056e30b2014c24d0126035456e83752dd6) (q (ReplayFast.packedGroup 6 0x7400596690e2204c423293710026004400784250a862e6c05d853f027a072410897c289730594bb094eb2e1d1286045976111ce128425c45df81165d8439d866513a659a4250c61b06a5110e10885de87430074113841d0ff10ddea94822482cb10bcbd68c2082630ddc098860f02c904c639d837707c61514264860f01165d843a784dd185a322459c8ad3197e04c4b5043778e761bd437e976101161b341a981bb29d6007400586c92cd2172cc4e837716ad0aa61d0809d055201c21d0c2ab11c90d9e2e5800a82cb5d84a75816516ad02ee363801d0d123a941b380bb0a7d0c160af830482cb137c0b2415ba86e02740ad8f9c86cb068c06285f2854f064c153809d08e2448a0ddc39d0116048430a873b0b2a51bc35894eb2ec2165430a873b0dea1b34bba86fd01160d4c053966927ae0e841ce81bb147210cc38887050942110c1b2873c8887110c51d8a3d2d262802250c01b129906eea7597610b2a185439d86f50d9a029cb3493d707420e7437581bb038202d44608711094201ec5c346eb8c2a1cec37a875907d2150cbb085630b2a1b3404580a70ea259a41d0839d0afa09bc37690c921821bac794804f115614acc09873c8dd71cec9eb808b0dea1b341f485430dd625323acc6150e761bd437e87592ec21b34045835327ae3bcc1fa875130951d66bb086150dfa1cec37a86cd0116094c1a947518b2a1c44456473daec2185439d86f50d9a02742ca9775073a158ca75873d0ea11d5613680a68ea328e4113822d2be21d44864473d960e1cecb3493d70e7a1c443824751947235ac4e6473d813a068c23880c31f310d9656482792eb22aea128c347046a09420b6c36502d9112e1b2844a85df0d9417745d986ca17620a6c365029915261b285488e6b0d945a344a186ca128234ec3650d3900c61b2803085ff0d9417f472986ca2b2a00fc365003d1c9e1b287c0877f0d941df456f86ca15ba23bc36508ed1c8e1b28b288e3f0d9466c471b86ca2c021a0c36506810e061b283808e330d947c4470586ca3daa1bac36506e906de1b281b68def0d9469c46ed86ca221a375c3651e851ba61b28e208bcb0d942f246dd86ca3aaa36dc36510c91b461b28df68d970d946f646c586ca1c6235cc365184d1ace1b288728d570d944f646a186ca20ea2fdc3650bf51a6e1b28b908d330d943af468786ca1ef201fc365007d19be1b2899e8cdb0d94573466b86ca2ae2332c365155519861b28a9a8cbb0d94547465586ca279a327c3650cdd18ee1b289c681e70d94079463386ca26fa313c365128117f61b285fc8c330d94330461786ca1c9a0e4c365039118469059211038e483a0a9c9ad2b6e054c67c851319e9180e159809c8bef2d9c50b8277175d17d60e08b328be704842218a5d140a5a4c52f45dfb14e29ba2eecdcb00dd05561b286a902a9173e76785be8b9b0734aa645c99b92333a2e3c74109ba1ad22dac011004210ca1ebc01107ad16be1a281f68b53003431c8ba301c6359a1bcc9570c060de22bbc6b90ba21d322a8c4c929c115061069545046e25921ebc02107ad10ce219897a8a7b144c313453989b62cf2294c33514e65c6c033851d88260352287c73706ca1a5426d98990d6a03ec00f429180260a4449e45058c5e5f8a278c1051859120e240848301390996ad1899504c9108eaa1890517e901be27890f11496439403790f31fde14147c7800507de095c10f81e130d242743cd9389271e2cd473f84228a0b01bc87998690f461dbc03790f30a0a43ac9bc80070b1603144554505a1de292c872806f21e626dc1ee90e889e33fbc03790f309e20f2c87544f19496439403790f307ba3fbc87489b721dd13661af857b04961b4432e4423a15e2654874441f81f60352037c4d9083e13647f7842321e213c4037841301aa031c1f783e11a0a43a2063c413018e184cafa44f19fde0f8c1f0800521d613bc874442389b20f8487483e321d63fbc04e85811a15107e1f190ea80df1364a1883e300de07aca1780a680df13641f090e91fde0f8c87580c900de3e3cb588059088a3444873406f89b23fbc1f090e901060f8c87580c90a6200bc5e187670ed217d440b841f084619941f7864721ce43c4037804b28b513be1f78d0489c70214bad94af014d136652590e4875f00cc1d7446f87e211ba266c0471dc9130611a84f083bb07741e78f14897f2544b77431d89b620fa0fbc235063a06ec0fb44bb8b461cd2258c235049d12beb0485632c3512a61ee841086d72b3c129436586d60d94053418383062be20b6c1bb02da1ef2251c0fb00f512667bc9650891f1e146fe4183830643cc80081892269122602698bf28ba2da223fc0cb1439060e23f81870306424a23fd04b030a4a82236c5730a3904b60968f2a8327064c236848b08e64caa23cc0371c3d11760278a8a88ab00343098a16889f1a546e4444b85ee2e7441d4407956e157cb1843f780da2922183c6c5060d0b66009844a81ff15ac07f429d8e360b620eac579053906de38581b6825f0db409741d383aa14c447a41cf83a6073a02dc05b10550e9638d8a2a83c303ec0f0406d801a01b21c0ccf704590dd654e84a28387070c3d44369928e08b205dc36901750d9e1b48d7a86c70dac30b4341955a34e2199c24d1ad90c7e0f985c686330d7c4f143138b1e19aa07fc56301fd) (ReplayFast.packedGroup 6 0xe4e0438ea1007e0faa041c6df0b0e020c6e286df0072386469998691a4a149c292804f0762155c05d408387ba149c04182499c8a3732041c0471eb258242b18567087612dc29380391c8a3c142f58e05010634f4047ce032d89020e2f48057043635044b787608097021c2f985270a46012c762808f08ca3d8c2458deb07ba3d647858f6d01063cec1e341878a4a148465c83a8811f021c0258ec507ba3c2c0c385951eda3a74047879a830f020c043804b1d8a17cc2938523078e201c413884919d23d043b28deb030e3d8a047d38f1aa9012e043803b00963d4412485f2809717cc2c6808700963ba41c98f41007e3c2c1e68744807f12cc1fe83bb15fe023c2a1803e8727021c2f9847519d2209c3f788fb1ec5012e04383931eda17cc29385230a4a14847b188fb090e1fa43f787f5109218241d585191ab2012c0c280fb2b0637aa1c9c03b0be6021c1e686f8855b0f7477f424989020ab2043c75709a617cc382848d072635f40438dc51d7235544038803104e1fdc1248eb108e233a2124c8df04923a84293852507520eac43b8ebf009e37fc10f8d328493586c25982490ad615c42b18579077210042fd44d3891a17cc2c6881909a51406b5c8d4e89a70e4c24680870e0a17cc6b284d3090e367a269cd9f119e149c29185250a42358c3f487ef0fea4e3c4108849078e0f146748517000e155c6ca86d9076209246c14393891a1d5c38285f30a6a14042f0858d1cc61d146cc8d9f0726369432886571ac50e4e292852109a620d41c945e18e7a35f229ac8cf11be230c2c684810e89123604387570bc21c142f98d891d4e373477f85230a4223ec24387e90fde1fd4410884919d2146477b817b091a3b443048d3d0bd21d42246c73b090e23ec3f4882119d23bdc36c803b119609241568efa8493586c259856b0a6a1872043c7570bc21c142f985230a42021c1248ea7091a1d9a156c5250a421baa124c5f30e0a17843ab80870ebe16043ac878d0ebe160404387590ed1061e29185211cd9021e29385230a4235f46c4848d276a367c3f487ef01b64e3c4248087078e0f1428c8d6f00fa17540c382491af20bec18482ad1ae51d7e3af87930f0635f46c48da50b2619449da8d9f0caf1fa43f7938f1092021c32b8d6f0db23dba3c1c7930a4614843c18ea70ecf4ed477f87670fdd1e4e246878d89163ae23c1c7690b1a1d123b4c5230a423554c678eb88ecf0614c65475f919e232c46f858d0eb312343a247578bc217cc1f18597119e232c46a85230a423554403882710921d5c02e848b1cd91d5eb04849508ca33a446445e18e0a17cc1ef88cf0bc20f8446f45e18bc2236446a946911f517862f087570ba6269a3abc6d911aa1cee291852111f6121cc2747058be61c141f188cf07c2232c39d88dd010635549d38bc28e77165c2918521074611946aa88d5100e209c4248ce90a3223240c2849500b91c1639d87051d82237a3a2cd5510025b2239dc73b0be61d141ef8ea70e7b355439e880a8e8b1cec38287450be51d4629285210b1a00ec1cc87e90fde4e3c41c8d5509a63bea3a2c03b0b1a0e6439e87f28e771c147608d7c8e0b17cc3828d7d08ca3ae424584711b8a1cec758473d8f4a163cb65473b81de237c1ef8ea701063554405877117865ae469947058902121c23a86551e9623546cf8f3700760f7c77f87051aaa38e4405824d0f4a23f474c47058a4e0204b26880b0ee258ac5e1817b0bd2353a37cd6bd0eae0ea2375cd5f2d791ac63d2884c8ccf13743a089b88caf148c29085168cab121c2468dde8be717cc7bb88c707c63b2c1ef8db11e1e164440c46098a4e1494c6245ff84b204ba2f9c5f314963b2a2f9cdb1118e0f747b389b71e1d17ae2d085270a4a01440fd8d250761177e2f585fc8013020404180088a8b1cdca5182392ad2199c3fd453f8dbe11f44ec447b809e11ea10bc2170972030c5259221242e162cbf644b994963ec2250c7450cb10d9e12c813086cb1094a6442a7804a095a114c6090bfe39a20ddc059063504c60988ba68327007c111413197de02b4051819317de06ec056813106da08a407d821b06ca0974153835686cb03ec0568ef50d6e5d4c74d42a7adde5352114cbef0376083c1068211015a04c41b680a30bb2174410e89490ae25004b8696eb04ba08a41ab94d5046a300c31c96ab1aba4f7427a84e08453199c78841bb97de04c41b681bb015a09a411a806d11161c5cc4a94c083772fbc05680a30327078c3c680d926d5056e4999400826356f464440d98cba010c06840bb8b1652f40fd408d810a195a005c13108ca06ec39d93710026002c046861b2b8e4f5c2ef408d801604c423281bb0e764dc4009808b2ec227f41f183e10c1e02342a58bdf035e274c5f487c2801704c4232873b0016580404581212ec253ac0ad819313fa0f8c1f080d917be119409080bb09ba0d920c9c00b0e7606eca75801d02cb186c1b340bb854e064cc20809c80170594045813108ca04840dd94eb2ec21cec1d1800b0d9a571c37c86f507c60f8404685450a962f7c0d787c30452056c06c871108ca04841b2400b826211940dd93710026022c09097610e76002c1a984b92f2e19544c8400b8e22022c0988465024206ec1d19371002612842ef815b002205e4a75800b06ca0362005c73b0c361bd474a81bb29d6))))) (q (q (q (ReplayFast.packedGroup 6 0x7404f89c90db5027e39b86fa811b565c37e808d0ad608444fa826f26be57ea046cff300622dc42e88ef48117183c054801d1df206d2018c0310c1e50b405480310c360bdc00e8b6d010a1cdc302861513920bfc36d86170ad608444fa81b701e900c6054801d013e02a469686a7033e08cc0188737003a04641d0403185ee1cdc057856305321bf4193857d04663b24acb8d2d00620b8c054942d011605ecb8790c9011a514409284132ac62822092c4c9024a1904ba2872116b502361c4808c8467565c054942d0995067eacb8d2d0d4e1cdc05780a9003a50b4ba684cb010a1a8431386c70d92110a08cc2110e3d02be3669784806302a400e803128de02bc04f9666815f00c437e80a9023200c4b3495e70dfa02a400e809f0e6e06540cb83492b2e50b404580af2c4a125c010863b033e307c152419f81720e042af9608815f1cdc1f59451099659a4057826c82331524ac1409f8ba2172c352871e806300c4054849b285a183c30a809f02322dc41088b6c8233027c30a80a91fe65e5c5b885cb044e1fb42dc409f813e046430a86050c1e00c4054849b033e50b41a48197032a1bcc37881c90466017c4424233803a560c119822712ee0bdc4b395770385027e30780310152126c0cf942d013e0d246b4859d011908ce10e82d3112255dc09e857b12ce257c6a8409f8c2a02a40cf801d01165e5c04f83df2bae10443f680b1044e23b4420409f8062183c054849b033e50b4046849b013e615a018d3cf033e565c1f183e10c1e02a4a16808b092e125401893572f2e3fcc9c984c32bea3724942931905725c3a018c495033e565c24b860f07c608cc3028597015200741a48197032a1bcc378859d29f2072400c95630d5600c4177820d05a234ec33c8a6e8467565c054942d0119067e0cf9597015250b43078047003a4ee44b88b6c833f02a424d942d0c1e5d6a058c6050b561c9a057d4a30162307a055c34f0c1902a611981e3015e5b5cb7580ab0152066c0cf89731eb217620cfd597285a100a057d597124602bc066807700f208cc1f180fb033e078c4cc863b28de5894b33419f83c6067a119c1e30466067e1af9351033e2574b6b423386a20d240578413001a50b4045823307d651442714233810a0c9c006806d0db652bc22782331275035e2648ebc815f078cb60819b03c6035c05480d500f25b043198249015e4d441a882712c264d945af4271aafa61f2124c1e301ae02a405780d500f25b04319942d2b2e4dac4c193650492100c4b94249a79e4dc4c4483e884672a5c5ba94e51731073606a80d7015e0b720c6d79f030f0b7406a410da4be0aac8e1409385ee0b8c04981cd020e0434568851109a206a4095853b1422214ca02818d064e2dbc4318435171a50ac5c0410d94360034083846502f602140908b7b05f224ec48b888b00de086c3944093953e144417189f1001a2a8439889a310ba1f9454997bb05f22a52047d07d0c8241fa043cbad15f2144c5d840838106334c59f85151979020e7548db7198101762d58cb114d100fe59f8cbd021a30ca01dc03b1b3e00ec0418d65010e36ac02e803f0be6122c42283dd1b11020e01d80831b2a021c6d585f3103e367a041c08300ba00ec0438dab007e17cc1ee8d9f108a3622041c05d0076021c6d5803f0be6148c29080831a320f746cf8d8908fa1b7c71e8d99100e17a4424817b0a35020e01d805d007e12547ac8da5008e021c6d585f30a4614841ee8d891b3e38f436f880b100e1e944248e5d0a3635cc0bd8c7a80bb00ec6be85f30076367c24380410be6163401d80871b56367c45b85c0807f233c01dc0870be600ec46688d5007e0174025c48b030a216c15d8370807f020c46186df0e76237c01f88c9092a012c25788c4810700fc464847d0b822134424884b0f4a21e444688fd114e14fc13888d11726234a025c03f11921b7c39d88df092a012c461847d030e3d6446c404b892a149c70e8e1911b2023c46e403f903e235201dc5f30096161c01f8083007613541cc87ef1092170479b803f010617cc025803b0b0e0e643f788490b821fcc3d287e92712526c47e82ab1d32397c9e98b9305f608cc71c4083807e012c2f9808301260f7412480fd055909262f9804b007e020c04983dd1dfe1704425888d109221e436f82491b9a12547ac8f0512364d52156ceff1b9a1704358885a8493020c01f804b0be6092477b8ce9104a211c2e08efe84930f74049c5f30096024c0418ea7007e012c04385f30a4e149475c86df0b82212443c88a71c56092427b88e7079e33942238cde849320a41e785270a422bfc2238cda81273ac440f8eb8810700fc2f9804b0a4e39fc40388490b823ae42938e7f100e21242e0882719d23cdc2938e7f10161e943b8803910b658ac6ef817b012500fe02585f30a4e020c01f8e631d720f7477f8e7f10161e942c38874807f092404184650be6012c2c38eb90caa00ec26a8f3701de140401d8819072e3bfc3f4803f0fea182476f42498106012c2f982490cfe149ca4d879b271e39fc1564249809617cc2c380830a4e0f747228efe810711942f9804b0b0e149c36f848708e2122c12480831d620f747228ef6849311f424386df0b0e149c75a83dd1c8a3bea041c04b0be61b7c2c3852701060e4c1d483dd04910ea629383dd2c12158cb0d8e451da1) (ReplayFast.packedGroup 6 0x87c10e81c1036206e411f871b1aba09b2121cfb51f0a0ab4915423f85ae0834a8f80a6827704ecaa141c7a05a10b481b4139843e03a4030805f043a07c42ca80471eb21d94015846500fa04e47dd8b0b207a00cc70741398b1e07e43d088670d0a581c3318669237e0b5c9af4061843e174c02f821d038206c40dc85ad00c20b5c37493dd05360a5c38d813d0cea19c40e39819046a528cc23813909b6137409084372bea36420e3c061043a06e40d8821f05ae1c6c02f85ad03821ba40e3845f04860a6c33885630ae20a5c9ee81f1145e56e46ae95d11c4e0c2411f82b71e0600ac6e886110236372a121c1b103821ba416b829700be08740f88a2f061208fc15b80470055071e0d881c10dd20a6c33a80850bf9018610e821f04e2090c2ed82a901d216b403081c72c4a5c8c19197ed2461071e1549891038e48c4bf6857d06460ebc3b29250838f03a47b098b11142494431c81c70866011c7af406184e2087410f85db137a00bc12182a90b5a163c15581fb0f461fc4bf691bb2e466244b668f5f0b2a1d94023829300c21504450429384e2087410f82a900be07040d881b903e2198438d82930e3a1c5c48f84bf12be3572149c2a901d210cc0238a4b1ebd09c610e821f048606c40e080d1142d090e2ed8b0b018626ea103c4dd2b9906f60de85d3040e10dc2a195b9196d081e2128c32837b06f410385d30a6210dc3579897014e14c42e98243086e00140cd93d9015a02641f194d72dae5302121c1bd040f10a451a41bd8a62174c70e83dd0b2a02f400e843704821bfc31c85ab0bfa528c354897506e206f4ab48663115a087c26d934526e2140c1218fe3160e081c13842418ba618da0cdc5d30526066c5b686a90d5e512435795e506b20a4c00e80850875066e149801d0d521abc2e983dd0b2a066caf283a128920d64ab494a30dfe18e4107831104821a720cdc2930d5e174c70e83d503360d6a1eac2b72e1d066e00e81a106aa05ac21d819b0c72079c21b42938d5e38741ea989707e60d6c15b80991c3a222c1068af916e62a4c80c829287ab1aa435785d31c3a0f8c1ea970507e65be41ad85dc87ab03ec35486af095a5c142b78b2f056e0f521f9c3f3034105267d481491f5911f617c80a688eb54c457242a5854a4cc4245912688e70acc48944678b2608b222ac467261611ac98f4443ab4613aa13ac409272609d4482898e88771b542fe4435aa86088a20ac64508fd1006002844509450a7e84080392646225c3ce937f264a19042c5829e87fb1d2c09043f18d5e0f362e9804a810f021c32541ff8b0a173a025c1ff001a007439f804b291907fe39f860129190606006801d0e7e012e3058d50806f0f741f183bb0772012c81d923b006e49740c283cd2c55012e1dd83b90b0e012c81c9239006e175c15d81ff1aa61e6c320938f24b639fc1f78004809706040259030879b1dbc3d1885a83031b7c2c3939b10fa1e9442d40739daa01cc0c043bb87c6498c1dc925f0b160f7491e892120790ee61dc90d7077643841f18b1487770eec7c68fed0772435c1448b1507ba43521ddcfed21ba0eec870858b0772435cb6589b70f4643543f883dd0b1243421dccfed08260ee41e68f8d0776438452590d1000a03ec2e983ef0b1603240f0864530d25d3c50e8d050f4605ec86a881d079e3bcc2108b5521b90f360338a4b21a20f342c590e107c2435468283ef07e2434cc588222879b292c8688d0b21aa0f8406290e08797107c50b43c78102164444443bb962a0f8c1f090d71fda43541dc84ef00090ee686f90d70c8e0ee41dd865b1fda0efe0648a628777437c86b86471fda032422a8a628773437c05e83b921c201b47f6981f21590ee686b83cb1fd909fe13f85ff05010ec60068a16845308a46f343ab9462280451f93eb14850ea64d88cd487435c141be8436818b03142c596cb11561e8c003896287334c74370931e872f387435a431983c6068408d8318836b174c30781b487270f8491b4385b122254a1c0c06d295d02ee2eb838503f602ec33d879a86e3177c4bb418f885210520aac639062e61740c7409981320e041f5838108520dc4357800d0e2e1c740aa80850b52094a1c0c43108521c3c1b886af2e0a003407d84ad09925bac04c84130b4e187c2dd85f10b2601b41ef83392a8a1dd4c2381cb03c60e04042861b0ae629e21c0c00d1c524564b9c437181f6007c6ae40d98242078c06c409987c656f404c84310051026607d801f1ace2292004c0bd001202621a8c7150d2a0efa1a7c05308210d263c4841d06350d0612b8622865b095c129834528990bfe1ab8e3b06b5060e12b81a103050b4e1968a328493092412942d1a50e4a3414c9282855b013c5ae41bd892221840de4299807a0a62089c2b5022506f61a086f70cca1dd425a81bc854b11c4239809c8533216c3d187790f36208415d8f571e6614349d9427181864212124c99528da17b472086788467010cac18549023906de1588602833f5fb49154125944208d4b87411983ea1b2c06680cf12c21bb207ac54303dd03069299257206e26dc91b40a384b2028c4a240af844a08b402b8ac0807700ec3c740a9807657f2046c03b0181022e01d885e8063565c0548031285a022c5b640318062565c0424031ab2e02340189547041a51bc7f983491249023604680310152)) (q (ReplayFast.packedGroup 6 0x27dc9509047074e4a449db949a831f040406584650192124424b806f008a031c16880b3079e0496092813d84ae0212092c4c9024a103c66b8c4a824b068437e80592c2e550c12b822505aa127a080c0cb09be0326064813d024a00343168100827b02cc12b4125819202ec0598b84819302cc12b81250306191409e822101f603242e996e2827b196c5d740c787d202ce06380b307c20f8c022844504ba01ea063c0b30c260f8c06580c70e9e067a063c00507c20f8c944904324ee031c8c6806d0b0a3a74390879d0aaa4dfc6df87ed24e1031e68b80b387c6165c06580b3092e04f40638125033e54bc0058f6f031e5ac402b81be831f280c037838103422b545ba40c7827a001406580b3092e0f8c042800d024a30e4063413d8b2e04f43168a02827b0f841f18c9f083a1022059c3e107c6165c06580b3031e11140de813d1406069a0dec9372d61063e0c780b307c654bc49b975a831f0d7c06580b3031e0f841f1859708ca067c9449285250e410c93b928d027a125474e8dc925061e6c252866909ca10fa0d3c445193e560a0cfc2dd2be9063e1f083e3008a00146ed827482031074080413d86be049424f8ba9039a0b7403b81b3178a1032059c3e3016504960d088be8207168474940f98542170a065c0cb00de01149dc81a104ae5be2074cf4d0cb6095c5d740cb8242142c02297668193174c10f902b200e03ecaf285cb209a0acc2c78a2103f20964ab4879b2dca4dcc7b89040818b01641a740c1931e12a205dc04701f6040a059c5d30ada61ca04dc12115920ee2039c7250d2e0a44499970c8047008c6f883e300e5008e0119241019240da011c0c524aa490407480b11f6a008c05e80fb044a495481b85852ea200e474e8e7b23121e8c3cf806d103a1ee43d392572fde026c2fc8281031e62c4b92924107de1082011c0b300460f8c6f840238166184c5258023243902ce059921d01760314a4b9254817702cc90e804124ae02c47da89070f3e1e9c05d821f24aa026cc3780f8817702cc90e80b11f6a241c3cf87a70f364e3c7199257044a02ec9158a132dea48dc1f785d72d8e0f1428492528177452c059921d1c66010492b858b0b4a030491b80bb24b10306059921d120e1e6c9b9914b18120af47b8886b044a174c06585ed2ca202448f0839b31220492059c073018a196c011409ba4aa495c9158a6b01824902011d241018a4954323903701623ed409e96c1126e055cb318baf248202c47da8023008a03149b8893702ae3e5442780b30136495a059d241018a4954323802307c2186c0598775033d026e92080b11f6a008c02280c526e224dc0ab8f95109e4954323809b10f64f842fc92370db20f3c0cfc86d24a5026e1f780c90ede202440e809b1cfe108491b83cf24a614dc2838ca3189e14a4575413da482031492a8647077e40da062d24101623ed407d801d018a4874b008005008a04e41f09257206e494c32280391a36496209ccd5d04e9032e8a580b11f6a0964ab48f712dea48aa062c3911be102c6062903700ce3e140589189019649041f195172439032e03380c5044602c48c49037078e4874065922b07c262c42779236819702c48c49037078e487406280671f0a11bc1c940b1819649542e580b10b1e4962058c0c50162093481b802f03f61e844338023123a198c90892591e061a0c3719252818b40dc92b8df100e6031492040b1a06e019c7c282230162495c09c858b051248dc738819e8163019c7c280cb24aa02c41f183ca8163032c92a80670ba60214bdc8f85206e008c90e85912fda5d4491580b11ede462209cc0cb24aa174c920841f08290306060925681f339c491b40e987625b9a065c5bb00ce08b2060cdf10be201ce1ee80c080c3018410f80cb01d201cc1dd924880e70ee4009859526e2037415d885b0b1e24541ca87a110ce01cc07c84911f52051c8e040e980c20ee40748ec1244503a601e837b1d8246e407c921b0532487a065c41300c2006c2e985ad0432087c0108013019616549b8874f0846568c06a95f4819704ec07480cb01d20ee41918ec1034e426491187a102720aecb0c8f25243504ee7608fb1242e0c8c23d41399c660ee40a380e99d823ec2030c5d108ca004c9b889fa80bf174c10f8061038206c4adc813902761744074803500be07040d8820d12921a4409e81c30e161c5c35c413d861e22d209dc0e9036256e42e885d3043e087401a83b900c2017c0e080d1144208344a4813d0cee0b0418e813b073e343a09ec691043e06c40e085d101a2174c232805f043a16b40f881c30e1624fc36a95550ce6137c26d8143027a55f40de83b517820b4209cc0d1144103a60308b74806b087c10e80e91c3a12e410e821f01d216b4b918e1d0272163c0e38b5d000e013c8178035242d071e10e806101d238740618e4d205904e67dd923106462c2cbf640e9838e04e410f80e900be087410b823f027a12947dd8b0b207a153c918421780c208742d68f6124463c8ca7341c78272087c10b823f038d085e10e85ad243a090c7b08f231d81071e02f80e9027a08740dc81b1043e1c6c09c827100c2071c2d682171ec23c8c82b94e72435085e10e821f1ace06c40e080d10ba601842d682170be2119c00b888f0bc656e441f869506c6114ca6a84490b8e5a94618814318223074aa48c3284e3) (q (ReplayFast.packedGroup 6 0x4dac0e6819f03660774ab480e107c20f4c0928b2f04a65f541cd8ead0db9043e9a28ea32b7a1a9c3568029030600b41d18e7d0abe15842b3810f001607aca6480751ca62f242258256821f4d1475183a30ac239f4ade8ba90b36086c270819f031a131cab4810f13fa0454145410f80ea095c1298b9507d20b3c36e4029a68a00a47518491156e165c2b1840703060884016810f0f1201eca2f846100a61c4409a859b303657d209ac6ad27ae03041ee843729721c5c0c7410fa68a3a8c0148ab70ace158c248802d00ee043c06780cd01e61c8c25381c8821f4d1417c80291d46124455b85970ac2157c20386ad09920bdc9ee84390306088417180010b36043c38b8e530366078c0f5819f07de5fc4c0d86f5027a0c9c0ba815319e65204276410f8d5a618c0df4029a68a00b40cc802900b20be410d807b012f222c05340759b960d6c01b4029a68a08840cc8e95005a025c03a87110d2a04d430b8743043625ec0144097834e3a8c9a2822103323a540c182f7005a05b430b87410e86025c1f180c1019e033407986c5021e5f54484410f80ee24cc4cd8961172a386c6e4862281831e2406040978e82069c9a28ea30332060c110802d0b3606f40df801d012e043a0bad0c1219230942d083ad0b0a18fc2de410f946e1d4c20b810f038505b60d3819903064d14016870d02ea1bdc0b6859b038e335c41b819e838f4d140cc870d02ea1e2437b41c38cfe0afa0b6c16d0f1105d6348870d034e3a8c9a2822103323a540c1802d037a05b43c484630182570c0d783dd09fd030600e80c1086d05b617b80cf019a01dc07986c50d0e05dc0b681751c360d7a0dec199268a166c3a781bd037f335c16e41bd8e9e166c9a28199030600b400e80972be9069e75193450442066474a81832cce1a5434981a7312a0f841f1859b0e9e58bc204819e834f4d1411081992cce1a5447787370dee116c013873713924f5a0ccd345044215b20c7c13d298e386a0c1c183268a0bdc0c7862f001a4f0404286130735063e9a28ea3043618f4110803d00723f9c7f58fff0b4616142df88710f4a08847ff82bf055629c20c1d3450e7e088432c8ea307c661ca086c473021905c6480851e82af560c11341138d2e2592083c2f902030324bad40c7818e284206cd71315410326042838113ae222c064809301b20404ade803115f2003412c8a97190a2ebc5cc8bad02561ccca3b81310a3a143c57d4101ab7a003403380fb04362a5c6428baf17322eb49ac87332e161324227966681b353ac04940cb8e6e62dcaa14093952e3e04049984701b2024c0f1851d0362021444589d7019503a621d958d0bf9032eade84293162032a06cc09301a9032e06b8c851b96333a049c093010a222c10d80fb2b7a275c1c080cb190a5cca049c0851116086c07d8067012656f4a5789d712ae104c06780cb01b224cc4828dc9190a2e643998ddc81b30bbc26d86b6819700345d74093815a036412c8131019256f4042888b041e275c1c0895701d2220457c81070196500457c81072b7a024c08040cb843a032a049c0bd2272024c64283b8820300345e58ba1179e05c4268972481d356f400680fb00f2086c5d78c8507725ccc08380cf13322be2065c3b905d224c2064c08513ae2e0a063cb8104f22e2a059c00d19a101160af9578806f031c0028037016603a201bc0b3019200dc06584970f12031c00282870ada5734af38436806f032c0648495092e031c0228077063200dc1e081b10382186201bc1010196032424b8037018e055c00682e3000a02cc12b81132942372494c875d2535044e01b80c904361c3c44581010196125c49b80288203032c06480c700ee0c640068005016601140f48619019a095c5c240c9808a032406584650166031c002811302ae069c03b80cf0332095c05e806f0dfa127449b83dd02020d044fb84471b91055e063893702ad032606580c90e9e063a064c18f286202cc06586fd022601bc01b82e3018e0014022842f093a0f7421c81a104ae060c10d8af916da03240de82590b0a19046b8803d0f6e2f3c4c68bc6831f031c00280b3019611940c781a7086e04f4af341a780de3d3494692890c8600f40ff85592c1d063e209865b2be9044e0378037018e001405980cb08ca0114248821b031e1e240d381bf0cb6044a0dfc43730ee04f435041a7892201bc23281a705a206f6a18842f027a095c4bd8b6c834f104c32d8a44831f032c26f80cb006e031c03b831901661bf424884c900de1194022835f05ba0b441ee82571b7a0b52089d5f505a100de063800506ee00dc21881a7018e063c06580370922125c00280b330c61c2c089800d26965b0427e83f504aa2eba0d3c0b307d210c401bc0cb031e124424b80c7016601141af82dd02260f7403b8dbd006d044e037928d20861554945920d25064a1c36f8587056a201201bc0cb031e125c0d0800d017a01bc05986fd0922031c002810107d221b401b81a70c824a9c9499049022649fa0d3d2a9252a412c0899280831f031c00286b682034a8494f904724fa15fc3208478818f0404063804507ba10a4062807a820302cc09e40c9a54a412493f89b7253d031e065839d0166031c5c7818e818f040402280c70196032424b81a101661bf424883cf07a20f4c232835f094a225420e83b31266095c2bd80dd0cc6) (ReplayFast.packedGroup 6 0x31406c8976806b03d400a8011001e25cc0168043008e028c1968035044655a421b86af2b9900d607a800f008e00540088973014600b41968253032e06541308035039103d601880150022003c4b9802d0086011c116822705c60a9c07b8327068a06540cb876b04c20724359812916ae081c0e9810101ea27e45308a65021228d2080cc93191e344c60e40f5884e09e43f08c6d186a2b6422c8cd0814700b40238025049a028a01ac21d006200b41a281c106ae065c0ca81c9008608b425e803481d308b411185ad0431036653a8c371472004c14b804301b2075428184bd26b6484c1698a3081b3011c27095f9163103160218223001e08b42d68219014600b411a85d101260ffc53a8a39123a359c02387410c9e12f43bb40a3808608b400782230b5a0864016824f014603141338121040e1aca062c741008e004c33386f7097a1ddc5ab40a3801e010c11682230b5a0864a51802d049e17440498047002a004421b80a312fa0f945af84410a5a07542fe851f097a0e12051c71704ce028c0238011001e2d7c29686d7180a0d5c22986b28127024c06240c784720d8a062c0310241024e232800f008608b411185ad043200b402380150ba21514a2d8093097a04ec71b4093ae0e186c7a2402d812600b42e980e92eb5012e34b85d10c4d00b604980e1008608b4025811b08ca024c023802d002a0bdc06284c9018e08a4bad40c7844e080411682e315f2372c1ad8ec1018e3e4c4f840c79d823e4c7de926d142a284450f81411d265d5c2cf84e6818b010c11682f7044e0804171804b02362be42328093008e005407e80c501b2031c6e5835b1d8249a2063c2292cce031c34585cd02563b9a06cc043045a0b8c025811b0126137c06c81b52eb503666e5835b1b9e3dfc50b40c5810a036454895e70c1e0f3426f8a828097024c04280fd018a0b8c074804b024200c435086bd01ea036454a89f115262a6455195e703b619fc19b85f1087903d617b8b9916ea2ec439784c9066e395c0958b82809703a404980b7018a03a40498043001e089c07a804b020103d65b684cb207e15a40c040e9818a038e021801e818b024c06280e18192029a062c043045a024c05bc5d32eb5024e0428093012f1d0c481951f0c1a0c3438c409380860be411682230b5a174c0428047002a004400782190ba21d0caf295b9036609b4c5680e90c2e1d341a885ed08220e841f3407b88e63cf2020c0410072413a014cb97199d002e5468748800b00e483d400380f63a8c9a280030052002c0168005074658042b196ef0d12625404b80930b360fa4c6480b7079e067c26e8741294e152c3c4945f2e5902de1d185670ac202dc3a094a7083a4f043c4831b07b502de0a9819f016e006c0dd40b7838a266c3c44097807a00e47fe4093805a4d14751800b000600a403d8005012658041bb409387ba0e8c2b396010d12157cc4a96ef01c610a406780cd086201dc1de8e9b09c226a429c86d1043216d4049400580f63a8c9a280030052002c01684db092200143449895012e13e41f480b701c6033cade807703e2266403a8253027a030606680cf01c61ba418a876105ae1b1205bd6ef07d202dcaf39706816f10a406296b0812f000c01484db09be3a8c9a2807b00160014b7783dd0b3663240cf80972a86089204bc1bf081e02dcb5840059d46000c014849109b6137c03d9345001600b407d86a90d4600142ca821f09460f6400e93c10ba6027cab48053012e0f742f2859b1d1a390424f409780a603ec00e8595000a0fa406287d7033618c4720407b9d464d140018029001600b41f18e7d07c2166c3a7889d08025bbc204819f0e7e0b82001c4c900163a8c9a28003005a00f401c83b900f603ec6da8005003a174c0f080970b361d3c09c849f07c20f4c9cc83d1079e095c14591e1058e19147fe8b551459025e00283ef07c60f748008ff50b16175c1e4880b0f4a06dc0fc407b8016132435b4029807a3fea005d3450016086cade809700f60662005c0e10052030403d81831d464d1417c84372b9a002c03a80e784a6095c1ab8235014d0386014807b1d464d14110802d01c200743c4898f083a15b425440e1885200a603d802903063a8c9a28221005a166c24e83a30ada157c2b380e701c220dc1b081bf07a650346fe962e81cf086c2b6819f0a9a151c0d9826f014d038600e8348818301ec0148ea3005a12749dc407b83063a8c9a2802d01c201ec06083e107c639f42228a450b350306751934501c20be49e0802d00f61e24356810f0182049407a863301ce05e49eb8e1a81eb4d1475180e105f2043c06093c1083a00a401681af03de03d409384df0746158453e83db3096029a060d3451d46038417c810f005200b49e0801d083a0bc403d87890d4e086c0c1822105ee04d40f384e10182166cafa9569088a0c6c31a839d0e2e092424f40c1a68a3a8c01680e1278210740f382f90436060c7c580c12ad218c416384ca826b4d14751810f0c660c2c01e813481c34d14751802d2b7a01dc07083e3019e05b401889992faa0fca0b6d3451d4656f407083e3021e033406786ad04420bdc092825308ee04f601e8ea3026b0afc01c90011ffa1b7c1898fea824b27f41ad410f8dfa068412b807481c34d1475195bd00ee1a9c356821b0052060c17b802d0b365b0408784df09b6)))) (q (q (ReplayFast.packedGroup 6 0x10c006841300323e5c30582e32a260684ac18073135e3744014816b0d3e0854372401980ca021c30080530086091400c865302334d8c053401980a6010cacc80650ba6197c00c800d0232347209ac99507c9014e032862f0086021c018800d003a0b8c3058f9700a6104c00d82f9079a132409a8211085600a209ac62f0ba6003413781570711014ec5c80648087184c032401b80ca006c4d7820f08f9006e17c80650ba6016410d800d003a006400d80870c02182c09a8053273e184c12382f70272259c681862b00861cfc09d816b1806235c33b862d0c9a1eea09dc03b052e16c209cc0650c161804006801d0ba61cfc6a8413580ca0f8c3098dd8810f01943098086823362e439f82f71581021e032860f05f20464032864d0ba630e403281190c9a194c09a86170d7a0b8c2f88086826b04d4032800d003a182c4b341358c02019208ccdd900cb046417c8064824b120ca1d4119803e01b409280cd019e01e41ef8add026a56f430c813903ea1ba44998813037205cc08c829d06a6210430e41398b621f0c01d840312c104d6092806d00622b741ef8575003e01dc03c895d019a142c4cd863b1025049e7fb911d303e42ca092c06d005a0352032c0652eb5046e0e786ef1b1d04465d68bb1152e5cac5d540178c5256e40d99897003a04442b485710c0e180400b85f682231d0c3a6410f87b210d2086c2eb0cfe569c3ef887f0fc61e2c3978515125e06444e886bf13e50426348867881ff00341b38b0e81ef002ca9840f58f1208ca02acaef18322c6c5208c5712d61892013c785091e009c224805480bf0aa4159805e816302c4071d31905724a12063c455022102c69428fd526264c64088930900664032008ccdd00210116197804481570cec17e4027804e0b6204bd46f1e4d01ce1af816880ab255c4e74043803a01cc02182e30442086cac1805500b2077c0be80310a922b3c04b875b2a26180430584f512ce18ac042842b0d762e5c20985c8812f3e5c2a94073892e39f202fc09d00e20a8c154404b82fa002c1db403b86aa00c41a940358b1e162c992402d843656f442b80a6804b05240128147016100960a28148802b28d4009c263149d00463a78120801f00ec42e400b802600b4012800f008e002c19683f11085002e005802d00963b7402f400b805a094c12b8025001600540088739068e141405540258096003c0168047004a00d402f80732ad200b476e804700221cdc55f407380be0834005405f814e012e00782f50015004e063800f808608b42e9800b002a00d40258697001e1d040908ecd09be15da007c02d0096181c016800f0022004c00a800b0086088c116804b08ce16b42e98073049e17c401a820d008e03f44bb805f1db6025ca62834d2b720ce409081cb2f3a1194049857301c6298c5268f4f1409038e76089ee81273354532827717f1017e10680150026003c0b3805f1aad01ce106824d0bc65a0c36a81670642017e0dc87248097010c11685d3006a00b41298257008608b411185ad001600542e8805f0bce08f418f804b06ad017e021822d001600b4111820d0022094c2e9801523c2092c72080730e4a0484510847300bd002e049802d008e2b3c02180e300161d04bb0802d001e094c1b484a1006a048426f80a71dba3a5437a40e3812600b402380150ba617442e586a5004a00d438f8121012600b402385d301ee0a9c01286a500165d8400a8e1b05fe2a1436a89770cf211341f584f707d9024e00587412ec200b40218015002600440078223045a16b42e985d1043200d40ad81210126137c76e86070e99031e0238acf0059028e28894aa8017002c071802d008e0be405185d3043a00940539569086e0fb2051c00b005a011c1b5800b05f2029c007804306d2089c005802d008e08d405188ff004a0a9c2cc80c71c35028e0168043001e0da447f80348017010c11685d3001e088c2d68219005a011c005954129fe08d4258825301fe028c21b95f508ca12f471b400b808608b42e9800f044616b410c8013052e002c20980d52bea050ca51822f01ea29d2005c013052e010c11685d3006a003c11185ad043200b4023800b045e094ca51831701fe10dc08485b3021a030c810904f05423932086cfab1f8e0a847608ae91fad042621b810d1f563e0c0848fb2821b0434827905d0b225fb2086d7510b2248648e98109854222a2005c043045a174c00782230b5a086401680470016094ca51831701fe10dc8c890171f4a465c2c8810181865fb207fc0d501320e02005c02d008608b42e8800f044616b410c82611292031c00982970ba600d4023801501ea095caf28a75178230dc0908465165a0f7c07f813f001503d6021822d0ba20054016823912ce088c0638d670ba600d42d6804701fa0c9c12683572b721d0c0e5861712ea0fac1e1810101ea04244ea813f136904260848c1b060e3142084c7d51832305c0ae8c14820303d458e8b0d162e04fc18340f58ae6043206cc12b011900d60168043008e03a406c80c5006903a60d28fd081b30bdc0218223041a00b47e880a6818b22040534035802a00440078973008e00d406280a307d9031601880150022003c4b9802d0086011c12b824f054e178c23380e9018a08b201ac031002a00440078973005a010c02380f5006a095c12782a70bc6119c07480c5846a) (q (ReplayFast.packedGroup 6 0x1e5ca088007051e17548d482fb12fd014e23886df00a6208c7ab80330e963e0a029c6df08e200e4c3489811eae1e6c15587f51042238c1f784051b4e476a028c04f1306006498b8c2326124c4c0638790809f260c00c8041008e03b410483a5262a458c98493170b02168c075811d09fa4c4c0bd90790dbe157401c92ef0c92469c1848498809b004c02082248093163c22881fc8083107c07a8223130600f4110801f003a011c00c8e1d0b2a172c17c883f01d6029c05b840b1e3204544bc83db07d100f670e805d05f255a4053402d8016135a009c0410092486435780410092486410e803d002616ac01695692f8209bc18b823522aa013c7e3804d04b20064a098e5b0f364dcc10282bd0f42219c95f92bd256e60a4b0191d30a7e4ae2024c01300820b8c087803d005a0154a518237002601040278fc705c601440448e5b0f36208425292bf00922fd402980ed01de474c95a961508e24ae2029c2e300a200f40168055294608dc009804917ea037402092bf0566013c87b8053287a0e5495a877f010d01260098041007a013c005804880ab004c17198b100a3004c020803d0446013e3bd96f4807b013c01e8057146a0904020404f88fa4862020c02d0d1a004c0168041009e3d9400c9219062e0934933861b046a0abc1b78c8101d23072027c04f00320fb2027c02d0082004c95d904f062e096490c827d06de499c126890b257901061f6801924324aec0098057045a089402c963b057a01041b6904f2b063a7487b87a1056204ca020c0192432015c510803d85664afa009c02d071a013c00982f92431004e1718013255600b401e92bb0b4206b419f8225168a597c07c91d2807b0b8c02092ab043e45542d280512bca022410f915505c60df40168fd1069a015c19f803d01ea43da01ec2b1007a015468f827704b60eaa027c013014d010602092bd25563f1c2c58101209d010602085d325563f1c027801300ae007400c846724324afc11180330122022415985ad0f461e843b1876f10ce3a4495b86a90d4619ac2bd86630d0a1194827801924323f1c01680c3022e2f0cba8974f00a601f48c8817b0016047c1fb84d88083046c95d8fc725563d942954013a09e004c00c92bd04b24aacc34879b26e63dc48aa821d04364aec7b2852b1f8d004e955804100ee486402080130082413c12c836d011207ec3cd879f26e61ee47b8827b22aa030c10f8fc68027413c12c8057011207ec3cd93731ee2455410f820d00263f1a044c58f257d004e02780c300265faa03bd2ab02064aea02bc0d501f64aec020805702064aaa02bc13900ae035402080fb2576225c3cf87b9001a02f412c815504260e0495e405781aa010407d92bb112e1e7c3dc80bd00323d9413f402d812e022401692bd003208b403b805725764aac2d080411d25015e005805703e202142db95432dca07140768b490192560a04bc089005a4af400c921921ee0ac45ba408980ee033495e858b012e4644044821d2432087c7e380910f3e1e9c2e98baf1c5e107c5b6837d16d64ae42899770819b01dc2d685d303e203344b483e4819b02143028726812f022409a409182964afa044c077041a032410f8fc7043a486482780c3124d01de042915500ee024412c956904d609bc0d981c1016a022404b80190442504c7e3804d0066347c2d2945b2555025eab4825900f200748aa921904465bd49558f710f5a4dcc3df879b01be43dc00580d9105a474c14692b4812301dc03c85d30bed01e607d819280ef00b409692bc805b17c495d865b2db9000e01680fb2b7a000c06696ef0ea900b6001802c80eb0b2cad34003819e56e407081f30006033c06680f3126608dc05380cf2b71000e07d80030d6e086cade800301f633f4053400381220f7403c81f300ee10a403680cd019e03ec09e8003073a0d2c4cd80752b7a086c060809701cd0306ade80e080eb03ec048806d07ba000c1a581f300ee01e44cd839d1b7a56f426d809f0d12030403a81090926029a001c0cf019a01e4214813d01220f74218806d03e64dc4270856305e201f421884e11ca256f403c80cd019e03ec32e8abd000603fc61290c1219216845fd40ff817a03fc0d1852f054a2d620a0c83f05ee1982048c07700f2033406780fb012104f63be8698812310a403681f307d604f404883f50d9e13cc36985330b32124a09ec42907d602441fa802b01e60b0a09dc9d7014d04e6ade80a6825b006411241259682281413c8b2a823700641164119846a1b5a06cc0ed09ae1cd444c4087a876049495f848521ed01ce7ed89e91fb101966488419149d014e7e3814521ed010ebb78b392ec25dbc569811b14b6014c65e812109e232fc17c83b908362b4c13b8bef035a554c0968065099e624c42a88530f0250140a8832701865d0c0c5815f008653fc1a18bbe80cb31c41738c4080a75d8465e81ad14b65dbc029833f174d014e0908b39064e32fc34a874300a60bd44ac8c632796132416f8283312621443e78c77060a1af430b863904ee2fba029cad3008630b46338ad3020a0c9c022c2e701b1010e6098c5d020a0b9c17c83b880770a143e9892a805319b402f401b82be0bac0e8833502560a1416583730e021c0c2b280448033019400c80431bb1006602980650ca6021c08c801900860be401d401980ca006c1ef80870062) (ReplayFast.packedGroup 6 0xac01980a6804f14f42b788b0804b10c400b80230852001c139851e800f005c01183e30862001c5e68025002e008c218802f095500960128431004e2b5a019cd5d295d009e0eb835d004a005c1ee83e3085210c4001800d136633446598c6b0e6618847a2802f19a6331434780270fba600c2b796ce804f02a40458c7d0d8252dc665402588620f8c00b8023000e009c5e68003082600bc0628024805f001c1ee83e30852226c0178253124500be35b95551aba17bc4bb4027800e005c01183dd07c610c400184ab158e1a5401184d1133a32241cf8f45140e3bc43b984951e6200ba003c01700460f8c218800303e600ac00384ab158e1344644839f1e8a5bacb86856f2aca3bc455a8439017d001e0158007014e005c01183e30862000c2098259015a5b5c0138dd10262095c19380a31511009e21880ad00065b5cb8681f3002e0f8c2148413073e0e740648239046e00943c2802731621312012c02311623d1429e84e8800f00ac11781f3002e008c00383dd07c610c40018413017a1344053825902625bac2b780c9046a009427d8f4508d9009601184952c060eec1dc8ab1028e00943b68fb6805700ac053402f9ab60ee2015c4310166323c00180ad01a2072cb7584312dae08bc00b83dd175a2cfc11a8e0718fa52a41958a251995005e00b98970979005ec4b8011013204ea008c0030459001e008800700065f82008c3e3000e0b8c00197b9013e10a40088003000e0b8cbdc83dd2dd616542e58775002e0f8c21880bd0ae64cfc7f082ad25cd005eb75856f1eb24daa003c00307c6007c7dc903b24c610a405e800724c2163c00b97ed245d005e2148011b16201e2003c02f0b02122422e914f316248ba002c8811db900060008013008e001424b93b90022001c00980010022001424b804708ea4ee41f4801700564c9498e88fd03121e8412f87d901020cf48d682fb04ae5142015c005092e011c23a8047092e4ee400b8e1d053e52fc2ad8202802f387483f808f134900460028497008e11d49dc8e1d00224a2c7a689a48023001424b804727724a2c94686df250d001600886b70022001405d822280230064008800508ca125400b800700561bf432d8033264627949924033800e00dc01980350572261a01bc58505726152019d32326363384986402b800a00442328495002e006411080b1007a00cc01b8073006a00aa01bd16b13d245a2019c17f263e27a498e402b8066396c3cd802b0fea4c446d092de80570ae44f48f57261d005e00c80371f7e4a14946928b22a64a1c94185870dbe19a400b803d1cb60e0c9384017a51a4a243408b68802300140238f5926e215f42b18011006e3efc8a99289097600cc15e983b26be2b92008c0471eb2005c4c180110246431428f40178032038c98c93170dc244cc4d2400782fe0e62002c005043a006432d821b003e0be412b975a800b0104389849506be011c0d68d5d2aaa1d3c35b884101760e2c20f970f186e2884219820f1c2203b4161813f007100060098001000e005c0158465092a001498c93090cd2008c83c82b313b900ae00b80070081005e0038e1d092e0ff41164007808e006410d80171c3a125c09096250c7629f432d80d50056001c02d402b8032094cbb7975a802f0874002801904363f5498b93150afe44cc72d837f0f3a155c9bf93d4800b00ac4c1804701d601240268005032e55f434d84c905f2050446080a6800b011c26480170056001402780eb099a08747848e95003e0be470d975b014e08d4192404fa8de0874b33404d808e00ac4c18049009a011c58f8422809b16dc0318047000a005c0158983009213240f881972afa034c81f821d0cb615b417c87db2eb5012626481f1024259bc0918d692d6618ec02485b7218a502c81f4049899205c2015c02b099201060238db50d6d00ae0158063092a132402386b70846516c1e9838e8057132435b8495002e13240f880470b2a16b40208195032e5accabe8f190d3600ac0188049131604546e4404980f65f9c01c40418b5a165424a801703e2011c266804101d63c62020c495099207c401c98c7013e15ca01cc051263d005e26480190d6e260c01c85d30b2e0064199801709c500e62d6801903e2011c00b897d1aba555405385b50212083c26b40058436132410f86b68003004c020800509921adc000916b13064584235898322c219a400c91690082459c8b28f1f0c821712000c049009e260c026858509920104023865b044e031c000864100a607d407b8ee502f615244b9907f00fa00e474e87a30ede025407a405388ae0aac8f940018b462ebc2df81ff10d221c4000803926e61e9410581f9057a0aac234902080a3031c8f782ab08ad013e0268041053d013626480410099012626480410092013600c86b680930104991932120fa61a43d0886713064c3423586691e3e4c6a002c013000a4c6424b8041279e0a7a002c013009a0104023804f00a2125c0908123000a18ea003c40504ca0d142214005892e04844c18019000a4c3c98e91f320fe11c41558039009100162c7817b130600148b0930d23d641dc98582ab007261a412f879b2e9e346c003937304ee4e32002c047092e048c06e8d6907d200148a1900b22ca0aac01c84711875001633483870b1e05ec029931b20f647bc00285a330d20aac3cd825f01b6))) (q (ReplayFast.packedGroup 6 0x6c526832914c61ccc00e820d05ee0394aa88005044a04a411182eb0ba2019c2a8874c80370db465b975b025e00740ed8279006a00b400d8329004a08bc11c802b041a0bdc0729551000a0894094801104460bac2e88cd500ce1d34397855080570db463682e5005200ac66a4029850a0b9419483032bfd00961b68cb7005a006c194827903b604bc12c94a3176e32d463680a505ca0a140128b410062335436195ff2bee1f843f187dd17fe1f1c40887cf0e0e55ecbbb800500525fda016c27906da32dcbad812f005a094419b8cd4805700c4015403580160db465b8a632eb604bc01a80ed118210cc38e80372aee00b4a808335024900de17b8540806b04bc01a820d058900d61b68a63025e5d6c65b8037005a006c07e81db04b231b41728285006a06a40af8163168200c466a80052bfe1f843ee87810f8e1f3c0a797f72eee01a40358230806f0c9c19481f718fd00d61b68cb718da0b94531802d003600d4017800519aa04ac03a403586da32dc63682e514c646dc07a901d01863ea2016c36d2eb609e40ed812f046a0c5c0168125176e31b401a8ccd02ee04647068cb727ba0a0c66a82e50e5e0dcc3f087c72ace331c18e8005021a2d5a01ac36d005a04940b082792eb600d41a38cb719aa14348d88004806b0db409784b12eb500b6097836d2eb60d14a8085af169602d401695fa806729940188a04805f00c40038019001e5d6c05397fd05c600ae012812480535cec013c7b507f50046003800f0062049465b975b014e0044171801905ee5ff4012c005003f004c00d80090256277c62f401b98ea09e463f4013948e293c00d8a4c80230044003800f196e5d6c0538223045a083415b805f068e0a5c25e80608023001c0078cb72eb6029c00982510e6e007400885d102c90046b9e96ef0021004e003800f0062049465b975b014e006417b87892ffa08840028297219230943208c9118fe006c63640118e6e00a2007c007014e174c317800f1a922dd45cc80a70c5e174c6ec96ed08262ee41e68019044a13241068b8305ca30e4667400f8c26001c5dc80a6800f001c0078d31064e0be4bb7976105da1d1c2e980111bb22a5c5d68b8315f23b0c0f28bb116ea104c2f8872d195620bc0888ba702b23722008c007001e0be43a383790c26174cc3b80ae801f174c5a24007803e004400780072ec25dbc5308c6b00262cfc09582e7001231f200fc0072ec230ca008c0072aa60bcc1be801080270044a7f8bac801f001cbb08ad680130414197808c800f004c5ba801315660be4af295b903965dbc00485312bea001c479833f185628d46088b112aa630dc052815f1816003ca82401385f25794bb7801311e60cfc00f8ad913f22b0c5448f5d15b5007e00980072aa60be4af2833f11e65dbc00485312bea10dc00f8b2116822cdc5928b4305ce188439882850d861f2c8de8e131675007e00980072aa60be4af2833f11e6002429895f5086e007c637878718b5007e08282f92ede0b9c1dc804b00f5004eadc81b303625dbc00485312bea02142fb8baf152e2be4aa9826f0e622e0cc5880d7105d002600485f716ea2ebc54b858317062abc24f8bad020e1cc4bb7874315f220bc264844f0d69002600385832a820024bb0899311e629846198ad7103631ac63e8b3f06620112004c007294608bcaa085310026002414a8ac3132623cc544823b15b5004e2988143132623cc7864009800e528c1179569040255042c18009148e293409582e7050a0b244c988f30f8a281453287d129f5002600385832a8255a41008009294608e405c801d13260be4479801310aa1e043e3801f18de2c847ae8c5a803f1d0c09582e712525fdc16695bf00860a1435a84db18f1004e29894273126020c2b984c92f3a007a004cc6d18fe5dbc47983a91681001e00388f30125001e00397610021001e17c872d302e07643738fd10012041428995e5067e001c52887872b9622f414186452a3e31b2008ccd1159a2982004ca05168209dc584400798fe293413b8be0800b2b1c56c827913f1000600180d50006292c00080bd01f6001400c806d024e001c83e924523560ac445440078006292c000859b112e000c52580fb0002004c002806d07c2165c00c859b0f361e8c9c7876f001241ec83490172c5a139483b8ab70d6d001607d80031496000405e800520fe4c8488f8e7b030a4c72002c0031496000407d80050b36588444b4005800602f483e931b00fe4472001c007018256f40088003000a04e2010c357178201ba00fc9770d6d001e00382e30022000c01040179c863072003c0c12b2e001cade80170182565c008800308260094193801f01365c6c2648f44804b004437e4021af72027a00bc4310062005c012800780222df439b800708522afcb348021163e0dd2012c121007e0ee2008c01101320e0400c9897014d004600c8010804718e4a6b4007800e008c02381df00065c34218800707c60f74011834b09c23a6c691855f0852265c2fa83bd2dae4ec2011c023000e000c01286af0bb1009600383e300060094bdc809f0335008e12e8a5503e6001c0118025013216540a685ad00f1008e001903303e6008c012c0030bb1008e00380992b7a10ec1ab40178006007a003c003003e625c00b802307c610a421880030826001c1398137095600947a284e9004e) (q (ReplayFast.packedGroup 5 0x160078013000e004462f975b003608040058c7500120b8c00c8cb7000a0a1401797f7192629fc3e287d104565dda004c0070026002c63a801118be293c002812b002a049465b84bd0011005600380130062324c00b8c8f002a004400d8201001631d436187410062324c3958c5f040e0d946458c87097a1c2200bc0070026002c63a80311926293c00280a700360844100801118be5d6c00a801d083632dc53f84bd050a00ec0f697f7191a2d5c3e297a10fa214b48e1807112fa5ddc8e2867d1231002e003975b014e08d400d820f04220044009801f003212f401080170772002cac1811d01da119c0b74021846a0d140b595010dca067200fc007014e007cbad401b800e5d6c05380210032006c00fc23504a5006e00a80070026004400d8cb7004200bc649872b000a006417180a72ad2321c310806518be31d400f82850d862cac3e58c8b1c260094b61843723e247ca012c011000e029cab4801300420b8c63a8015196e00bc649872b18be321c31086c30f96322c709828516ae19fc0384021844a006e00380a72eb625e400e89770d22174400995690022317c65b801b0016130463a9577050a008425e80070026321c03291bd086e1d041cb8a4b2371008600980070022317c1428015190e1884171802f00e2324c33f872b0d862d5c3e5889b1915006e0038cb7014e5d6c4bc801d12ee00540099569190e18840088c5f004a0b8c017800519261cac0108e430216006c5ab8c7511361b0c3e58c8a80430054003801319261cac65b80a72ad2321c032975b013a19fc5ab889b1916278464796c32da600840d9823504d1009600880070026009425e80170771009600380a72eb625e400e8977002655a400a80310036324c63a872b0d86001c65b80150026321c310801118be001425e83b90f96042c645889b16ad0046003975b014e007410683d7176e1a5c17b80e505b6044c11a95472f1e06e4078800b1ace32dc00882b70cde0d5a00dc2351e72606200ac013000e3242009c36d000a0db465b801b004a5d6c0978013046a2edc00a825114ca57fc3f188110f161f843e38a472a82009c14185af023204940558a5e804f298c52c8621062e0964ab397f714ba0804b9d8269014207041fc88f92be9004e00d802514c60db465b812f04b22934194801329462edc52c8a47002a1884142980300521f843f187dd0f8e20443e797732af6001409597f705965cec0d58026804b0db40eb80048027006c1b68cb7045e0094009800480530db465b82850652006c5318029300629943ee80310f9e0c040924013948e29341b681d7002600a40194025825e0db4bad8239196e) (ReplayFast.packedGroup 2 0x2800111d2029c12e80c8800300140018007014e0004004821b01a9000605680032ad23d6c0004009800a001c05380ad2ea6001400380a70192000ca65800906ae0004ad1841f019655a2000c0010006061a004c001015a000c00680232ea6067c06a4007ab7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37678 : (runProg 6 (evenMask 217) (s37678,get4 s37678 0) p37678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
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
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [40, 53] [30] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h24 h36 h70 h76 h82 h84 h88 h90 h100 h102 h110 h122 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R Z6899 u70 70),(R u1 Z3 1)⟩,⟨Z917,(R Z4754 u90 90),(R Z7628 u110 110),Z917⟩,⟨Z2009,Z5496,Z2009,Z2009⟩,⟨(R u102 Z2782 102),Z6256,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R (R Z7021 u70 70) u122 122),(R u1 Z200 1)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),Z4902,Z7710,(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨Z2150,(R (R Z5671 u36 36) u100 100),Z2150,Z2150⟩,⟨(R Z2986 u60 60),Z6472,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z462,(R (R Z4150 u36 36) u100 100),(R Z7136 u122 122),Z462⟩,⟨Z1468,(R Z5085 u22 22),(R Z7812 u110 110),Z1468⟩,⟨Z2347,Z5853,Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R Z6616 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z686,Z4456,(R Z7422 u122 122),Z686⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5341 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6066 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,(R Z6721 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3697,(R Z6964 u70 70),(R u65 Z28 65)⟩,⟨(R u84 Z1016 84),(R Z4799 u90 90),Z7650,(R u84 Z1016 84)⟩,⟨(R Z2054 u38 38),(R Z5536 u90 90),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2814 63),(R Z6292 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,Z3879,Z7060,Z300⟩,⟨(R u18 Z1290 18),(R (R Z4949 u22 22) u76 76),(R Z7728 u110 110),(R u18 Z1290 18)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5743,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u127 Z3063 127),Z6535,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4270 u22 22),(R Z7157 u122 122),(R (R Z508 u76 76) u90 90)⟩,⟨Z1496,(R (R Z5117 u36 36) u100 100),Z7830,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5960,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6639 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4538,Z7465,(R (R Z722 u70 70) u110 110)⟩,⟨(R u102 Z1757 102),(R Z5370 u22 22),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2597 49),(R (R Z6088 u70 70) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,(R Z6747 u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3739,(R Z6983 u70 70),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1064,(R Z4823 u90 90),Z7668,Z1064⟩,⟨Z2105,(R Z5566 u90 90),Z2105,Z2105⟩,⟨(R u24 Z2872 24),Z6344,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 Z359 24),Z4002,Z7098,(R u24 Z359 24)⟩,⟨Z1349,(R Z4987 u76 76),Z7754,Z1349⟩,⟨Z2237,(R (R Z5773 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u63 Z3127 63),Z6560,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z574,(R Z4312 u22 22),Z7320,Z574⟩,⟨Z1529,(R (R Z5154 u36 36) u100 100),(R Z7852 u122 122),Z1529⟩,⟨Z2479,Z6002,Z2479,Z2479⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6667,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4634,Z7573,(R u79 Z751 79)⟩,⟨Z1817,(R Z5403 u22 22),Z1817,Z1817⟩,⟨(R (R Z2670 u20 20) u36 36),Z6124,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3560,Z6834,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R (R Z7005 u70 70) u110 110),(R u65 Z129 65)⟩,⟨Z1167,(R (R Z4864 u36 36) u100 100),Z7685,Z1167⟩,⟨Z2134,Z5603,Z2134,Z2134⟩,⟨(R Z2911 u88 88),(R Z6436 u110 110),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4060 u22 22) u76 76),Z7116,(R u1 Z415 1)⟩,⟨Z1393,(R Z5038 u76 76),(R Z7783 u110 110),Z1393⟩,⟨(R (R Z2290 u76 76) u100 100),Z5823,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3195,(R Z6588 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),(R Z4398 u90 90),Z7377,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5314 u22 22),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6028 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,(R Z6694 u110 110),Z3353,Z3353⟩⟩,⟨⟨Z784,Z4698,Z7607,Z784⟩,⟨(R u102 Z1956 102),(R (R Z5444 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2732 113),(R Z6156 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,(R Z6879 u110 110),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R Z6924 u70 70),(R u1 Z9 1)⟩,⟨(R (R Z940 u17 17) u20 20),Z4764,(R Z7632 u122 122),(R (R Z940 u17 17) u20 20)⟩,⟨Z2024,Z5507,Z2024,Z2024⟩,⟨Z2790,Z6266,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z232 65),Z3845,(R (R Z7026 u70 70) u122 122),(R u65 Z232 65)⟩,⟨Z1248,(R (R (R Z4911 u36 36) u76 76) u100 100),Z7715,Z1248⟩,⟨Z2154,(R (R Z5710 u36 36) u100 100),Z2154,Z2154⟩,⟨(R Z2991 u60 60),Z6488,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z474,Z4168,(R Z7141 u110 110),Z474⟩,⟨Z1478,(R (R Z5092 u36 36) u100 100),Z7818,Z1478⟩,⟨Z2354,Z5863,Z2354,Z2354⟩,⟨(R u63 Z3247 63),Z6622,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z691,(R (R Z4476 u36 36) u100 100),Z7429,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5348 u22 22),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6071 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3454,Z6733,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3704,(R (R Z6970 u70 70) u122 122),(R u65 Z32 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4806,Z7654,(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u102 Z2060 102),(R Z5541 u90 90),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2834 127),Z6310,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3883,Z7066,(R u79 Z328 79)⟩,⟨(R u18 Z1296 18),(R Z4958 u76 76),(R Z7732 u122 122),(R u18 Z1296 18)⟩,⟨Z2203,Z5749,Z2203,Z2203⟩,⟨(R u124 Z3114 124),Z6540,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z512,(R Z4284 u22 22),Z7161,Z512⟩,⟨Z1501,Z5137,Z7835,Z1501⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5972,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,Z6646,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4562 u36 36) u100 100),(R Z7470 u110 110),(R u15 Z731 15)⟩,⟨(R Z1786 u36 36),(R (R (R Z5376 u22 22) u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2622 113),(R Z6094 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,Z6806,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3746,(R Z6989 u70 70),(R (R Z87 u70 70) u82 82)⟩,⟨Z1074,Z4834,(R Z7672 u122 122),Z1074⟩,⟨Z2112,(R Z5571 u90 90),Z2112,Z2112⟩,⟨Z2880,Z6410,Z2880,Z2880⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4012 u36 36) u100 100),Z7104,(R u24 Z369 24)⟩,⟨Z1362,(R Z5005 u76 76),(R Z7759 u110 110),Z1362⟩,⟨Z2242,(R (R Z5778 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u127 Z3152 127),(R Z6566 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z581,(R (R Z4332 u36 36) u100 100),Z7336,Z581⟩,⟨Z1536,Z5169,Z1536,Z1536⟩,⟨(R Z2503 u110 110),Z6008,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3300 127),(R Z6672 u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4650,Z7578,(R u79 Z757 79)⟩,⟨(R Z1894 u38 38),(R Z5411 u22 22),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u84 Z2680 84),Z6134,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3578,Z6842,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z146,Z3793,(R Z7009 u70 70),Z146⟩,⟨(R Z1176 u88 88),Z4877,Z7692,(R Z1176 u88 88)⟩,⟨Z2138,(R (R Z5611 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u49 Z2920 49),Z6444,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4096 u76 76),Z7120,(R u65 Z434 65)⟩,⟨Z1400,(R Z5047 u76 76),(R (R Z7793 u110 110) u122 122),Z1400⟩,⟨Z2304,Z5829,Z2304,Z2304⟩,⟨Z3200,Z6595,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),(R Z4410 u90 90),Z7381,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5320 u22 22),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6038 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3373,(R (R Z6700 u110 110) u122 122),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z792 79),Z4712,(R Z7611 u122 122),(R u79 Z792 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),Z5460,(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R u113 Z2743 113),Z6162,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,(R Z6886 u70 70),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R (R Z6931 u70 70) u122 122),(R u65 Z20 65)⟩,⟨(R u84 Z950 84),(R Z4786 u22 22),Z7638,(R u84 Z950 84)⟩,⟨Z2029,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2029,Z2029⟩,⟨Z2794,Z6276,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R (R Z7031 u70 70) u110 110),(R u65 Z239 65)⟩,⟨Z1273,(R (R Z4937 u22 22) u76 76),(R Z7719 u110 110),Z1273⟩,⟨Z2164,(R (R Z5714 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6494,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z482,Z4180,(R Z7148 u110 110),Z482⟩,⟨Z1482,(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z7822 u122 122),Z1482⟩,⟨Z2361,Z5914,Z2361,Z2361⟩,⟨(R u127 Z3251 127),(R Z6628 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z696,Z4496,Z7446,Z696⟩,⟨Z1712,(R (R (R Z5353 u22 22) u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6076 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3462,Z6738,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R Z6974 u70 70),(R u1 Z37 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4814 u90 90),(R Z7659 u122 122),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u102 Z2071 102),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2846 127),Z6316,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3978,Z7074,(R u79 Z340 79)⟩,⟨(R u18 Z1302 18),(R (R Z4968 u76 76) u90 90),(R Z7740 u122 122),(R u18 Z1302 18)⟩,⟨Z2214,(R (R Z5763 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u124 (R Z3118 u122 122) 124),Z6547,(R u124 (R Z3118 u122 122) 124),(R u124 (R Z3118 u122 122) 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4292 u22 22),(R Z7166 u122 122),(R u15 Z531 15)⟩,⟨Z1507,Z5144,(R Z7841 u122 122),Z1507⟩,⟨Z2454,Z5990,Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R Z6652 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4572 u36 36) u100 100),(R Z7479 u110 110),(R u79 Z743 79)⟩,⟨Z1791,(R (R (R Z5381 u22 22) u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2633 113),(R (R Z6099 u70 70) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,Z6819,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R Z6995 u70 70),(R u1 Z104 1)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4852,(R Z7677 u122 122),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2119,(R Z5580 u90 90),Z2119,Z2119⟩,⟨Z2897,Z6418,Z2897,Z2897⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4026,Z7108,(R (R Z400 u70 70) u88 88)⟩,⟨Z1370,(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z7767 u122 122),Z1370⟩,⟨Z2255,(R (R Z5783 u36 36) u100 100),Z2255,Z2255⟩,⟨(R u127 Z3163 127),Z6571,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z587,Z4368,(R Z7342 u122 122),Z587⟩,⟨Z1546,Z5177,Z1546,Z1546⟩,⟨(R u49 Z2510 49),(R Z6016 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,Z6683,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z761 15),Z4672,Z7588,(R u15 Z761 15)⟩,⟨(R u102 Z1900 102),(R Z5419 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u124 (R u84 Z2688 84) 124),Z6142,(R u124 (R u84 Z2688 84) 124),(R u124 (R u84 Z2688 84) 124)⟩,⟨Z3591,(R Z6862 u122 122),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3800,(R Z7013 u70 70),(R (R Z165 u20 20) u36 36)⟩,⟨Z1181,Z4885,Z7698,Z1181⟩,⟨Z2142,Z5632,Z2142,Z2142⟩,⟨(R u113 Z2953 113),Z6454,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4119 u76 76),Z7125,(R u65 Z446 65)⟩,⟨(R (R Z1420 u20 20) u60 60),(R Z5053 u76 76),(R Z7799 u110 110),(R (R Z1420 u20 20) u60 60)⟩,⟨Z2319,Z5838,Z2319,Z2319⟩,⟨Z3212,Z6602,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z657 79),(R Z4420 u90 90),(R Z7387 u122 122),(R u79 Z657 79)⟩,⟨(R u24 Z1623 24),(R (R Z5328 u22 22) u90 90),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2534 113),(R Z6050 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,(R Z6706 u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4735 u22 22) u76 76),Z7615,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1978,(R (R Z5467 u36 36) u100 100),Z1978,Z1978⟩,⟨Z2753,(R Z6167 u122 122),Z2753,Z2753⟩,⟨Z3639,(R Z6891 u70 70),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R Z6943 u70 70),(R u65 Z24 65)⟩,⟨Z969,(R Z4791 u22 22),Z7645,Z969⟩,⟨Z2040,(R Z5529 u90 90),Z2040,Z2040⟩,⟨(R u102 Z2798 102),Z6286,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3873,(R (R Z7035 u70 70) u122 122),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1283 u90 90),(R (R Z4945 u22 22) u76 76),Z7724,(R Z1283 u90 90)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5734,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u127 Z3056 127),(R Z6519 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z492,(R (R Z4260 u22 22) u90 90),Z7153,Z492⟩,⟨Z1492,(R Z5111 u90 90),(R Z7826 u122 122),Z1492⟩,⟨(R Z2370 u38 38),(R Z5955 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3255 127),Z6632,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z718 u70 70),Z4510,(R Z7460 u122 122),(R Z718 u70 70)⟩,⟨(R Z1736 u36 36),(R (R (R Z5363 u22 22) u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6083 u70 70),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3472,Z6742,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3729,(R (R Z6978 u70 70) u110 110),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1053,(R Z4819 u90 90),(R Z7663 u110 110),Z1053⟩,⟨Z2083,(R Z5561 u90 90),Z2083,Z2083⟩,⟨(R u127 Z2852 127),(R Z6335 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3994 u90 90),(R Z7081 u122 122),(R u79 Z346 79)⟩,⟨(R u18 Z1306 18),(R (R Z4975 u76 76) u90 90),(R Z7750 u110 110),(R u18 Z1306 18)⟩,⟨Z2224,(R (R Z5768 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u124 Z3122 124),(R Z6555 u110 110),(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4300 u22 22),Z7170,(R u79 Z556 79)⟩,⟨Z1516,(R (R Z5150 u36 36) u100 100),Z7846,Z1516⟩,⟨Z2475,Z5996,Z2475,Z2475⟩,⟨(R u127 Z3292 127),(R Z6660 u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4580 u36 36) u100 100),Z7568,(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),(R Z5398 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2645,Z6112,Z2645,Z2645⟩,⟨Z3547,Z6827,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R (R Z7000 u70 70) u122 122),(R u65 Z118 65)⟩,⟨Z1129,(R (R Z4860 u36 36) u100 100),(R Z7681 u122 122),Z1129⟩,⟨Z2128,Z5587,Z2128,Z2128⟩,⟨(R Z2907 u88 88),Z6424,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z404 u88 88),Z4038,Z7112,(R Z404 u88 88)⟩,⟨Z1388,(R (R (R Z5018 u36 36) u76 76) u100 100),Z7776,Z1388⟩,⟨Z2269,Z5818,Z2269,Z2269⟩,⟨Z3177,Z6576,Z3177,Z3177⟩⟩,⟨⟨Z591,(R Z4380 u90 90),Z7360,Z591⟩,⟨(R Z1551 u90 90),Z5187,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2515 49),Z6023,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,(R Z6688 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z765 15),Z4682,(R Z7596 u122 122),(R u15 Z765 15)⟩,⟨Z1911,(R Z5427 u90 90),Z1911,Z1911⟩,⟨(R u49 Z2707 49),Z6148,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3602,Z6867,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3814,(R Z7017 u70 70),(R u84 Z179 84)⟩,⟨(R u24 Z1202 24),Z4894,Z7706,(R u24 Z1202 24)⟩,⟨Z2146,(R (R Z5666 u36 36) u100 100),Z2146,Z2146⟩,⟨(R Z2961 u122 122),Z6462,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4138,Z7131,(R u65 Z452 65)⟩,⟨(R u124 (R u84 Z1438 84) 124),(R (R (R Z5078 u22 22) u36 36) u100 100),Z7806,(R u124 (R u84 Z1438 84) 124)⟩,⟨(R Z2342 u110 110),Z5846,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3226 u110 110) u122 122),Z6608,(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨Z669,(R (R Z4432 u36 36) u100 100),(R (R Z7394 u110 110) u122 122),Z669⟩,⟨Z1655,(R (R Z5335 u22 22) u90 90),Z1655,Z1655⟩,⟨(R u113 Z2538 113),(R Z6059 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R Z6712 u122 122),Z3418,Z3418⟩⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R (R Z4741 u36 36) u76 76) u100 100),Z7621,(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22)⟩,⟨Z2002,(R (R Z5472 u36 36) u100 100),Z2002,Z2002⟩,⟨(R (R Z2777 u22 22) u38 38),Z6246,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3645,(R Z6895 u70 70),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R (R Z6900 u70 70) u122 122),(R u1 Z4 1)⟩,⟨Z934,Z4757,(R (R Z7629 u110 110) u122 122),Z934⟩,⟨Z2015,Z5499,Z2015,Z2015⟩,⟨Z2783,Z6260,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R Z7022 u70 70),(R u1 Z201 1)⟩,⟨Z1235,(R (R Z4905 u22 22) u76 76),Z7712,Z1235⟩,⟨Z2151,Z5698,Z2151,Z2151⟩,⟨(R Z2987 u60 60),(R Z6478 u110 110),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z463,(R (R Z4152 u36 36) u100 100),Z7137,Z463⟩,⟨Z1469,(R Z5087 u22 22),(R (R Z7814 u110 110) u122 122),Z1469⟩,⟨Z2349,Z5854,Z2349,Z2349⟩,⟨(R u63 Z3233 63),Z6618,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,Z4458,Z7424,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5342 u22 22) u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6067 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3437,(R Z6724 u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3699,(R (R Z6967 u70 70) u110 110),(R u65 Z29 65)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),Z4800,(R Z7651 u122 122),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5537 u90 90),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),Z6300,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,Z7061,(R u15 Z308 15)⟩,⟨Z1291,(R (R Z4951 u22 22) u76 76),(R (R Z7729 u110 110) u122 122),Z1291⟩,⟨(R (R Z2188 u110 110) u122 122),Z5744,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u124 Z3105 124),Z6536,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z4274 u22 22) u36 36) u100 100),Z7158,(R (R Z509 u76 76) u90 90)⟩,⟨Z1497,Z5127,(R Z7831 u122 122),Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5966,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6640 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4542,Z7466,(R (R Z723 u70 70) u110 110)⟩,⟨(R Z1762 u100 100),(R Z5372 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2598 49),(R Z6090 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,Z6785,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R Z6985 u70 70),(R u65 Z63 65)⟩,⟨Z1070,(R Z4825 u90 90),(R Z7669 u110 110),Z1070⟩,⟨Z2107,(R Z5567 u90 90),Z2107,Z2107⟩,⟨(R u24 Z2874 24),(R Z6348 u122 122),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u24 Z365 24),Z4004,Z7100,(R u24 Z365 24)⟩,⟨Z1350,(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z7755 u110 110),Z1350⟩,⟨Z2238,(R (R Z5774 u36 36) u100 100),Z2238,Z2238⟩,⟨(R u63 Z3128 63),Z6562,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z577,(R Z4316 u90 90),Z7325,Z577⟩,⟨Z1530,(R (R Z5156 u36 36) u100 100),Z1530,Z1530⟩,⟨Z2498,Z6003,Z2498,Z2498⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6668,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4636,(R Z7574 u110 110),(R u79 Z752 79)⟩,⟨Z1871,(R Z5404 u22 22),Z1871,Z1871⟩,⟨(R (R (R Z2671 u20 20) u36 36) u60 60),Z6130,(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨Z3572,(R Z6835 u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R Z7006 u70 70),(R u65 Z130 65)⟩,⟨Z1168,(R (R Z4865 u36 36) u100 100),(R Z7687 u122 122),Z1168⟩,⟨Z2135,Z5605,Z2135,Z2135⟩,⟨Z2912,Z6438,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z424 1),(R Z4070 u76 76),(R Z7117 u122 122),(R u1 Z424 1)⟩,⟨Z1394,(R Z5041 u76 76),Z7785,Z1394⟩,⟨Z2295,Z5824,Z2295,Z2295⟩,⟨Z3196,Z6590,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z632 15),(R Z4400 u90 90),Z7378,(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5315 u22 22),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6030 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z6695 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z786 79),Z4706,(R Z7608 u110 110),(R u79 Z786 79)⟩,⟨(R u102 Z1962 102),(R (R Z5454 u36 36) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2733 113),Z6159,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3618,(R (R Z6880 u110 110) u122 122),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R Z6925 u70 70),(R u1 Z12 1)⟩,⟨(R (R Z941 u17 17) u20 20),Z4767,Z7633,(R (R Z941 u17 17) u20 20)⟩,⟨Z2025,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2025,Z2025⟩,⟨(R u102 Z2791 102),Z6270,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R (R Z7027 u70 70) u110 110),(R u65 Z233 65)⟩,⟨(R Z1257 u17 17),(R Z4916 u76 76),Z7716,(R Z1257 u17 17)⟩,⟨Z2155,(R (R Z5711 u36 36) u100 100),Z2155,Z2155⟩,⟨Z3018,(R Z6490 u122 122),Z3018,Z3018⟩⟩,⟨⟨Z475,Z4170,Z7143,Z475⟩,⟨Z1479,Z5101,(R Z7819 u110 110),Z1479⟩,⟨Z2355,Z5865,Z2355,Z2355⟩,⟨(R u127 Z3248 127),Z6623,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z692,Z4486,(R Z7433 u122 122),Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5349 u22 22),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6072 u70 70),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3456,Z6735,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,(R Z6971 u70 70),(R u65 Z34 65)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4807,Z7655,(R (R u84 Z1021 84) u88 88)⟩,⟨Z2065,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2065,Z2065⟩,⟨(R u127 Z2837 127),Z6311,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3885,(R Z7067 u122 122),(R u79 Z331 79)⟩,⟨(R u18 Z1297 18),(R Z4961 u76 76),Z7734,(R u18 Z1297 18)⟩,⟨Z2204,Z5751,Z2204,Z2204⟩,⟨(R u124 Z3115 124),Z6542,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4286 u22 22),(R Z7162 u122 122),(R u15 Z518 15)⟩,⟨Z1503,(R (R Z5138 u36 36) u100 100),(R Z7836 u122 122),Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5978,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z6647,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4564 u36 36) u100 100),Z7471,(R u15 Z732 15)⟩,⟨(R Z1787 u36 36),(R (R (R Z5377 u22 22) u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6095 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3501,Z6811,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3747,(R Z6990 u70 70),Z88⟩,⟨Z1075,Z4835,Z7673,Z1075⟩,⟨Z2113,(R Z5572 u90 90),Z2113,Z2113⟩,⟨Z2886,Z6412,Z2886,Z2886⟩⟩,⟨⟨(R u24 Z372 24),Z4018,Z7105,(R u24 Z372 24)⟩,⟨Z1364,(R Z5008 u76 76),(R Z7762 u122 122),Z1364⟩,⟨Z2243,(R (R Z5779 u36 36) u100 100),Z2243,Z2243⟩,⟨(R u127 Z3153 127),(R Z6567 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z584,Z4344,Z7338,Z584⟩,⟨Z1540,Z5173,Z1540,Z1540⟩,⟨(R Z2504 u110 110),Z6011,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3317,(R Z6675 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z758,Z4652,Z7581,Z758⟩,⟨(R Z1896 u38 38),(R Z5412 u22 22),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u124 (R u84 Z2682 84) 124),Z6136,(R u124 (R u84 Z2682 84) 124),(R u124 (R u84 Z2682 84) 124)⟩,⟨Z3579,Z6843,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z152,Z3794,(R Z7010 u70 70),Z152⟩,⟨(R Z1177 u88 88),Z4880,(R Z7693 u110 110),(R Z1177 u88 88)⟩,⟨Z2139,(R (R Z5613 u36 36) u100 100),Z2139,Z2139⟩,⟨(R u49 Z2921 49),(R Z6446 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4098 u76 76),Z7121,(R u65 Z437 65)⟩,⟨Z1406,(R Z5048 u76 76),(R Z7796 u122 122),Z1406⟩,⟨Z2314,Z5831,Z2314,Z2314⟩,⟨Z3201,Z6596,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),(R Z4411 u90 90),(R Z7382 u122 122),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5323 u22 22),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6040 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,Z6702,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z793 79),Z4726,Z7612,(R u79 Z793 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z5463,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u113 Z2744 113),Z6163,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,(R Z6888 u70 70),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R Z6934 u70 70),(R u65 Z21 65)⟩,⟨(R u84 Z951 84),(R Z4787 u22 22),(R Z7639 u110 110),(R u84 Z951 84)⟩,⟨Z2030,(R Z5525 u90 90),Z2030,Z2030⟩,⟨(R u102 Z2795 102),(R Z6280 u110 110),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z244 u70 70),Z3861,(R (R Z7032 u70 70) u110 110),(R Z244 u70 70)⟩,⟨Z1274,(R (R (R Z4938 u22 22) u76 76) u90 90),Z7720,Z1274⟩,⟨Z2166,(R (R Z5716 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6496,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z483,Z4186,Z7150,Z483⟩,⟨Z1483,(R Z5107 u90 90),(R Z7823 u110 110),Z1483⟩,⟨Z2364,Z5915,Z2364,Z2364⟩,⟨(R u127 Z3252 127),Z6629,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z697,Z4500,Z7448,Z697⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5356 u22 22),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2568 113),(R Z6078 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3463,Z6739,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3719,(R Z6975 u70 70),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4815 u90 90),Z7660,(R (R Z1048 u17 17) u22 22)⟩,⟨(R u102 Z2072 102),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2847 127),Z6322,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3980,Z7075,(R u79 Z341 79)⟩,⟨(R u18 Z1303 18),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z7743,(R u18 Z1303 18)⟩,⟨Z2217,(R (R Z5764 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u124 (R Z3119 u122 122) 124),Z6548,(R u124 (R Z3119 u122 122) 124),(R u124 (R Z3119 u122 122) 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4294 u22 22),(R Z7167 u110 110),(R u79 Z550 79)⟩,⟨Z1510,Z5145,(R Z7842 u122 122),Z1510⟩,⟨Z2465,Z5991,Z2465,Z2465⟩,⟨(R u63 Z3273 63),Z6655,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4574 u36 36) u100 100),Z7481,(R u79 Z744 79)⟩,⟨Z1808,(R Z5393 u22 22),Z1808,Z1808⟩,⟨(R u113 Z2634 113),(R (R Z6100 u70 70) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,Z6822,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R Z6996 u70 70),(R u65 Z115 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z4853,(R Z7678 u110 110),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2121,(R Z5581 u90 90),Z2121,Z2121⟩,⟨Z2899,Z6420,Z2899,Z2899⟩⟩,⟨⟨(R Z401 u70 70),Z4030,Z7109,(R Z401 u70 70)⟩,⟨Z1375,(R (R (R Z5014 u36 36) u76 76) u100 100),(R Z7768 u122 122),Z1375⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z5785 u36 36) u100 100),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u127 Z3164 127),Z6572,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z588,(R Z4372 u90 90),Z7346,Z588⟩,⟨(R Z1547 u90 90),Z5183,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2511 49),Z6018,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,Z6684,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z762 15),Z4674,Z7590,(R u15 Z762 15)⟩,⟨(R u102 Z1901 102),(R Z5420 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u124 (R u84 Z2691 84) 124),Z6143,(R u124 (R u84 Z2691 84) 124),(R u124 (R u84 Z2691 84) 124)⟩,⟨Z3593,Z6863,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3810,(R Z7014 u70 70),(R (R Z166 u20 20) u36 36)⟩,⟨(R u24 Z1190 24),Z4886,Z7700,(R u24 Z1190 24)⟩,⟨Z2143,Z5647,Z2143,Z2143⟩,⟨(R u113 Z2955 113),Z6456,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4120 u76 76),Z7126,(R u65 Z447 65)⟩,⟨(R u84 Z1425 84),(R Z5073 u22 22),(R Z7802 u122 122),(R u84 Z1425 84)⟩,⟨Z2338,Z5842,Z2338,Z2338⟩,⟨Z3218,Z6603,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z658 79),Z4422,Z7390,(R u79 Z658 79)⟩,⟨Z1629,(R (R Z5329 u22 22) u90 90),Z1629,Z1629⟩,⟨(R u113 Z2535 113),(R Z6051 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3403,(R Z6707 u122 122),Z3403,Z3403⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4736 u76 76),Z7616,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1989,(R (R Z5468 u36 36) u100 100),Z1989,Z1989⟩,⟨Z2764,(R Z6168 u122 122),Z2764,Z2764⟩,⟨Z3641,(R Z6892 u70 70),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R (R Z6945 u70 70) u122 122),(R u65 Z25 65)⟩,⟨(R u84 Z1004 84),(R Z4795 u22 22),Z7646,(R u84 Z1004 84)⟩,⟨Z2050,(R Z5531 u90 90),Z2050,Z2050⟩,⟨(R u102 Z2799 102),Z6288,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3874,(R (R Z7036 u70 70) u122 122),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1285 u90 90),(R (R Z4946 u22 22) u76 76),Z7725,(R Z1285 u90 90)⟩,⟨(R Z2184 u110 110),Z5735,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u127 Z3057 127),Z6522,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z503,(R Z4262 u22 22),(R Z7154 u110 110),Z503⟩,⟨Z1493,(R Z5112 u90 90),(R Z7827 u110 110),Z1493⟩,⟨(R Z2372 u38 38),(R Z5956 u70 70),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3256 127),Z6635,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4512,Z7461,(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1737 u38 38),(R Z5366 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,(R Z6084 u70 70),Z2594,Z2594⟩,⟨Z3488,Z6743,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3730,(R Z6980 u70 70),(R u1 Z42 1)⟩,⟨Z1057,(R Z4820 u90 90),Z7665,Z1057⟩,⟨Z2084,(R Z5562 u90 90),Z2084,Z2084⟩,⟨Z2855,(R Z6336 u110 110),Z2855,Z2855⟩⟩,⟨⟨Z349,(R Z3996 u90 90),Z7095,Z349⟩,⟨(R u18 Z1308 18),(R (R Z4976 u76 76) u90 90),Z7751,(R u18 Z1308 18)⟩,⟨Z2230,(R (R Z5769 u36 36) u100 100),Z2230,Z2230⟩,⟨(R u124 (R Z3123 u122 122) 124),(R Z6556 u110 110),(R u124 (R Z3123 u122 122) 124),(R u124 (R Z3123 u122 122) 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4302 u22 22),(R Z7171 u122 122),(R u79 Z557 79)⟩,⟨Z1519,(R (R Z5151 u36 36) u100 100),(R Z7848 u122 122),Z1519⟩,⟨Z2476,Z5998,Z2476,Z2476⟩,⟨(R u127 Z3293 127),Z6663,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4588 u36 36) u100 100),Z7569,(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),(R Z5399 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,Z6118,Z2647,Z2647⟩,⟨Z3553,(R Z6828 u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R Z7001 u70 70),(R u65 Z126 65)⟩,⟨(R u24 Z1130 24),(R (R Z4861 u36 36) u100 100),(R Z7682 u110 110),(R u24 Z1130 24)⟩,⟨Z2130,(R (R Z5588 u36 36) u100 100),Z2130,Z2130⟩,⟨(R Z2908 u88 88),Z6426,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4040,Z7113,(R (R Z405 u70 70) u88 88)⟩,⟨Z1389,(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z7778 u110 110),Z1389⟩,⟨(R u124 Z2271 124),Z5819,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3183,Z6580,Z3183,Z3183⟩⟩,⟨⟨Z618,(R (R (R Z4382 u36 36) u90 90) u100 100),(R Z7361 u122 122),Z618⟩,⟨(R Z1552 u90 90),Z5189,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2518 49),Z6024,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R Z6690 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z766 15),Z4690,Z7598,(R u15 Z766 15)⟩,⟨Z1923,(R Z5428 u90 90),Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z6151,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R Z6868 u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3816,(R (R Z7018 u70 70) u110 110),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),Z4897,Z7707,(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨Z2147,(R (R Z5667 u36 36) u100 100),Z2147,Z2147⟩,⟨Z2971,Z6464,Z2971,Z2971⟩⟩,⟨⟨Z455,Z4140,Z7132,Z455⟩,⟨Z1447,(R Z5081 u22 22),(R Z7807 u122 122),Z1447⟩,⟨(R Z2343 u110 110),Z5847,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3227 u110 110),Z6611,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z671,Z4444,(R Z7397 u122 122),Z671⟩,⟨(R Z1656 u88 88),(R (R Z5336 u22 22) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2540 113),(R Z6062 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R Z6713 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z4744 u76 76),(R Z7622 u122 122),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2003,Z5485,Z2003,Z2003⟩,⟨(R (R Z2778 u22 22) u38 38),Z6248,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3647,(R Z6896 u70 70),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R Z6920 u70 70),(R u1 Z5 1)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z4758 u36 36) u100 100),Z7630,(R (R Z938 u17 17) u20 20)⟩,⟨Z2016,Z5503,Z2016,Z2016⟩,⟨(R u102 Z2787 102),Z6263,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3842,(R (R Z7023 u70 70) u110 110),(R u1 Z212 1)⟩,⟨Z1236,(R (R Z4907 u76 76) u90 90),Z7713,Z1236⟩,⟨Z2152,Z5704,Z2152,Z2152⟩,⟨(R Z2989 u60 60),Z6482,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z471,Z4162,Z7138,Z471⟩,⟨Z1470,(R Z5088 u90 90),(R Z7816 u122 122),Z1470⟩,⟨Z2351,Z5856,Z2351,Z2351⟩,⟨(R u63 Z3237 63),Z6619,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,Z4468,Z7426,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5345 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6068 u70 70),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3451,(R Z6726 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3701,(R Z6968 u70 70),(R u65 Z30 65)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),Z4802,Z7652,(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨(R u102 Z2058 102),(R Z5538 u90 90),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z2824 63),Z6302,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3881,Z7062,(R u15 Z309 15)⟩,⟨Z1292,(R Z4955 u76 76),Z7730,Z1292⟩,⟨Z2189,Z5746,Z2189,Z2189⟩,⟨(R u124 Z3106 124),Z6538,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4275 u22 22) u36 36) u100 100),(R Z7159 u110 110),(R Z510 u90 90)⟩,⟨Z1499,(R (R Z5128 u36 36) u100 100),(R Z7832 u122 122),Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5968,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z6642,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4558 u36 36) u100 100),(R Z7467 u122 122),(R u15 Z726 15)⟩,⟨Z1765,(R (R (R Z5374 u22 22) u36 36) u100 100),Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R Z6091 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,Z6786,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3742,(R Z6987 u70 70),(R u65 Z65 65)⟩,⟨Z1071,Z4827,Z7670,Z1071⟩,⟨Z2108,(R Z5568 u90 90),Z2108,Z2108⟩,⟨(R u24 Z2875 24),Z6402,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z366,Z4006,Z7101,Z366⟩,⟨Z1355,(R Z4998 u76 76),Z7756,Z1355⟩,⟨Z2240,(R (R Z5775 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u63 Z3140 63),Z6563,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,Z4320,(R Z7331 u122 122),Z579⟩,⟨Z1534,Z5167,Z1534,Z1534⟩,⟨(R Z2501 u110 110),Z6004,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u127 Z3298 127),(R Z6670 u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4638,Z7576,(R u79 Z754 79)⟩,⟨(R Z1892 u38 38),(R Z5408 u22 22),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u60 60),Z6131,(R (R (R Z2672 u20 20) u36 36) u60 60),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨Z3574,(R Z6838 u122 122),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z139,Z3773,(R Z7007 u70 70),Z139⟩,⟨Z1171,(R (R Z4867 u36 36) u100 100),Z7688,Z1171⟩,⟨Z2136,(R (R Z5609 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u49 Z2914 49),Z6440,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4078 u76 76),Z7118,(R u1 Z426 1)⟩,⟨Z1395,(R Z5043 u76 76),(R Z7786 u122 122),Z1395⟩,⟨Z2300,Z5827,Z2300,Z2300⟩,⟨Z3197,Z6592,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),(R Z4404 u90 90),(R Z7379 u110 110),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5316 u22 22),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6031 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z6696 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z787 79),Z4708,Z7609,(R u79 Z787 79)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),Z5457,(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u113 Z2738 113),Z6160,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,(R Z6883 u122 122),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3680,(R (R Z6928 u70 70) u110 110),(R (R u1 Z18 1) u17 17)⟩,⟨(R u84 Z948 84),(R Z4784 u22 22),Z7636,(R u84 Z948 84)⟩,⟨Z2027,(R Z5517 u90 90),Z2027,Z2027⟩,⟨Z2792,Z6272,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z237 65),Z3848,(R Z7029 u70 70),(R u65 Z237 65)⟩,⟨(R Z1259 u17 17),(R Z4917 u76 76),(R Z7717 u122 122),(R Z1259 u17 17)⟩,⟨Z2156,(R (R Z5712 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u63 Z3036 63),(R Z6491 u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z478,Z4172,(R Z7144 u122 122),Z478⟩,⟨Z1480,(R Z5103 u90 90),Z7820,Z1480⟩,⟨Z2358,Z5867,Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z6625 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,Z4490,Z7437,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5351 u22 22),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6074 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,Z6736,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R Z6972 u70 70),Z35⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),Z4809,(R Z7656 u110 110),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z2066,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2066,Z2066⟩,⟨(R u127 Z2840 127),Z6312,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3886,Z7070,(R u79 Z334 79)⟩,⟨Z1298,(R Z4962 u76 76),Z7736,Z1298⟩,⟨Z2209,(R (R Z5761 u36 36) u100 100),Z2209,Z2209⟩,⟨(R u124 Z3116 124),Z6543,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4288 u22 22),(R Z7163 u110 110),(R u15 Z519 15)⟩,⟨Z1504,Z5141,(R Z7838 u110 110),Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5980,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z6648,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4568 u36 36) u100 100),Z7472,(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),(R (R (R Z5378 u22 22) u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6096 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3503,Z6813,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3749,(R (R Z6991 u70 70) u122 122),(R u1 Z91 1)⟩,⟨Z1111,(R (R Z4839 u36 36) u100 100),(R Z7674 u110 110),Z1111⟩,⟨Z2115,(R Z5577 u90 90),Z2115,Z2115⟩,⟨Z2888,Z6414,Z2888,Z2888⟩⟩,⟨⟨Z386,Z4022,(R Z7106 u122 122),Z386⟩,⟨Z1366,(R Z5009 u76 76),(R (R Z7765 u110 110) u122 122),Z1366⟩,⟨Z2246,(R (R Z5780 u36 36) u100 100),Z2246,Z2246⟩,⟨(R u127 Z3154 127),(R Z6568 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z585,Z4356,(R Z7339 u110 110),Z585⟩,⟨Z1541,Z5174,Z1541,Z1541⟩,⟨Z2505,(R Z6014 u110 110),Z2505,Z2505⟩,⟨Z3318,(R Z6676 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z759 15),Z4662,(R Z7584 u110 110),(R u15 Z759 15)⟩,⟨Z1897,(R Z5414 u22 22),Z1897,Z1897⟩,⟨(R u124 Z2684 124),Z6139,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3585,(R Z6844 u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3797,(R Z7011 u70 70),(R Z162 u20 20)⟩,⟨(R Z1179 u88 88),Z4882,Z7694,(R Z1179 u88 88)⟩,⟨Z2140,(R (R Z5614 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u49 Z2932 49),(R Z6447 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4100 u76 76),Z7123,(R u65 Z440 65)⟩,⟨(R (R Z1416 u20 20) u60 60),(R Z5050 u76 76),Z7797,(R (R Z1416 u20 20) u60 60)⟩,⟨Z2316,Z5834,Z2316,Z2316⟩,⟨Z3202,(R Z6598 u122 122),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z648 79),(R Z4412 u90 90),(R Z7384 u110 110),(R u79 Z648 79)⟩,⟨Z1606,(R Z5324 u22 22),Z1606,Z1606⟩,⟨(R u113 Z2532 113),(R Z6042 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3376,Z6703,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z794 79),Z4728,Z7613,(R u79 Z794 79)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R Z5465 u36 36) u100 100),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R u113 Z2745 113),Z6164,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,(R Z6889 u70 70),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R Z6938 u70 70),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),(R Z4788 u22 22),(R Z7642 u122 122),(R u84 Z952 84)⟩,⟨Z2038,(R Z5527 u90 90),Z2038,Z2038⟩,⟨(R u102 Z2796 102),Z6282,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z268 u22 22),Z3866,(R (R (R Z7033 u70 70) u110 110) u122 122),(R Z268 u22 22)⟩,⟨Z1280,(R (R Z4941 u22 22) u76 76),Z7721,Z1280⟩,⟨Z2171,Z5729,Z2171,Z2171⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6506,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z484,Z4188,(R Z7151 u122 122),Z484⟩,⟨Z1490,(R Z5108 u90 90),Z7824,Z1490⟩,⟨Z2367,Z5942,Z2367,Z2367⟩,⟨(R u127 Z3253 127),Z6630,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z703,Z4502,Z7453,Z703⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5360 u22 22),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2570 113),(R Z6079 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,Z6740,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R Z6976 u70 70),(R u1 Z39 1)⟩,⟨Z1051,(R (R (R Z4816 u36 36) u90 90) u100 100),Z7661,Z1051⟩,⟨Z2076,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2076,Z2076⟩,⟨(R u127 Z2849 127),Z6323,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3986 u22 22),(R Z7078 u110 110),(R u79 Z343 79)⟩,⟨Z1304,(R (R Z4972 u76 76) u90 90),Z7748,Z1304⟩,⟨Z2218,(R (R Z5765 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u124 (R Z3120 u122 122) 124),Z6551,(R u124 (R Z3120 u122 122) 124),(R u124 (R Z3120 u122 122) 124)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4296 u22 22),(R Z7168 u110 110),(R u79 Z551 79)⟩,⟨Z1512,Z5147,(R Z7844 u110 110),Z1512⟩,⟨Z2467,Z5992,Z2467,Z2467⟩,⟨(R u63 Z3274 63),Z6656,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4576 u36 36) u100 100),(R Z7482 u122 122),(R u79 Z745 79)⟩,⟨Z1809,(R Z5394 u22 22),Z1809,Z1809⟩,⟨(R u113 Z2635 113),Z6106,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,Z6824,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R (R Z6997 u70 70) u110 110),(R u65 Z116 65)⟩,⟨(R (R Z1126 u70 70) u88 88),Z4855,Z7679,(R (R Z1126 u70 70) u88 88)⟩,⟨Z2122,(R Z5583 u90 90),Z2122,Z2122⟩,⟨Z2902,Z6422,Z2902,Z2902⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4034,Z7110,(R (R Z402 u70 70) u88 88)⟩,⟨Z1376,(R (R (R Z5015 u36 36) u76 76) u100 100),Z7770,Z1376⟩,⟨(R Z2264 u36 36),(R (R Z5787 u36 36) u100 100),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3165 127),Z6574,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z589,(R Z4376 u90 90),Z7355,Z589⟩,⟨(R Z1548 u90 90),Z5184,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2512 49),Z6019,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3322,(R Z6686 u122 122),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z763 15),Z4676,Z7592,(R u15 Z763 15)⟩,⟨(R u102 Z1905 102),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2700,Z6144,Z2700,Z2700⟩,⟨Z3595,Z6864,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3811,(R (R Z7015 u70 70) u122 122),(R (R Z167 u20 20) u36 36)⟩,⟨(R u24 Z1191 24),Z4888,(R Z7701 u110 110),(R u24 Z1191 24)⟩,⟨Z2144,(R (R Z5653 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u113 Z2956 113),Z6458,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4128 u22 22),(R Z7127 u122 122),(R u65 Z449 65)⟩,⟨(R u124 Z1427 124),(R (R Z5074 u22 22) u90 90),Z7803,(R u124 Z1427 124)⟩,⟨Z2339,Z5843,Z2339,Z2339⟩,⟨(R (R Z3224 u110 110) u122 122),Z6604,(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z659 79),Z4426,(R Z7391 u122 122),(R u79 Z659 79)⟩,⟨(R Z1653 u88 88),(R (R (R (R Z5330 u22 22) u36 36) u90 90) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2536 113),(R Z6054 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,(R Z6708 u122 122),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4737 u76 76) u90 90),(R Z7617 u122 122),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1990,(R (R Z5469 u36 36) u100 100),Z1990,Z1990⟩,⟨(R Z2775 u22 22),Z6242,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3642,(R Z6893 u70 70),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R Z6959 u70 70),(R u65 Z26 65)⟩,⟨(R u84 Z1005 84),(R Z4796 u22 22),Z7647,(R u84 Z1005 84)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5532 u36 36) u90 90) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2801,(R Z6290 u122 122),Z2801,Z2801⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3875,Z7057,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1286 u90 90),(R (R Z4947 u22 22) u76 76),(R Z7726 u122 122),(R Z1286 u90 90)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5737,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u127 Z3061 127),Z6524,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4264 u22 22),Z7155,(R (R Z506 u76 76) u90 90)⟩,⟨Z1494,(R Z5114 u90 90),(R Z7828 u110 110),Z1494⟩,⟨(R Z2373 u38 38),Z5958,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3257 127),Z6636,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4514 u36 36) u100 100),Z7462,(R Z720 u110 110)⟩,⟨(R u102 Z1755 102),(R Z5368 u22 22),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2595 49),(R (R Z6086 u70 70) u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3489,(R Z6744 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3733,(R (R Z6981 u70 70) u122 122),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1058,(R Z4821 u90 90),(R Z7666 u122 122),Z1058⟩,⟨Z2096,(R Z5563 u90 90),Z2096,Z2096⟩,⟨Z2859,Z6338,Z2859,Z2859⟩⟩,⟨⟨Z353,Z3998,Z7096,Z353⟩,⟨Z1341,(R (R Z4978 u76 76) u90 90),Z7752,Z1341⟩,⟨Z2235,(R (R Z5770 u36 36) u100 100),Z2235,Z2235⟩,⟨Z3124,Z6558,Z3124,Z3124⟩⟩,⟨⟨(R Z562 u76 76),(R Z4304 u22 22),(R Z7172 u122 122),(R Z562 u76 76)⟩,⟨(R Z1525 u22 22),(R (R Z5152 u36 36) u100 100),(R Z7849 u110 110),(R Z1525 u22 22)⟩,⟨Z2477,Z5999,Z2477,Z2477⟩,⟨(R u127 Z3294 127),Z6664,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4624,Z7571,(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),(R Z5400 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6120,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3555,Z6829,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R Z7002 u70 70),(R u65 Z127 65)⟩,⟨(R u24 Z1135 24),(R (R Z4862 u36 36) u100 100),(R Z7683 u110 110),(R u24 Z1135 24)⟩,⟨Z2131,Z5591,Z2131,Z2131⟩,⟨(R Z2909 u88 88),Z6430,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z406,Z4046,(R Z7114 u110 110),Z406⟩,⟨Z1390,(R Z5035 u76 76),Z7779,Z1390⟩,⟨(R u124 Z2274 124),Z5820,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3189,Z6584,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4384 u36 36) u90 90) u100 100),(R Z7369 u122 122),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5191,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6026 u122 122),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3351,(R Z6691 u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z767 15),Z4692,(R Z7604 u122 122),(R u15 Z767 15)⟩,⟨(R u102 Z1951 102),Z5432,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2727 113),Z6152,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,(R Z6870 u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z194,Z3817,(R Z7019 u70 70),Z194⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),Z4898,(R Z7708 u110 110),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨Z2148,(R (R Z5668 u36 36) u100 100),Z2148,Z2148⟩,⟨Z2972,Z6468,Z2972,Z2972⟩⟩,⟨⟨Z459,Z4142,(R Z7133 u110 110),Z459⟩,⟨Z1464,(R Z5083 u22 22),(R Z7808 u110 110),Z1464⟩,⟨(R Z2344 u110 110),Z5849,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3228 u110 110) u122 122),Z6612,(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩,⟨⟨Z678,Z4448,Z7411,Z678⟩,⟨(R Z1657 u88 88),(R (R Z5337 u22 22) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2541,(R Z6063 u70 70),Z2541,Z2541⟩,⟨Z3432,(R Z6719 u70 70),Z3432,Z3432⟩⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z4747 u76 76),(R Z7623 u110 110),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z2004,Z5490,Z2004,Z2004⟩,⟨(R (R Z2779 u22 22) u38 38),Z6254,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3649,(R (R Z6897 u70 70) u110 110),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3666,(R Z6921 u70 70),(R u1 Z8 1)⟩,⟨(R (R Z939 u17 17) u20 20),Z4761,(R Z7631 u122 122),(R (R Z939 u17 17) u20 20)⟩,⟨Z2022,Z5505,Z2022,Z2022⟩,⟨(R u102 Z2789 102),Z6264,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3843,(R Z7025 u70 70),(R u1 Z213 1)⟩,⟨Z1247,(R Z4910 u76 76),(R Z7714 u110 110),Z1247⟩,⟨Z2153,(R (R Z5709 u36 36) u100 100),Z2153,Z2153⟩,⟨Z2990,Z6486,Z2990,Z2990⟩⟩,⟨⟨Z472,Z4166,Z7140,Z472⟩,⟨Z1471,Z5091,(R Z7817 u122 122),Z1471⟩,⟨Z2352,Z5859,Z2352,Z2352⟩,⟨(R u63 Z3241 63),Z6620,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z690,(R (R Z4474 u36 36) u100 100),Z7427,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5346 u22 22),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6070 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,(R (R Z6727 u70 70) u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R Z6969 u70 70),(R u65 Z31 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R Z4803 u36 36) u100 100),Z7653,(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨(R u102 Z2059 102),(R Z5539 u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z2826 63),Z6304,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,(R Z7064 u110 110),(R u15 Z320 15)⟩,⟨(R u18 Z1293 18),(R (R (R Z4956 u36 36) u76 76) u100 100),(R Z7731 u122 122),(R u18 Z1293 18)⟩,⟨Z2191,Z5747,Z2191,Z2191⟩,⟨(R u124 Z3107 124),Z6539,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4276 u22 22) u36 36) u100 100),Z7160,(R (R Z511 u76 76) u90 90)⟩,⟨Z1500,Z5134,(R Z7833 u110 110),Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5970,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),Z6643,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4560 u36 36) u100 100),Z7469,(R u15 Z727 15)⟩,⟨Z1783,(R (R (R Z5375 u22 22) u36 36) u100 100),Z1783,Z1783⟩,⟨(R u113 Z2621 113),(R Z6092 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,(R Z6792 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R (R Z6988 u70 70) u110 110),(R u65 Z70 65)⟩,⟨Z1072,(R (R Z4828 u36 36) u100 100),Z7671,Z1072⟩,⟨Z2110,(R Z5569 u90 90),Z2110,Z2110⟩,⟨(R u24 Z2878 24),Z6404,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u24 Z367 24),(R (R Z4010 u36 36) u100 100),Z7102,(R u24 Z367 24)⟩,⟨Z1356,(R (R (R Z5002 u36 36) u76 76) u100 100),(R Z7758 u122 122),Z1356⟩,⟨Z2241,(R (R Z5776 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u127 Z3151 127),Z6564,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z580,(R (R Z4330 u36 36) u100 100),Z7335,Z580⟩,⟨Z1535,Z5168,Z1535,Z1535⟩,⟨(R Z2502 u110 110),Z6006,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u127 Z3299 127),(R Z6671 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4648,(R Z7577 u122 122),(R u79 Z755 79)⟩,⟨(R Z1893 u38 38),(R Z5409 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u60 60),Z6132,(R (R (R Z2673 u20 20) u36 36) u60 60),(R (R (R Z2673 u20 20) u36 36) u60 60)⟩,⟨Z3575,Z6841,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R (R Z7008 u70 70) u122 122),Z141⟩,⟨Z1174,Z4876,Z7690,Z1174⟩,⟨Z2137,(R (R Z5610 u36 36) u100 100),Z2137,Z2137⟩,⟨(R u49 Z2917 49),Z6442,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z429,(R (R (R Z4084 u36 36) u76 76) u100 100),Z7119,Z429⟩,⟨Z1397,(R Z5046 u76 76),(R Z7792 u110 110),Z1397⟩,⟨Z2303,Z5828,Z2303,Z2303⟩,⟨Z3199,Z6594,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),(R Z4408 u90 90),Z7380,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5317 u22 22) u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),(R Z6032 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R (R Z6699 u110 110) u122 122),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z788 79),Z4710,Z7610,(R u79 Z788 79)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z5458,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u113 Z2739 113),Z6161,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,(R Z6885 u70 70),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R Z6929 u70 70),(R u65 Z19 65)⟩,⟨(R u84 Z949 84),(R (R Z4785 u22 22) u90 90),Z7637,(R u84 Z949 84)⟩,⟨Z2028,(R Z5521 u90 90),Z2028,Z2028⟩,⟨(R u102 Z2793 102),Z6274,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3849,(R (R Z7030 u70 70) u122 122),(R u65 Z238 65)⟩,⟨(R Z1260 u17 17),(R Z4920 u76 76),Z7718,(R Z1260 u17 17)⟩,⟨Z2162,(R (R Z5713 u36 36) u100 100),Z2162,Z2162⟩,⟨(R u63 Z3037 63),(R Z6492 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z479,Z4176,Z7145,Z479⟩,⟨Z1481,(R Z5104 u90 90),Z7821,Z1481⟩,⟨Z2360,Z5870,Z2360,Z2360⟩,⟨(R u127 Z3250 127),(R Z6627 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,Z4494,Z7445,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5352 u22 22),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6075 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3460,Z6737,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R Z6973 u70 70),(R u1 Z36 1)⟩,⟨Z1023,Z4812,Z7658,Z1023⟩,⟨(R u102 Z2070 102),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2841 127),Z6314,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3976 u76 76),Z7071,(R u79 Z335 79)⟩,⟨(R u18 Z1299 18),(R Z4963 u76 76),Z7739,(R u18 Z1299 18)⟩,⟨Z2212,(R (R Z5762 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u124 Z3117 124),Z6544,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4290 u22 22),Z7164,(R u15 Z525 15)⟩,⟨Z1506,Z5143,(R (R Z7839 u110 110) u122 122),Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5982,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6651 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4570 u36 36) u100 100),(R Z7473 u122 122),(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z5379 u22 22) u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2632 113),(R (R Z6098 u70 70) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,(R Z6817 u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R Z6994 u70 70),(R u1 Z92 1)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z4849 u36 36) u100 100),Z7676,(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2116,(R Z5578 u90 90),Z2116,Z2116⟩,⟨Z2891,Z6416,Z2891,Z2891⟩⟩,⟨⟨Z397,Z4024,Z7107,Z397⟩,⟨Z1369,(R Z5011 u76 76),Z7766,Z1369⟩,⟨Z2249,(R (R Z5782 u36 36) u100 100),Z2249,Z2249⟩,⟨(R u127 Z3162 127),Z6570,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z586,Z4360,Z7341,Z586⟩,⟨Z1542,Z5175,Z1542,Z1542⟩,⟨(R u49 Z2509 49),(R Z6015 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z6679,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z760 15),Z4670,(R Z7587 u122 122),(R u15 Z760 15)⟩,⟨(R u102 Z1899 102),(R Z5416 u22 22),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u84 Z2686 84),Z6140,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3589,(R Z6847 u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3799,(R (R Z7012 u70 70) u110 110),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1180 u88 88),Z4884,(R Z7696 u122 122),(R Z1180 u88 88)⟩,⟨Z2141,(R (R Z5616 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u113 Z2952 113),(R Z6448 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4110 u76 76),(R Z7124 u110 110),(R u65 Z441 65)⟩,⟨(R (R Z1418 u20 20) u60 60),(R Z5051 u76 76),Z7798,(R (R Z1418 u20 20) u60 60)⟩,⟨Z2318,Z5836,Z2318,Z2318⟩,⟨Z3203,(R Z6600 u122 122),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z656 79),(R Z4418 u90 90),Z7386,(R u79 Z656 79)⟩,⟨(R u24 Z1617 24),(R (R Z5327 u22 22) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2533 113),(R Z6043 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,Z6704,Z3378,Z3378⟩⟩,⟨⟨(R Z810 u76 76),(R Z4733 u76 76),(R Z7614 u110 110),(R Z810 u76 76)⟩,⟨Z1977,(R (R Z5466 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2750,(R Z6166 u122 122),Z2750,Z2750⟩,⟨Z3637,(R Z6890 u70 70),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R Z6939 u70 70),(R u65 Z23 65)⟩,⟨Z961,(R (R (R Z4789 u22 22) u36 36) u100 100),Z7643,Z961⟩,⟨Z2039,(R Z5528 u90 90),Z2039,Z2039⟩,⟨Z2797,Z6284,Z2797,Z2797⟩⟩,⟨⟨(R Z269 u38 38),Z3868,(R Z7034 u70 70),(R Z269 u38 38)⟩,⟨(R Z1282 u90 90),(R (R (R (R Z4942 u22 22) u36 36) u76 76) u100 100),(R Z7723 u110 110),(R Z1282 u90 90)⟩,⟨Z2177,Z5733,Z2177,Z2177⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6507,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z485,(R (R Z4258 u22 22) u90 90),Z7152,Z485⟩,⟨Z1491,(R Z5110 u90 90),Z7825,Z1491⟩,⟨(R Z2369 u38 38),(R Z5954 u70 70),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3254 127),Z6631,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z709,Z4504,Z7454,Z709⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5362 u22 22),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2573 113),(R Z6080 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,Z6741,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3727,(R Z6977 u70 70),(R u1 Z40 1)⟩,⟨Z1052,(R Z4818 u90 90),Z7662,Z1052⟩,⟨(R Z2081 u100 100),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2850 127),Z6332,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3992,Z7080,(R u79 Z344 79)⟩,⟨(R u18 Z1305 18),(R (R Z4974 u76 76) u90 90),Z7749,(R u18 Z1305 18)⟩,⟨Z2219,(R (R Z5767 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u124 (R Z3121 u122 122) 124),(R Z6554 u110 110),(R u124 (R Z3121 u122 122) 124),(R u124 (R Z3121 u122 122) 124)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4298 u22 22),(R (R Z7169 u110 110) u122 122),(R u79 Z555 79)⟩,⟨Z1513,(R (R Z5149 u36 36) u100 100),(R (R Z7845 u110 110) u122 122),Z1513⟩,⟨Z2468,Z5994,Z2468,Z2468⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6659 u110 110),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4578 u36 36) u100 100),Z7567,(R u79 Z746 79)⟩,⟨Z1810,(R Z5397 u22 22),Z1810,Z1810⟩,⟨(R u113 Z2636 113),Z6108,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3546,(R Z6825 u110 110),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R Z6998 u70 70),(R u65 Z117 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z4858,Z7680,(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2125,(R Z5585 u90 90),Z2125,Z2125⟩,⟨Z2906,Z6423,Z2906,Z2906⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4036,Z7111,(R (R Z403 u70 70) u88 88)⟩,⟨Z1381,(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z7775 u122 122),Z1381⟩,⟨(R Z2265 u60 60),Z5817,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u127 Z3166 127),Z6575,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z590,(R Z4378 u90 90),Z7356,Z590⟩,⟨(R Z1549 u90 90),Z5186,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2514 49),Z6022,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R Z6687 u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z764 15),Z4680,(R Z7593 u110 110),(R u15 Z764 15)⟩,⟨(R u102 Z1906 102),(R Z5424 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2706 49),Z6147,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,(R Z6865 u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3813,(R Z7016 u70 70),(R u84 Z173 84)⟩,⟨(R u24 Z1192 24),Z4891,Z7705,(R u24 Z1192 24)⟩,⟨Z2145,(R (R Z5665 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u113 Z2958 113),Z6460,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4136 u90 90),Z7130,(R u65 Z450 65)⟩,⟨(R u124 (R u84 Z1429 84) 124),(R Z5077 u22 22),(R Z7804 u110 110),(R u124 (R u84 Z1429 84) 124)⟩,⟨Z2340,Z5844,Z2340,Z2340⟩,⟨(R Z3225 u122 122),Z6607,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4430 u36 36) u100 100),(R Z7393 u110 110),(R u79 Z660 79)⟩,⟨(R Z1654 u88 88),(R (R Z5333 u22 22) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2537 113),(R Z6056 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R Z6711 u122 122),Z3417,Z3417⟩⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R Z4740 u76 76),Z7618,(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,⟨Z2001,(R (R Z5470 u36 36) u100 100),Z2001,Z2001⟩,⟨(R (R Z2776 u22 22) u38 38),Z6244,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3644,(R Z6894 u70 70),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R Z6963 u70 70),(R u65 Z27 65)⟩,⟨(R u84 Z1006 84),(R Z4798 u22 22),(R Z7648 u110 110),(R u84 Z1006 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5535 u90 90),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2806,(R Z6291 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3878,Z7058,(R (R Z273 u22 22) u38 38)⟩,⟨Z1287,(R (R Z4948 u22 22) u76 76),(R Z7727 u110 110),Z1287⟩,⟨(R Z2186 u122 122),Z5740,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u127 Z3062 127),Z6534,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4268 u22 22),Z7156,(R Z507 u76 76)⟩,⟨Z1495,Z5116,(R (R Z7829 u110 110) u122 122),Z1495⟩,⟨Z2401,Z5959,Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R Z6638 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z4516 u36 36) u100 100),Z7463,(R (R Z721 u70 70) u110 110)⟩,⟨(R u102 Z1756 102),(R Z5369 u22 22),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2596 49),(R (R Z6087 u70 70) u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3491,Z6746,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z6982 u70 70),(R u1 Z44 1)⟩,⟨Z1063,(R Z4822 u90 90),Z7667,Z1063⟩,⟨Z2104,(R Z5565 u90 90),Z2104,Z2104⟩,⟨Z2871,Z6340,Z2871,Z2871⟩⟩,⟨⟨(R u24 Z356 24),Z4000,Z7097,(R u24 Z356 24)⟩,⟨Z1343,(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z7753 u122 122),Z1343⟩,⟨Z2236,(R (R Z5771 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u63 Z3126 63),Z6559,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z568,(R Z4310 u22 22),Z7299,Z568⟩,⟨Z1528,(R (R Z5153 u36 36) u100 100),(R (R Z7851 u110 110) u122 122),Z1528⟩,⟨Z2478,Z6000,Z2478,Z2478⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6665,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4626,Z7572,(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),(R Z5402 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2669 u20 20) u60 60),Z6122,(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3559,Z6832,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R Z7003 u70 70),(R u65 Z128 65)⟩,⟨(R u24 Z1136 24),(R (R Z4863 u36 36) u100 100),(R (R Z7684 u110 110) u122 122),(R u24 Z1136 24)⟩,⟨Z2133,(R (R Z5598 u36 36) u100 100),Z2133,Z2133⟩,⟨(R Z2910 u88 88),(R Z6435 u110 110),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),Z4048,Z7115,(R u1 Z414 1)⟩,⟨Z1392,(R Z5037 u76 76),(R Z7781 u122 122),Z1392⟩,⟨(R u124 Z2280 124),Z5822,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3194,(R Z6587 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),(R Z4396 u90 90),(R Z7376 u122 122),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5313 u22 22) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6027 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z6692 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z768 15),Z4696,Z7606,(R u15 Z768 15)⟩,⟨(R u102 Z1953 102),Z5440,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2731 113),(R Z6155 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,(R Z6873 u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3823,(R Z7020 u70 70),(R u1 Z199 1)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),Z4900,Z7709,(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨Z2149,(R (R Z5669 u36 36) u100 100),Z2149,Z2149⟩,⟨Z2984,Z6470,Z2984,Z2984⟩⟩,⟨⟨Z460,Z4144,Z7134,Z460⟩,⟨Z1465,(R Z5084 u22 22),(R Z7811 u122 122),Z1465⟩,⟨(R Z2345 u110 110),Z5851,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3229 u110 110) u122 122),(R Z6615 u110 110),(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩,⟨⟨Z680,Z4452,Z7415,Z680⟩,⟨Z1659,(R (R Z5339 u22 22) u90 90),Z1659,Z1659⟩,⟨(R u49 Z2542 49),(R Z6064 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3433,(R Z6720 u70 70),Z3433,Z3433⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z4748 u76 76),(R Z7626 u122 122),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z2006,Z5491,Z2006,Z2006⟩,⟨Z2781,Z6255,Z2781,Z2781⟩,⟨Z3651,(R Z6898 u70 70),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37678 ok37678)
